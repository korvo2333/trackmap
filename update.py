#!/usr/bin/env python3
"""把三星健康导出的运动轨迹加密，生成可以导入 Google Sheet 的 CSV。

第一次（建新表）:
    python update.py <三星健康导出文件夹> --init
    -> 生成 config.csv 和 tracks.csv，分别导入表格的 config / tracks 两个分页

以后更新:
    python update.py <三星健康导出文件夹> --sheet <Google Sheet 网址>
    -> 读取表里已有的运动和加密参数，只为新运动生成 new_rows.csv，
       在 tracks 分页用「文件 → 导入 → 附加到当前工作表」加进去

全部重新生成（处理规则有改动时用，密码不变，保留表里的标题和隐藏）:
    python update.py <三星健康导出文件夹> --sheet <Google Sheet 网址> --rebuild
    -> 生成 tracks.csv，在 tracks 分页用「替换当前工作表」导入

乘车路段（汽车、电车、巴士等）会被自动去掉：
    - 前后 30 秒内平均速度超过 VEHICLE_KMH 的路段不画
    - GPS 中断超过 1 分钟又跳到 300 米外的地方断开，不连直线
    - 去掉之后剩下不到 100 米的运动整条丢弃

需要: pip install cryptography
"""
import argparse, base64, csv, getpass, glob, io, json, math, os, re, sys, urllib.parse, urllib.request
from datetime import datetime

from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.pbkdf2 import PBKDF2HMAC

SUFFIX = ".com.samsung.health.exercise.location_data.json"
MAX_ACC, TOL_M, MIN_DIST = 50.0, 3.0, 100
VEHICLE_KMH = 32      # 超过这个速度视为乘车
WINDOW_S = 30         # 判断速度用的前后时间窗（秒）
MIN_SEG_M = 30        # 太短的碎段不画
ITER = 250_000
CHECK = "trackmap-ok"
HEADER = ["id", "日期", "距离km", "用时分钟", "标题", "隐藏", "轨迹"]


# ---------- 加密 ----------
def derive(password, salt, it):
    kdf = PBKDF2HMAC(algorithm=hashes.SHA256(), length=32, salt=salt, iterations=it)
    return AESGCM(kdf.derive(password.encode("utf-8")))


def enc(aes, text):
    iv = os.urandom(12)
    return base64.b64encode(iv + aes.encrypt(iv, text.encode("utf-8"), None)).decode()


def dec(aes, b64):
    raw = base64.b64decode(b64)
    return aes.decrypt(raw[:12], raw[12:], None).decode("utf-8")


# ---------- 轨迹处理 ----------
def hav(a, b):
    la1, lo1, la2, lo2 = map(math.radians, (a[0], a[1], b[0], b[1]))
    d = math.sin((la2 - la1) / 2) ** 2 + math.cos(la1) * math.cos(la2) * math.sin((lo2 - lo1) / 2) ** 2
    return 2 * 6371000 * math.asin(math.sqrt(d))


def rdp(pts, tol):
    if len(pts) < 3:
        return pts
    kx, ky = 111320 * math.cos(math.radians(pts[0][0])), 110540
    xy = [(p[1] * kx, p[0] * ky) for p in pts]
    keep = [False] * len(pts); keep[0] = keep[-1] = True
    stack = [(0, len(pts) - 1)]
    while stack:
        s, e = stack.pop()
        (x1, y1), (x2, y2) = xy[s], xy[e]
        dx, dy = x2 - x1, y2 - y1
        L = math.hypot(dx, dy)
        best, bi = 0.0, -1
        for i in range(s + 1, e):
            x, y = xy[i]
            d = abs(dy * x - dx * y + x2 * y1 - y2 * x1) / L if L else math.hypot(x - x1, y - y1)
            if d > best:
                best, bi = d, i
        if best > tol:
            keep[bi] = True
            stack += [(s, bi), (bi, e)]
    return [p for p, k in zip(pts, keep) if k]


def split_vehicle(pts):
    """pts: [(lat, lon, t_ms)] 按时间排序。返回去掉乘车路段后的若干段。"""
    n = len(pts)
    vmax = VEHICLE_KMH / 3.6
    fast = [False] * n
    j0 = j1 = 0
    for i in range(n):
        t = pts[i][2]
        while pts[j0][2] < t - WINDOW_S * 1000:
            j0 += 1
        while j1 + 1 < n and pts[j1 + 1][2] <= t + WINDOW_S * 1000:
            j1 += 1
        a, b = j0, j1
        if pts[b][2] - pts[a][2] < 20000:        # 采样太稀，用前后相邻点
            a, b = max(0, i - 1), min(n - 1, i + 1)
        span = (pts[b][2] - pts[a][2]) / 1000
        fast[i] = span > 0 and hav(pts[a], pts[b]) / span > vmax
    segs, cur = [], [pts[0]]
    for i in range(1, n):
        p, q = pts[i - 1], pts[i]
        dt = (q[2] - p[2]) / 1000
        d = hav(p, q)
        jump = dt > 60 and d > 300          # 信号中断后跳到远处：断开，不连直线
        if (fast[i - 1] and fast[i]) or (dt > 0 and d / dt > vmax and d > 50) or jump:
            segs.append(cur); cur = [q]
        else:
            cur.append(q)
    segs.append(cur)
    return [s for s in segs if len(s) >= 2 and sum(hav(a, b) for a, b in zip(s, s[1:])) >= MIN_SEG_M]


def polyline(pts):
    out, plat, plng = [], 0, 0
    for la, lo in pts:
        ila, ilo = round(la * 1e5), round(lo * 1e5)
        for v in (ila - plat, ilo - plng):
            v = ~(v << 1) if v < 0 else v << 1
            while v >= 0x20:
                out.append(chr((0x20 | (v & 0x1f)) + 63)); v >>= 5
            out.append(chr(v + 63))
        plat, plng = ila, ilo
    return "".join(out)


def find_inputs(root):
    jdirs = [d for d in glob.glob(os.path.join(root, "**", "com.samsung.shealth.exercise"), recursive=True) if os.path.isdir(d)]
    if not jdirs and os.path.basename(os.path.normpath(root)) == "com.samsung.shealth.exercise":
        jdirs = [root]
    csvs = [f for f in glob.glob(os.path.join(root, "**", "com.samsung.shealth.exercise.*.csv"), recursive=True)
            if re.search(r"exercise\.\d+\.csv$", f)]
    return jdirs, sorted(csvs)[-1:] if csvs else []


def load_tracks(root):
    jdirs, _ = find_inputs(root)
    if not jdirs:
        sys.exit("找不到 com.samsung.shealth.exercise 文件夹，请确认路径是三星健康导出的文件夹。")
    print(f"轨迹文件夹: {jdirs[0]}")
    tracks, dropped = [], 0
    for fp in glob.glob(os.path.join(jdirs[0], "*", "*" + SUFFIX)):
        uid = os.path.basename(fp)[: -len(SUFFIX)]
        try:
            data = json.load(open(fp, encoding="utf-8"))
        except Exception:
            continue
        pts = sorted(((p["latitude"], p["longitude"], p.get("start_time", 0)) for p in data
                      if "latitude" in p and "longitude" in p and p.get("accuracy", 0) <= MAX_ACC
                      and not (p["latitude"] == 0 and p["longitude"] == 0)), key=lambda p: p[2])
        if len(pts) < 2:
            continue
        clean = [pts[0]]
        for p in pts[1:]:
            if hav(clean[-1], p) / max((p[2] - clean[-1][2]) / 1000, 0.001) < 70:
                clean.append(p)
        segs = split_vehicle(clean)
        dist = sum(hav(a, b) for s_ in segs for a, b in zip(s_, s_[1:]))
        if dist < MIN_DIST:
            dropped += 1
            continue
        moving = sum(s_[-1][2] - s_[0][2] for s_ in segs) / 1000
        tracks.append({"id": uid, "t0": segs[0][0][2], "t1": segs[-1][-1][2], "dist": round(dist), "mov": round(moving),
                       "segs": [[(p[0], p[1]) for p in rdp(s_, TOL_M)] for s_ in segs]})
    if dropped:
        print(f"去掉乘车路段后太短、整条丢弃的记录: {dropped} 条")
    tracks.sort(key=lambda t: t["t0"])
    return tracks


# ---------- Google Sheet ----------
def sheet_id(url):
    m = re.search(r"/d/([a-zA-Z0-9-_]+)", url)
    return m.group(1) if m else url


def read_tab(sid, tab):
    url = f"https://docs.google.com/spreadsheets/d/{sid}/gviz/tq?tqx=out:csv&headers=1&sheet={urllib.parse.quote(tab)}"
    with urllib.request.urlopen(url, timeout=60) as r:
        return list(csv.reader(io.StringIO(r.read().decode("utf-8"))))


def to_rows(aes, tracks, keep=None):
    keep = keep or {}
    rows = []
    for t in tracks:
        payload = json.dumps({"t0": t["t0"], "t1": t["t1"], "d": t["dist"], "m": t["mov"],
                              "p": [polyline(s_) for s_ in t["segs"]]}, separators=(",", ":"), ensure_ascii=False)
        title, hidden = keep.get(t["id"], ("", ""))
        rows.append([t["id"], datetime.fromtimestamp(t["t0"] / 1000).strftime("%Y-%m-%d %H:%M"),
                     f"{t['dist'] / 1000:.2f}", round(t["mov"] / 60), title, hidden, enc(aes, payload)])
    return rows


def write_csv(path, header, rows):
    with open(path, "w", encoding="utf-8", newline="") as f:
        w = csv.writer(f); w.writerow(header); w.writerows(rows)
    print(f"已生成 {path}（{len(rows)} 行）")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("export", help="三星健康导出的文件夹（或其中的 com.samsung.shealth.exercise 文件夹）")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--init", action="store_true", help="第一次使用：生成新的加密参数和全部轨迹")
    g.add_argument("--sheet", help="已有 Google Sheet 的网址：只生成新增的运动")
    ap.add_argument("--rebuild", action="store_true", help="配合 --sheet：全部重新生成，保留表里的标题和隐藏")
    ap.add_argument("--out", default=".", help="CSV 输出文件夹，默认当前文件夹")
    ap.add_argument("--password", help="不建议在命令行写密码；不填会提示输入")
    a = ap.parse_args()

    tracks = load_tracks(a.export)
    print(f"导出里共有 {len(tracks)} 条有效轨迹")
    os.makedirs(a.out, exist_ok=True)

    if a.init:
        pw = a.password or getpass.getpass("设定访问密码: ")
        if not a.password and pw != getpass.getpass("再输入一次: "):
            sys.exit("两次密码不一致")
        salt = os.urandom(16)
        aes = derive(pw, salt, ITER)
        write_csv(os.path.join(a.out, "config.csv"), ["key", "value"],
                  [["salt", base64.b64encode(salt).decode()], ["iter", str(ITER)], ["check", enc(aes, CHECK)]])
        write_csv(os.path.join(a.out, "tracks.csv"), HEADER, to_rows(aes, tracks))
        return

    sid = sheet_id(a.sheet)
    try:
        cfg = {r[0]: r[1] for r in read_tab(sid, "config")[1:] if len(r) >= 2}
        trows = read_tab(sid, "tracks")
        h = trows[0] if trows else []
        col = lambda name: h.index(name) if name in h else None
        ti, hi = col("标题"), col("隐藏")
        keep = {r[0]: (r[ti] if ti is not None and ti < len(r) else "", r[hi] if hi is not None and hi < len(r) else "")
                for r in trows[1:] if r}
        existing = set(keep)
    except Exception as e:
        sys.exit(f"读取表格失败：{e}\n请确认表格的共享设置是「知道链接的任何人可查看」。")
    pw = a.password or getpass.getpass("访问密码: ")
    aes = derive(pw, base64.b64decode(cfg["salt"]), int(cfg["iter"]))
    try:
        assert dec(aes, cfg["check"]) == CHECK
    except Exception:
        sys.exit("密码不对")
    if a.rebuild:
        write_csv(os.path.join(a.out, "tracks.csv"), HEADER, to_rows(aes, tracks, keep))
        print("请在 tracks 分页用「替换当前工作表」导入 tracks.csv（取消勾选「将文本转换为数字、日期和公式」）")
        return
    new = [t for t in tracks if t["id"] not in existing]
    print(f"表格里已有 {len(existing)} 条，新增 {len(new)} 条")
    if new:
        write_csv(os.path.join(a.out, "new_rows.csv"), HEADER, to_rows(aes, new))


if __name__ == "__main__":
    main()

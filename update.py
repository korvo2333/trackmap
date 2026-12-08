#!/usr/bin/env python3
"""把三星健康导出的运动轨迹加密，生成可以导入 Google Sheet 的 CSV。

第一次（建新表）:
    python update.py <三星健康导出文件夹> --init
    -> 生成 config.csv 和 tracks.csv，分别导入表格的 config / tracks 两个分页

以后更新:
    python update.py <三星健康导出文件夹> --sheet <Google Sheet 网址>
    -> 读取表里已有的运动和加密参数，只为新运动生成 new_rows.csv，
       在 tracks 分页用「文件 → 导入 → 附加到当前工作表」加进去

需要: pip install cryptography
"""
import argparse, base64, csv, getpass, glob, io, json, math, os, re, sys, urllib.parse, urllib.request
from datetime import datetime

from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.pbkdf2 import PBKDF2HMAC

SUFFIX = ".com.samsung.health.exercise.location_data.json"
MAX_ACC, TOL_M, MIN_DIST = 50.0, 3.0, 100
ITER = 250_000
CHECK = "trackmap-ok"
TYPE_NAMES = {1001: "步行", 1002: "跑步", 11007: "骑行", 13001: "徒步"}
HEADER = ["id", "日期", "距离km", "用时分钟", "类型", "标题", "隐藏", "轨迹"]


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


def read_types(csv_path):
    types = {}
    with open(csv_path, encoding="utf-8-sig") as f:
        lines = f.read().splitlines()
    rows = csv.reader(lines[1:])
    header = next(rows)
    for r in rows:
        d = dict(zip(header, r))
        loc = next((v for k, v in d.items() if k.endswith("location_data")), "")
        uid = loc.split(".")[0] if loc and loc not in ("0", "1") else next((v for k, v in d.items() if k.endswith("datauuid")), "")
        et = next((v for k, v in d.items() if k.endswith("exercise_type")), "")
        if uid and et.strip().isdigit():
            types[uid] = int(et)
    return types


def load_tracks(root):
    jdirs, csvs = find_inputs(root)
    if not jdirs:
        sys.exit("找不到 com.samsung.shealth.exercise 文件夹，请确认路径是三星健康导出的文件夹。")
    types = read_types(csvs[0]) if csvs else {}
    print(f"轨迹文件夹: {jdirs[0]}\n运动记录 CSV: {csvs[0] if csvs else '没有找到（运动类型将按速度推测）'}")
    tracks = []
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
        dist = sum(hav(a, b) for a, b in zip(clean, clean[1:]))
        if dist < MIN_DIST:
            continue
        t0, t1 = clean[0][2], clean[-1][2]
        code = types.get(uid)
        if code in TYPE_NAMES:
            kind = TYPE_NAMES[code]
        elif code is not None:
            kind = "其他"
        else:
            v = dist / 1000 / max((t1 - t0) / 3.6e6, 1e-6)
            kind = "步行" if v < 7 else "跑步" if v < 15 else "骑行" if v < 45 else "交通工具"
        tracks.append({"id": uid, "t0": t0, "t1": t1, "dist": round(dist), "kind": kind,
                       "guess": code is None, "pts": [(p[0], p[1]) for p in rdp(clean, TOL_M)]})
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


def to_rows(aes, tracks):
    rows = []
    for t in tracks:
        payload = json.dumps({"t0": t["t0"], "t1": t["t1"], "d": t["dist"], "k": t["kind"], "g": t["guess"],
                              "p": polyline(t["pts"])}, separators=(",", ":"), ensure_ascii=False)
        rows.append([t["id"], datetime.fromtimestamp(t["t0"] / 1000).strftime("%Y-%m-%d %H:%M"),
                     f"{t['dist'] / 1000:.2f}", round((t["t1"] - t["t0"]) / 60000), t["kind"], "", "", enc(aes, payload)])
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
        existing = {r[0] for r in read_tab(sid, "tracks")[1:] if r}
    except Exception as e:
        sys.exit(f"读取表格失败：{e}\n请确认表格的共享设置是「知道链接的任何人可查看」。")
    pw = a.password or getpass.getpass("访问密码: ")
    aes = derive(pw, base64.b64decode(cfg["salt"]), int(cfg["iter"]))
    try:
        assert dec(aes, cfg["check"]) == CHECK
    except Exception:
        sys.exit("密码不对")
    new = [t for t in tracks if t["id"] not in existing]
    print(f"表格里已有 {len(existing)} 条，新增 {len(new)} 条")
    if new:
        write_csv(os.path.join(a.out, "new_rows.csv"), HEADER, to_rows(aes, new))


if __name__ == "__main__":
    main()

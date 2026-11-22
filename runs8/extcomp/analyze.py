"""Tables for the extension-compiler test of 2026-11-22 (reads stored files only).  Run from lab/:
    python runs8/extcomp/analyze.py
"""
import collections
import json
from pathlib import Path

LAB = Path(__file__).resolve().parents[2]
OUT = LAB / "runs8" / "extcomp"


def jl(p):
    p = Path(p)
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()] if p.exists() else []


def char_of(name):
    if name[0] in "MX":
        return int(name[3:name.index("^")])
    q = int(name[name.index("(") + 1:name.index(")")])
    return next(p for p in range(2, q + 1) if q % p == 0)


def acc(r, arm=None, char=None, maxn=None):
    for n, h in r["hits"].items():
        if not h["accept"]["accepted"]:
            continue
        if arm and n[0] != arm:
            continue
        if char and char_of(n) != char:
            continue
        if maxn and h["accept"]["n"] > maxn:
            continue
        return True
    return False


def main():
    sweep = {r["id"]: r for r in jl(LAB / "runs8/fin/open_all.jsonl")}
    op = jl(OUT / "open.jsonl")
    print(f"ALPS-OPEN classes run: {len(op)} of {len(sweep)}")
    old = [r for r in op if sweep[r["id"]]["found"]]
    new = [r for r in op if not sweep[r["id"]]["found"]]
    print(f"\n[consistency] classes with a model in the 2026-11-17 sweep: {len(old)}; found again by C (fields): "
          f"{sum(acc(r, 'C') for r in old)}; by any arm: {sum(acc(r) for r in old)}")
    miss = [r["id"] for r in old if not acc(r, "C")]
    if miss:
        print("   not found again by C:", miss[:20], [(sweep[i]["n"], sweep[i]["method"]) for i in miss[:20]])
    same = sum(1 for r in old if acc(r, "C", maxn=sweep[r["id"]]["n"]))
    print(f"   C has a model of size <= the sweep's size: {same}")

    print(f"\n[new] classes with NO model in the sweep: {len(new)}")
    rows = [("any arm", lambda r: acc(r)), ("C fields <= 256", lambda r: acc(r, "C")),
            ("M = F_2 matrices d<=4 (the outside model's family)", lambda r: acc(r, "M")),
            ("X = odd-characteristic matrices", lambda r: acc(r, "X")),
            ("M and no field of characteristic 2 (GF(2)..GF(256))", lambda r: acc(r, "M") and not acc(r, "C", 2)),
            ("M and no field at all", lambda r: acc(r, "M") and not acc(r, "C")),
            ("X and no field at all", lambda r: acc(r, "X") and not acc(r, "C")),
            ("M or X, no field at all", lambda r: (acc(r, "M") or acc(r, "X")) and not acc(r, "C"))]
    for name, f in rows:
        print(f"   {name}: {sum(1 for r in new if f(r))}")
    sizes = collections.Counter()
    fam1 = collections.Counter()
    for r in new:
        a = [(h["accept"]["n"], n) for n, h in r["hits"].items() if h["accept"]["accepted"]]
        if a:
            s, n = min(a)
            sizes[s] += 1
            fam1[n] += 1
    print("   smallest accepted model size -> classes:", dict(sorted(sizes.items())))
    print("   family of the smallest model:", dict(fam1.most_common(12)), "...")
    lv = collections.Counter(h["accept"]["level"] for r in new for h in r["hits"].values())
    print("   acceptance levels of stored first hits (new classes):", dict(lv))
    refused = [(r["id"], n) for r in op for n, h in r["hits"].items() if not h["accept"]["accepted"]]
    print("   hits refused by acceptance (all classes):", len(refused), refused[:5])
    excl = [r for r in new if (acc(r, "M") or acc(r, "X")) and not acc(r, "C")]
    for r in excl[:12]:
        hs = {n: (h["count"], h["commuting"], h["accept"]["level"]) for n, h in r["hits"].items()}
        print("   matrix-only:", r["id"], r["law"], hs)

    # serendipity inside the family: one structure, many classes
    st = collections.Counter()
    for r in new:
        for n, h in r["hits"].items():
            if h["accept"]["accepted"]:
                st[(n, json.dumps(h["first"]))] += 1
    multi = [c for c in st.values() if c > 1]
    print(f"\n[serendipity] distinct (family, first structure) among new classes: {len(st)}; structures that are the "
          f"first model of 2 or more classes: {len(multi)}; largest: {max(st.values()) if st else 0}")

    # candidates of the lab with an INFINITE model: which now have a finite one (not Austin)
    led = jl(LAB / "runs8/swarm/B4/ledger.jsonl")
    by = {r["id"]: r for r in op}
    ocls = [c for c in led if c["ids"].get("O")]
    hit_c = []
    for c in ocls:
        ids = c["ids"]["O"]
        if any(i in by and acc(by[i]) for i in ids):
            hit_c.append(ids)
    oldf = sum(1 for c in ocls if any(sweep.get(i, {}).get("found") for i in c["ids"]["O"]))
    print(f"\n[lab's O classes with an infinite model on record (B4 ledger)]: {len(ocls)}; with a finite model in the "
          f"old sweep: {oldf}; with a finite model now: {len(hit_c)}")
    eleven = ["O0007", "O0035", "O0798", "O0896", "O0920", "O1083", "O1306", "O1507", "O1557", "O1587", "O1593"]
    for i in eleven:
        r = by.get(i)
        if r:
            a = sorted((h["accept"]["n"], n) for n, h in r["hits"].items() if h["accept"]["accepted"])
            print(f"   {i}: {'finite model ' + str(a[0]) if a else 'no finite model in any arm (bounded)'}")

    for name in ("e", "hneg", "dev"):
        rs = jl(OUT / f"{name}.jsonl")
        if rs:
            hits = [(r["id"], sorted((h["accept"]["n"], n) for n, h in r["hits"].items() if h["accept"]["accepted"])[:2])
                    for r in rs if acc(r)]
            print(f"\n[{name}] laws {len(rs)}; with an accepted finite model: {len(hits)}", hits[:12] if name != "dev" else "")


if __name__ == "__main__":
    main()

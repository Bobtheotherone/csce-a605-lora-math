"""Lean 4 kernel certificates for every ALPS-OPEN class that got its FIRST finite model in the extension-compiler test
of 2026-11-22 (the classes with no model in the sweep of 2026-11-17).  Smallest model of each class, cheapest first.
Resumable; a timeout is recorded as not compiled (the model stays checker-accepted).  Run from lab/ on AC power:
    python runs8/extcomp/lean_all.py [workers] [timeout seconds]
Output: runs8/extcomp/lean/<id>.lean, runs8/extcomp/lean_all.jsonl (sha256, axioms, seconds)."""
import hashlib
import json
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from p8 import common as K
from p8 import extcomp as X
from p8 import finmodel as F

LAB = Path(__file__).resolve().parents[2]
OUT = LAB / "runs8" / "extcomp"
sys.set_int_max_str_digits(0)      # 11:52: a 64-element table is one numeral of more than 4,300 decimal digits


def main():
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    timeout = float(sys.argv[2]) if len(sys.argv) > 2 else 600.0
    laws = json.loads((LAB / "runs8/sets/open_all.json").read_text(encoding="utf-8"))["laws"]
    sweep = {json.loads(l)["id"]: json.loads(l) for l in (LAB / "runs8/fin/open_all.jsonl").read_text().splitlines() if l.strip()}
    rows = [json.loads(l) for l in (OUT / "open.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    of = OUT / "lean_all.jsonl"
    done = {json.loads(l)["id"] for l in of.read_text(encoding="utf-8").splitlines() if l.strip()} if of.exists() else set()
    todo = []
    for r in rows:
        if sweep[r["id"]]["found"] or r["id"] in done:
            continue
        acc = [(h["accept"]["n"], n, h) for n, h in r["hits"].items() if h["accept"]["accepted"]]
        if acc:
            n, fam, h = min(acc, key=lambda z: z[0])
            todo.append((n ** r["nvars"], r, n, fam, h))
    todo.sort(key=lambda z: z[0])
    (OUT / "lean").mkdir(exist_ok=True)
    K.log(f"{len(todo)} classes to certify ({len(done)} done), {workers} workers, timeout {timeout} s")

    def one(item):
        _, r, n, fam, h = item
        i = r["id"]
        p = int(fam[fam.index("F") + 1:fam.index("^")]) if fam[0] in "MX" else X._char(fam)
        tab = X.linear_table(h["first"][0], h["first"][1], p)
        f = OUT / "lean" / f"{i}.lean"
        f.write_text(F.lean_certificate(tab.tolist(), laws[i], name=None), encoding="utf-8")
        c = F.lean_compile(str(f), timeout=timeout)
        return {"id": i, "law": r["law"], "family": fam, "n": n, "nvars": r["nvars"], "ok": bool(c.get("ok")),
                "timed_out": c.get("timed_out"), "secs": c.get("secs"), "axioms": c.get("axioms"),
                "sha256": hashlib.sha256(f.read_bytes()).hexdigest(), "checked": K.now()}

    n_ok = 0
    with ThreadPoolExecutor(workers) as ex, of.open("a", encoding="utf-8") as fh:
        for k, rec in enumerate(ex.map(one, todo)):
            fh.write(json.dumps(rec) + "\n")
            fh.flush()
            n_ok += rec["ok"]
            if (k + 1) % 20 == 0:
                K.log(f"  {k + 1}/{len(todo)}: compiled {n_ok}")
                if not K.on_ac():
                    K.log("on battery: stopping (resumable)")
                    return 2
    K.log(f"finished: {n_ok} of {len(todo)} certificates compiled")
    return 0


if __name__ == "__main__":
    sys.exit(main() or 0)

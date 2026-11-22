"""Lean 4 kernel certificates (p8.finmodel.lean_certificate, core Lean, `decide`) for a few of the finite models
found by the extension-compiler test of 2026-11-22.  Run from lab/:
    python runs8/extcomp/lean_some.py O0996 O0043 O1029 O0920
Writes runs8/extcomp/lean/<id>.lean and appends to runs8/extcomp/lean.jsonl (sha256, axioms, seconds)."""
import hashlib
import json
import sys
from pathlib import Path

from p8 import extcomp as X
from p8 import finmodel as F

LAB = Path(__file__).resolve().parents[2]
OUT = LAB / "runs8" / "extcomp"


def main():
    ids = sys.argv[1:]
    laws = json.loads((LAB / "runs8/sets/open_all.json").read_text(encoding="utf-8"))["laws"]
    rows = {json.loads(l)["id"]: json.loads(l) for l in (OUT / "open.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()}
    (OUT / "lean").mkdir(exist_ok=True)
    for i in ids:
        r = rows[i]
        best = min(((h["accept"]["n"], n, h) for n, h in r["hits"].items() if h["accept"]["accepted"]), key=lambda z: z[0])
        n, fam, h = best
        p = int(fam[fam.index("F") + 1:fam.index("^")]) if fam[0] in "MX" else X._char(fam)
        Lam, Om = h["first"]
        tab = X.linear_table(Lam, Om, p)
        assert F.check_table(tab, laws[i])["model"]
        src = F.lean_certificate(tab.tolist(), laws[i], name=None)
        f = OUT / "lean" / f"{i}.lean"
        f.write_text(src, encoding="utf-8")
        c = F.lean_compile(str(f), timeout=600)
        rec = {"id": i, "law": r["law"], "family": fam, "n": n, "Lam": Lam, "Om": Om, "ok": bool(c.get("ok")),
               "secs": c.get("secs"), "axioms": c.get("axioms"), "sha256": hashlib.sha256(f.read_bytes()).hexdigest(),
               "note": {k: v for k, v in c.items() if k not in ("ok", "secs", "axioms")}}
        with (OUT / "lean.jsonl").open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(rec) + "\n")
        print(json.dumps({k: rec[k] for k in ("id", "family", "n", "ok", "secs", "axioms", "sha256")}), flush=True)


if __name__ == "__main__":
    main()

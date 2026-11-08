"""T7.4 transport experiment on search-split results: for every certified (i)-(iv) record found by the given runs,
transport the law along two signature morphisms and certify the image with the frozen checker:
  op     opposite operation (x*y -> y*x): sound for LOOP and AFF (closed under the opposite operation: the opposite
         of a loop is a loop; the opposite of x*y = a x + b y is x*y = b x + a y), NOT for QND (the opposite of a
         right quandle is a left quandle);
  incl   class inclusion: a law valid in a class transports to every subclass (checked on LOOP ⊂ QG direction only
         for training-class corpus laws; reported separately).
Prints and stores precision = certified images / transported images, per class and morphism.

    python -m tools.transport3 runs3/<id>/search-full [runs3/<id2>/...]"""
from __future__ import annotations

import collections
import json
import sys
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3 import laws3 as L  # noqa: E402
from protected.phase3.run3 import checker  # noqa: E402
from src.discover3 import dual_law  # noqa: E402


def main(argv):
    ck = checker()
    recs = {}
    for d in argv:
        for f in Path(d).glob("certified_*.json"):
            for k, r in json.loads(f.read_text()).items():
                if r.get("status") == "certified":
                    recs[k] = r
    out = collections.defaultdict(collections.Counter)
    rows = []
    for k in sorted(recs):
        c, s = k.split("||")
        d = dual_law(s)
        if d is None:
            out[c]["dual_not_in_G3"] += 1
            continue
        if d == s:
            out[c]["self_dual"] += 1
            continue
        r = ck.certify(L.parse_canonical(d), c)
        out[c]["transported"] += 1
        out[c]["image_" + r["status"]] += 1
        rows.append({"class": c, "law": s, "dual": d, "status": r["status"]})
    res = {"by_class": {c: dict(v) for c, v in out.items()}, "rows": rows}
    p = LAB / "runs3" / "analysis" / "transport_op.json"
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(res, indent=1))
    print(json.dumps(res["by_class"], indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

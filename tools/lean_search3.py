"""Tier-A lifting (frozen lean3 harness and tactic portfolio) of (i)-(iv) laws found on the FREE search split —
descriptive (P2 counts only fresh discoveries via protected.phase3.lift3).

    python -m tools.lean_search3 <out-name> runs3/<id>/<search-dir> [...]   -> runs3/analysis/lean_<out-name>.json"""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3 import laws3 as L  # noqa: E402
from protected.phase3.lean3 import lift  # noqa: E402


def main(argv):
    name, dirs = argv[0], argv[1:]
    recs = {}
    for d in dirs:
        for f in Path(d).glob("certified_*.json"):
            for k, r in json.loads(f.read_text()).items():
                if r.get("status") == "certified":
                    recs[k] = r
    items, names = [], {}
    for ck in sorted(recs):
        cls, key = ck.split("||")
        n = "s_" + hashlib.sha256(ck.encode()).hexdigest()[:12]
        names[ck] = n
        items.append((n, L.parse_canonical(key), cls))
    raw = lift(items, LAB / "runs3" / "analysis" / f"lean_{name}") if items else {"_meta": {}}
    res = {ck: {"name": names[ck], **raw[names[ck]]} for ck in names}
    res["_meta"] = raw["_meta"]
    out = LAB / "runs3" / "analysis" / f"lean_{name}.json"
    out.write_text(json.dumps(res, indent=1))
    lifted = sum(1 for k, v in res.items() if k != "_meta" and v["lifted"])
    print(json.dumps({"items": len(items), "lifted": lifted, "meta": res["_meta"]}, indent=1))
    for k, v in res.items():
        if k != "_meta":
            print(v["lifted"], k)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

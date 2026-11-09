"""Phase 5 SFT data: certified artifacts of TRAIN-split laws only.

Rows (law, hint):
  (a) every certified (law, hint) pair in the given harvest bursts (run with --all on the train split);
  (b) for train laws settled by completion alone (pool status MODEL), each constant-free rule l -> r of the certified
      system, as the equation "l = r" (it holds in the certified nontrivial model);
  each row also contributes its mirror image (dual law, dual hint), certified by symmetry (opposite magma).
Hard assertion: no row's law or hint is equivalent (class key) to a calibration law or an O-law; no law outside the
train split.  Output: runs5/sft/sft5.json + SHA-256 printed (recorded in NOTEBOOK).
python -m tools.sft5 --bursts runs5/bursts/a.json,runs5/bursts/b.json --pools runs5/pools/dev_o6.json,runs5/pools/dev_o7.json
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import parse_law, show_law, class_key, dual, show
from protected.phase5.accept5 import run_proposal


def _has_const(t) -> bool:
    return isinstance(t, str) or (isinstance(t, tuple) and (_has_const(t[0]) or _has_const(t[1])))


def forbidden_keys() -> set:
    keys = {class_key(parse_law(s)) for s in record5.all_order5_listed().values()}
    for s in (record5.E677, record5.E255, record5.E854, record5.E10_RECONSTRUCTED):
        keys.add(class_key(parse_law(s)))
    return keys


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bursts", default="")
    ap.add_argument("--pools", required=True)
    ap.add_argument("--out", default="runs5/sft/sft5.json")
    a = ap.parse_args()
    bad = forbidden_keys()
    split = {}
    status = {}
    lawtext = {}
    for p in a.pools.split(","):
        for r in json.loads(Path(p).read_text())["laws"]:
            split[r["key"]] = r["split"]
            status[r["key"]] = r["status"]
            lawtext[r["key"]] = r["law"]
    pairs = []
    for b in [x for x in a.bursts.split(",") if x]:
        for r in json.loads(Path(b).read_text())["laws"]:
            assert split.get(r["key"]) == "train", f"non-train law in harvest: {r['key']}"
            for m in r["models"]:
                pairs.append((lawtext[r["key"]], m["hint"], "hint"))
    n_hint = len(pairs)
    for key, st in status.items():
        if st == "MODEL" and split[key] == "train":
            law = parse_law(lawtext[key])
            stt, rec = run_proposal(law, [], {"arm": "sft-harvest", "law": key})
            if stt != "MODEL":
                continue
            rules = sorted([(l, r) for l, r in rec["rules"] if not (_has_const(l) or _has_const(r))],
                           key=lambda lr: (len(show(lr[0])) + len(show(lr[1])), show(lr[0])))
            for l, r in rules[:8]:                     # at most 8 (smallest) rules per law
                pairs.append((lawtext[key], f"{show(l)} = {show(r)}", "rule"))
    rows, seen = [], set()
    dropped = 0
    for law_t, hint_t, src in pairs:
        L, H = parse_law(law_t), parse_law(hint_t)
        for LL, HH in ((L, H), (dual(L), dual(H))):
            # 03:25: a convergent-system rule can be equivalent to a listed order-5 law (all 130 listed laws are
            # forbidden: Table 20.1/ALPS seeds, calibration, O).  Such rows are DROPPED (count only; which law is not
            # printed, so nothing about O is revealed).
            if class_key(LL) in bad or class_key(HH) in bad:
                dropped += 1
                continue
            k = (show_law(LL), show_law(HH))
            if k not in seen and HH[0] != HH[1]:
                seen.add(k)
                rows.append({"law": k[0], "hint": k[1], "src": src})
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    data = json.dumps(rows, indent=1)
    Path(a.out).write_text(data)
    sha = hashlib.sha256(Path(a.out).read_bytes()).hexdigest()
    for r in rows:   # the exclusion is re-asserted on the final file
        assert class_key(parse_law(r["law"])) not in bad and class_key(parse_law(r["hint"])) not in bad
    print(json.dumps({"rows": len(rows), "dropped_record_equivalent": dropped, "from_hint_pairs": n_hint,
                      "laws": len({r['law'] for r in rows}),
                      "src": {s: sum(1 for r in rows if r["src"] == s) for s in ("hint", "rule")}, "sha256": sha}))


if __name__ == "__main__":
    main()

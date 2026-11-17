"""Phase 8: the generator's CONDITIONAL mass along real proofs (T12.3 at the states of a chain).

Non-target benchmark laws with a Twee proof (runs8/fast/<set>/base.json).  For proof positions j at relative depth
0, 1/4, 1/2, 3/4 the prompt shows the law and the three true lemmas before position j (teacher forcing); the adapter
samples k candidates.  Reported per depth and per size of the target lemma:
  next      the proof's lemma j is among the samples
  later     some lemma at position >= j of the proof is among the samples
  mass      share of all samples that are a lemma at position >= j (the Monte-Carlo estimate of q(V) in T12.3)
  python -m p8.nextlemma8 --adapter artifacts/phase8/step-4B-r0 --name r0
"""
from __future__ import annotations

import argparse
import json
import sys

from protected.phase5.terms5 import parse_law, size
from p8 import arm8b as A
from p8 import chain as CH
from p8 import common as K
from p8 import steps8 as S

OUT = K.LAB / "runs8" / "fast"


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--set", default="known")
    ap.add_argument("--name", default="r0")
    ap.add_argument("--model", default="Qwen3-4B")
    ap.add_argument("--adapter", default="artifacts/phase8/step-4B-r0")
    ap.add_argument("--k", type=int, default=32)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--min-lemmas", dest="min_lemmas", type=int, default=6)
    a = ap.parse_args(argv)
    bs = json.loads((OUT / a.set / "base.json").read_text())
    laws = A.load_set(a.set)
    items = []                                   # (law id, depth tag, position j, prompt)
    for i, b in bs.items():
        lem = b["lemmas"]
        if len(lem) < a.min_lemmas:
            continue
        for tag, frac in (("0", 0.0), ("1/4", 0.25), ("1/2", 0.5), ("3/4", 0.75)):
            j = int(frac * len(lem))
            items.append((i, tag, j, S.prompt(laws[i], lem[max(0, j - 3):j])))
    d = OUT / a.set / f"next_{a.name}"
    d.mkdir(parents=True, exist_ok=True)
    tf = d / "texts.json"
    if tf.exists():
        outs = json.loads(tf.read_text())["outs"]
    else:
        from src import qwen5
        K.high_priority()
        m = qwen5.load(a.model, str(K.LAB / a.adapter) if a.adapter not in (None, "none") else None)
        outs = []
        for c0 in range(0, len(items), 48):
            part = items[c0:c0 + 48]
            o = qwen5.generate(m, [p for _, _, _, p in part], a.k, T=a.T, top_p=0.95, max_new=96, seed=1000 + c0,
                               alphabet=S.ALPHABET, budget=30000)
            outs += [[x.strip().split("\n")[0] for x in oo] for oo in o]
        tf.write_text(json.dumps({"adapter": a.adapter, "k": a.k, "T": a.T, "written": K.now(), "outs": outs}))
    key = lambda w: A.eq_key(parse_law(w))
    stat = {}
    for (i, tag, j, _), o in zip(items, outs):
        lem = bs[i]["lemmas"]
        target = key(lem[j])
        later = {key(w) for w in lem[j:]}
        got = [A.eq_key(e) for e in map(CH.norm_eq, o) if e is not None]
        sz = size(parse_law(lem[j])[0]) + size(parse_law(lem[j])[1])
        band = "<=12" if sz <= 12 else "13-20" if sz <= 20 else "21-40" if sz <= 40 else ">40"
        for kk in ((tag, "all"), (tag, band), ("any", "all"), ("any", band)):
            s = stat.setdefault(kk, [0, 0, 0, 0, 0])
            s[0] += 1
            s[1] += target in got
            s[2] += bool(later & set(got))
            s[3] += sum(1 for g in got if g in later)
            s[4] += len(o)
    print(f"{a.name}: {len(items)} proof states on {len({i for i, *_ in items})} laws, k = {a.k}, T = {a.T}")
    print(f"{'depth':<6}{'target size':<12}{'states':>7}{'next':>8}{'later':>8}{'mass':>9}")
    for kk in sorted(stat, key=lambda x: (x[0], x[1])):
        n, nx, lt, hits, tot = stat[kk]
        print(f"{kk[0]:<6}{kk[1]:<12}{n:>7}{nx / n:>8.1%}{lt / n:>8.1%}{hits / max(1, tot):>9.2%}")
    return 0


if __name__ == "__main__":
    sys.exit(main() or 0)

"""Phase 8: does the generator reproduce the lemmas of real proofs?  (exact recall, no prover; non-target laws only)

For every benchmark law that Twee proved alone (runs8/fast/known/base.json holds the lemmas of Twee's proof), compare
the adapter's stored samples (a texts file of an arm run: {law id: [text]}) with those lemmas, up to renaming and a
swap of the sides.  Reported by lemma size: how many proof lemmas there are and how many were sampled at least once.
T12.3 reads this as the mass the adapter puts on the lemmas a proof actually uses.
  python -m p8.recall8 --texts runs8/arms/L1h_known_s0/texts_r0.json
"""
from __future__ import annotations

import argparse
import json
import sys

from protected.phase5.terms5 import parse_law, size
from p8 import arm8b as A
from p8 import chain as CH
from p8 import common as K


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--texts", required=True)
    ap.add_argument("--set", default="known")
    a = ap.parse_args(argv)
    bs = json.loads((K.LAB / "runs8" / "fast" / a.set / "base.json").read_text())
    tx = json.loads((K.LAB / a.texts).read_text())
    texts = tx["texts"] if "texts" in tx else {}
    if "samples" in tx:
        for sp in tx["samples"]:
            texts.setdefault(sp["law"], []).extend(sp["texts"])
    laws = A.load_set(a.set)
    bins = [(0, 6), (7, 12), (13, 20), (21, 40), (41, 10 ** 6)]
    tot = {b: [0, 0] for b in bins}
    n_laws = n_any = n_samp = n_valid = n_inproof = 0
    per_law = []
    for i, b in bs.items():
        if not b["lemmas"] or i not in texts:
            continue
        n_laws += 1
        got = set()
        for t in texts[i]:
            n_samp += 1
            e = CH.norm_eq(t)
            if e is not None:
                n_valid += 1
                got.add(A.eq_key(e))
        lem = {A.eq_key(parse_law(w)): size(parse_law(w)[0]) + size(parse_law(w)[1]) for w in b["lemmas"]}
        hit = [k for k in lem if k in got]
        n_inproof += sum(1 for t in texts[i] if (CH.norm_eq(t) is not None and A.eq_key(CH.norm_eq(t)) in lem))
        n_any += bool(hit)
        per_law.append((len(hit), len(lem)))
        for k, s in lem.items():
            for lo_hi in bins:
                if lo_hi[0] <= s <= lo_hi[1]:
                    tot[lo_hi][0] += 1
                    tot[lo_hi][1] += k in got
    print(f"{a.texts}: {n_laws} laws with a Twee proof; samples {n_samp}, parsable {n_valid}; samples that are a proof lemma: "
          f"{n_inproof} ({n_inproof / max(1, n_samp):.2%}); laws with at least one proof lemma sampled: {n_any}")
    print(f"{'lemma size':<14}{'proof lemmas':>14}{'sampled':>10}{'recall':>9}")
    for lo_hi in bins:
        n, h = tot[lo_hi]
        print(f"{str(lo_hi[0]) + '-' + (str(lo_hi[1]) if lo_hi[1] < 10 ** 6 else 'up'):<14}{n:>14}{h:>10}{(h / n if n else 0):>9.1%}")
    n = sum(v[0] for v in tot.values())
    h = sum(v[1] for v in tot.values())
    print(f"{'all':<14}{n:>14}{h:>10}{(h / n if n else 0):>9.1%}")
    return 0


if __name__ == "__main__":
    sys.exit(main() or 0)

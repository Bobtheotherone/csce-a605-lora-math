"""Phase 8: test of E4 (Good-Turing for certified mass) on a stored loop8 run.

E4: after N samples at a state, E[mass of certified lemmas not yet drawn] = E[f1(N+1)] / (N+1), where f1 counts the
certified lemmas drawn exactly once.  So the expected number of NEW certified lemmas among the next n samples is about
n * f1 / N (first order; the adapter and the prompts must stay the same for the identity to be exact).
For every round t of a run this prints, summed over the laws: N_t, f1_t, the prediction n_{t+1} * f1_t / N_t per law
summed, and the actual number of lemmas first certified in round t+1.
  python -m p8.gt8 --set known --run frz_b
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
    ap.add_argument("--set", default="known")
    ap.add_argument("--run", required=True)
    ap.add_argument("--max-size", dest="max_size", type=int, default=45)
    a = ap.parse_args(argv)
    d = K.LAB / "runs8" / "loop" / a.set / a.run
    st = json.loads((d / "states.json").read_text())
    cert = {i: {A.eq_key(parse_law(w)) for w in s["known"]} for i, s in st.items()}      # certified, whenever found
    rounds = sorted(int(p.stem.split("_r")[1]) for p in d.glob("texts_r*.json"))
    cnt = {i: {} for i in st}            # cumulative draws of each certified lemma
    N = {i: 0 for i in st}
    prev = None
    print(f"run {a.run}: {len(st)} laws, {len(rounds)} rounds")
    print(f"{'round':>5}{'samples':>9}{'cum N':>8}{'f1':>6}{'new certified':>15}{'predicted from the round before':>34}")
    for t in rounds:
        tx = json.loads((d / f"texts_r{t}.json").read_text())
        n_round = {i: 0 for i in st}
        new_round = 0
        for sp in tx["samples"]:
            i = sp["law"]
            for text in sp["texts"]:
                n_round[i] += 1
                e = CH.norm_eq(text)
                if e is None or size(e[0]) + size(e[1]) > a.max_size:
                    continue
                k = A.eq_key(e)
                if k in cert[i]:
                    if k not in cnt[i]:
                        new_round += 1
                    cnt[i][k] = cnt[i].get(k, 0) + 1
        pred = None
        if prev is not None:
            pred = sum(n_round[i] * prev[i][0] / prev[i][1] for i in st if prev[i][1])
        for i in st:
            N[i] += n_round[i]
        f1 = {i: sum(1 for c in cnt[i].values() if c == 1) for i in st}
        print(f"{t:>5}{sum(n_round.values()):>9}{sum(N.values()):>8}{sum(f1.values()):>6}{new_round:>15}"
              f"{('%.1f' % pred) if pred is not None else '-':>34}")
        prev = {i: (f1[i], N[i]) for i in st}
    return 0


if __name__ == "__main__":
    sys.exit(main() or 0)

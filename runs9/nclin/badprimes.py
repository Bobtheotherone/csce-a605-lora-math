"""runs9/nclin/badprimes.py (2026-12-03 06:0x): which CHARACTERISTICS the linear-model exclusion of p9.nclin misses.

p9.nclin decided the universal linear model x*y = a x + b y (a, b any operators) over F_2, F_3, F_5, F_7 and Q only.
For the order-five targets it answered ONE (1 in the ideal) there.  A linear model in characteristic p >= 11 was never
looked for (p9.linmod: prime fields 131-251 and 2x2 matrices over F_11, F_13 only).

Mirror argument.  Run the completion over Q and record every coefficient that is ever produced (Engine.c) or inverted
(Engine.inv).  For a prime p that divides none of their numerators and denominators, the completion over F_p performs
the SAME steps (word order and heap order do not look at coefficients; every nonzero coefficient stays nonzero mod p,
every exact cancellation stays a cancellation), so it also ends in ONE.  Hence a linear model in characteristic p >= 11
can only exist for p in BAD = primes dividing those numbers.  Each such p is then decided directly by p9.nclin over
F_p (ONE / PROPER = certified model / open).  A PROPER answer is a CANDIDATE only (independent check, A2/A7).

Human-written machinery (rule A1): Claude, lab agent.  No model weights."""
import json
import sys
import time
from fractions import Fraction

from sympy import factorint

from p9 import nclin as NC
from protected.phase5.terms5 import parse_law


class RecEngine(NC.Engine):
    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.seen = set()

    def _rec(self, v):
        if v:
            f = Fraction(v)
            self.seen.add(abs(f.numerator))
            self.seen.add(f.denominator)

    def c(self, v):
        r = super().c(v)
        self._rec(r)
        return r

    def inv(self, v):
        self._rec(v)
        r = super().inv(v)
        self._rec(r)
        return r


def q_run(gens, spec, secs, max_deg):
    small, wa, wb = NC.order_spec(spec)
    if small == "a":
        e = RecEngine(0, wa, wb, secs=secs, max_deg=max_deg)
        e.run(gens)
    else:
        e = RecEngine(0, wb, wa, secs=secs, max_deg=max_deg)
        e.run([{w.translate(NC.SWAP): c for w, c in g.items()} for g in gens])
    return e


def primes_of(nums, cap=10**12):
    ps, big = set(), []
    for n in nums:
        if n <= 1:
            continue
        if n > cap:
            big.append(n)
            continue
        ps.update(factorint(n).keys())
    return ps, big


def main():
    laws_file, out = sys.argv[1], sys.argv[2]
    secs = float(sys.argv[3]) if len(sys.argv) > 3 else 20.0
    laws = json.load(open(laws_file))["laws"]
    for L in laws:
        law = parse_law(L["law"])
        gens = NC.generators(law)
        longest = max((len(w) for g in gens for w in g), default=1)
        max_deg = max(12, 2 * longest)
        rec = {"id": L["id"], "law": L["law"], "q": None}
        t0 = time.time()
        for spec in NC.ORDERS:
            e = q_run(gens, spec, secs, max_deg)
            if e.status == "ONE":
                ps, big = primes_of(e.seen)
                rec["q"] = {"spec": spec, "status": "ONE", "n_coef": len(e.seen), "max_coef": max(e.seen),
                            "bad_primes": sorted(ps), "unfactored": [str(b) for b in big][:5]}
                break
            rec.setdefault("q_tries", []).append([spec, e.status])
        rec["q_secs"] = round(time.time() - t0, 1)
        todo = []
        if rec["q"]:
            todo = [p for p in rec["q"]["bad_primes"] if p > 7]
        rec["checked"] = {}
        for p in todo:
            r = NC.solve(law, L["law"], fields=(p,), secs=secs, max_deg=max_deg)
            rec["checked"][str(p)] = r["fields"].get(str(p)) if r["status"] != "MODEL" else "PROPER(MODEL)"
            if r["status"] == "MODEL":
                rec.setdefault("models", []).append(r["cert"])
                with open(out.replace(".jsonl", "_CANDIDATE.jsonl"), "a") as fo:
                    fo.write(json.dumps({"id": L["id"], "p": p, "cert": r["cert"]}) + "\n")
        with open(out, "a") as fo:
            fo.write(json.dumps(rec) + "\n")
        print(json.dumps({k: rec[k] for k in ("id", "q", "checked", "q_secs") if k in rec})[:600], flush=True)


if __name__ == "__main__":
    main()

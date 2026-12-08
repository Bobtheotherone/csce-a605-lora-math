"""Greedy minimisation of a forbidden step pattern against the simulated construction (rounds g15+).
Repeatedly deletes one atom of the body (keeping only atoms connected to a, b; negative atoms only while their
variables stay bound) as long as the smaller pattern still never occurs in a short simulation; then validates the
result on a longer one. Output: the minimal pattern and its violation count.
  python3 minimize.py NAME 'FORMULA' ROUND_SECONDS VALIDATE_SECONDS [SEED]
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import collections
import random
import sys
import time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import pateval as PE  # noqa: E402
from p9 import greedy9663 as G  # noqa: E402

NEG = ("undef", "notu", "nyy", "neq")


def variables(at):
    return [z for z in at[1:] if z not in ("a", "b")]


def prune(atoms, heads):
    """keep the positive atoms connected to a/b; negative atoms whose variables are all bound by kept positives"""
    pos = [x for x in atoms if x[0] not in NEG]
    bound = set(); keep = []
    changed = True
    while changed:
        changed = False
        for at in pos:
            if at in keep:
                continue
            vs = variables(at)
            if "a" in at[1:] or "b" in at[1:] or any(v in bound for v in vs):
                keep.append(at); bound |= set(vs); changed = True
    neg = [x for x in atoms if x[0] in NEG and all(v in bound for v in variables(x))]
    hd = heads
    if heads is not None and not all(all(v in bound for v in variables(h)) for h in heads):
        return None
    return keep + neg, hd


def fmt_atom(at):
    k = at[0]
    if k == "undef":
        return f"~?[Vu9]: p({at[1]},{at[2]},Vu9)"
    if k == "notu":
        return f"~?[Su9,Xu9,Fu9]: (yy(Su9) & fv(Su9,Xu9,b) & p(Su9,Xu9,Fu9) & p(Xu9,Fu9,{at[1]}))"
    if k == "nyy":
        return f"~yy({at[1]})"
    if k == "eq":
        return f"{at[1]} = {at[2]}"
    if k == "neq":
        return f"{at[1]} != {at[2]}"
    return f"{k}({','.join(at[1:])})"


def to_formula(atoms, heads):
    body = " & ".join(fmt_atom(a) for a in atoms)
    vs = []
    for at in atoms + (heads or []):
        for z in variables(at):
            if z not in vs:
                vs.append(z)
    q = f"![{','.join(vs)}]: " if vs else ""
    if heads is None:
        return f"{q}~({body})"
    return f"{q}(({body}) => {' & '.join(fmt_atom(h) for h in heads)})"


def run(forms, secs, seed):
    stats = collections.Counter()
    t0 = time.time()
    while time.time() - t0 < secs:
        rnd = random.Random(seed)
        g = PE.H(rnd.choice([2, 3]), forms, stats)
        PE.drive(g, rnd, rnd.choice([1500, 4000, 8000]), rnd.choice([6, 10, 14]), rnd.choice([0, 10, 25]), rnd.choice([0.3, 0.6, 0.9]))
        seed += 1
    return stats, seed


def main():
    name, f, rs, vs_ = sys.argv[1], sys.argv[2], float(sys.argv[3]), float(sys.argv[4])
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 20000
    atoms, heads = PE.parse(f)
    cur = (atoms, heads)
    while True:
        cands = {}
        for i, at in enumerate(cur[0]):
            if at[0] in NEG:
                continue
            r = prune(cur[0][:i] + cur[0][i + 1:], cur[1])
            if r is None or not r[0]:
                continue
            key = to_formula(*r)
            cands.setdefault(key, r)
        if not cands:
            break
        forms = {k: v for k, v in cands.items()}
        try:
            stats, seed = run(forms, rs, seed)
        except RuntimeError as e:
            print("evaluation error", e); break
        ok = [k for k in forms if stats[k] == 0]
        print(f"round: {len(cur[0])} atoms, {len(forms)} deletions tried, {len(ok)} still never occur ({stats['steps']} steps)", flush=True)
        if not ok:
            break
        best = min(ok, key=lambda k: (len(forms[k][0]), len(k)))
        cur = forms[best]
    final = to_formula(*cur)
    stats, seed = run({"final": cur}, vs_, seed)
    print(f"MINIMAL {name} violations={stats['final']} steps={stats['steps']}\n{final}", flush=True)


if __name__ == "__main__":
    main()

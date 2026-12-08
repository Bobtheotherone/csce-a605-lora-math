"""Evaluate the E9663 extension step on a finite structure (e.g. an FMB countermodel) in Python.
Input: Vampire FMB model text. Computes Y, level 1, level 2, (p2, bth2) exactly as gen_ext.py defines them, then checks
the conjectures c1..c7, c9 on (p2, bth2) and the invariants on (p, bth), printing witnesses.
Human-written (rule A1): Claude, lab agent, 2026-12-01."""
import re, sys, collections, itertools
txt = open(sys.argv[1]).read()
name = lambda e: int(e.replace("'fmb_$i_", "").replace("'", ""))
consts = {c: name(v) for c, v in re.findall(r"tff\((\w+)_definition,axiom,\w+ = ('fmb_\$i_\d+')\)", txt)}
atoms = collections.defaultdict(set)
for neg, pred, args in re.findall(r"(~?)(\w+)\(((?:'fmb_\$i_\d+',?)+)\)", txt):
    if not neg:
        atoms[pred].add(tuple(name(x) for x in args.split(",")))
dom = sorted(set(int(x) for x in re.findall(r"'fmb_\$i_(\d+)'", txt)))
a, b, w = consts["a"], consts["b"], consts["w"]
old = {t[0] for t in atoms["old"]}
P = {(x, y): z for (x, y, z) in atoms["p"]}
B = {(x, y): z for (x, y, z) in atoms["bth"]}

LTset = set(atoms["lt"])
LT = lambda x, y: (x, y) in LTset or (y == w and x != w)
def analyse(P, B, label):
    Rt = collections.defaultdict(set); F = collections.defaultdict(dict)
    for (x, y), z in P.items(): Rt[y].add(z)
    for (x, s), p in P.items():
        if (x, p) in P: F[s].setdefault(P[(x, p)], set()).add(x)
    born = {z: k for k, z in B.items()}
    code = lambda s, t: t in born and born[t][0] in Rt[s] and born[t][1] in F[s]
    out = []
    for (x, y), z in P.items():
        if (x, y) in B:
            if code(x, y): out.append(f"I3 birth {x}*{y}={z} is a code")
        else:
            if not code(x, y): out.append(f"I2 non-birth {x}*{y}={z} not a decode")
            elif z not in F[x].get(born[y][1], set()): out.append(f"I2 decode {x}*{y}={z} wrong value")
        if z == y: out.append(f"I6 left fixed point {x}*{y}={z}")
        if x == y == z: out.append(f"noidem {x}*{x}={x}")
        if P.get((y, z)) == x: out.append(f"nosemi {y}*({x}*{y}) = {x}")
        if x == y and P.get((x, z)) == x: out.append(f"noxxx {x}*({x}*{x}) = {x}")
        if (x, y) in B and not (LT(x, z) and LT(y, z)): out.append(f"wf birth {x}*{y}={z} not from older elements")
    for s in dom:
        for t in dom:
            if code(s, t) and (s, t) not in P: out.append(f"I4 code pair {s},{t} undefined")
    for s, m in F.items():
        for f, xs in m.items():
            if len(xs) > 1: out.append(f"I5 f_{s} not injective: {sorted(xs)} -> {f}")
    for y in dom:
        for c in Rt[y]:
            for f in F[y]:
                if (c, f) in P and (c, f) not in B: out.append(f"I7 code product {c}*{f} (for y={y}) not a birth")
    for (z, y), c in P.items():                                   # law closure
        for (x, y2), p in P.items():
            if y2 != y or (x, p) not in P: continue
            f = P[(x, p)]
            if (c, f) in P:
                u = P[(c, f)]
                if P.get((y, u)) != x: out.append(f"LAW instance x={x},y={y},z={z}: {y}*{u} = {P.get((y, u))} != {x}")
    print(f"[{label}]", "OK" if not out else "")
    for o in sorted(set(out))[:12]: print("   ", o)
    return Rt, F

print("domain", dom, "| a,b,w =", a, b, w, "| old", sorted(old))
print("p   :", "  ".join(f"{x}*{y}={z}" + ("(b)" if (x, y) in B else "") for (x, y), z in sorted(P.items())))
Rt, F = analyse(P, B, "old structure S")
Y = [y for y in sorted(old) if a in Rt[y] and b in F[y]]
xy = {y: sorted(F[y][b]) for y in Y}
P1 = dict(P); P1[(a, b)] = w
for y in Y:
    for x in xy[y]:
        if (y, w) in P1 and P1[(y, w)] != x: print("  level-1 clash at", y)
        P1[(y, w)] = x
Rt1 = collections.defaultdict(set)
for (x, y), z in P1.items(): Rt1[y].add(z)
L2 = collections.defaultdict(set)
for (z, yw), c in P1.items():
    if yw != w: continue
    for (x, yw2), p in P1.items():
        if yw2 != w or (x, p) not in P1: continue
        f = P1[(x, p)]
        if (c, f) in P1: L2[P1[(c, f)]].add(x)
P2 = dict(P1)
for u, xs in L2.items():
    if len(xs) > 1: print(f"  c1 FAILS: w*{u} forced to {sorted(xs)}")
    P2[(w, u)] = min(xs)
B2 = dict(B); B2[(a, b)] = w
print("Y =", Y, "x_y =", xy, "| level 2:", {u: sorted(xs) for u, xs in L2.items()})
analyse(P2, B2, "new structure S'")

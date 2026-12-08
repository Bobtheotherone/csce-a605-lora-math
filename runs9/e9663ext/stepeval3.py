"""Evaluate the ANTICIPATING E9663 step (gen_ext3.py) on a finite structure, e.g. a Vampire FMB countermodel.
Rt+(s) = Rt(s) u Up(s), Up(s) = {c : s = x*(c*x)}.  Computes level 1 and level 2 exactly as gen_ext3.py defines them,
checks every invariant on S and on S', and lists every law / virtual-law requirement of S' that is unmet (the
'level 3' requirements the explicit step does not make).
  python3 stepeval3.py MODEL.txt
Human-written (rule A1): Claude, lab agent, 2026-12-01."""
import re, sys, collections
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


def struct(P):
    Rt = collections.defaultdict(set); Up = collections.defaultdict(set); F = collections.defaultdict(dict)
    for (x, y), z in P.items():
        Rt[y].add(z)
    for (c, x), q in P.items():
        if (x, q) in P:
            Up[P[(x, q)]].add(c)
    for (x, s), p in P.items():
        if (x, p) in P:
            F[s].setdefault(P[(x, p)], set()).add(x)
    Rp = collections.defaultdict(set)
    for s in set(Rt) | set(Up):
        Rp[s] = Rt[s] | Up[s]
    return Rt, Up, Rp, F


def requirements(P):
    """all (s, t, x): law instance or virtual instance demands s*t = x"""
    Rt, Up, Rp, F = struct(P)
    req = collections.defaultdict(set)
    for s in dom:
        for c in Rp[s]:
            for f, xs in F[s].items():
                if (c, f) in P:
                    for x in xs:
                        req[(s, P[(c, f)])].add((x, "law" if c in Rt[s] else "virtual"))
    return req


def analyse(P, B, label):
    Rt, Up, Rp, F = struct(P)
    born = {z: k for k, z in B.items()}
    code = lambda s, t: t in born and born[t][0] in Rp[s] and born[t][1] in F[s]
    out = []
    for (x, y), z in P.items():
        if (x, y) in B:
            if code(x, y): out.append(f"nolate: birth {x}*{y}={z} is a code")
        else:
            if not code(x, y): out.append(f"dec: non-birth {x}*{y}={z} not a decode")
            elif z not in F[x].get(born[y][1], set()): out.append(f"dec: decode {x}*{y}={z} wrong value")
        if z == y: out.append(f"nolfp {x}*{y}={z}")
        if x == y == z: out.append(f"noidem {x}*{x}={x}")
        if P.get((y, z)) == x: out.append(f"nosemi {y}*({x}*{y}) = {x}")
        if x == y and P.get((x, z)) == x: out.append(f"noxxx {x}*({x}*{x}) = {x}")
        if (x, y) in B and not (LT(x, z) and LT(y, z)): out.append(f"wf birth {x}*{y}={z}")
    for s in dom:
        for t in dom:
            if code(s, t) and (s, t) not in P: out.append(f"closed: code pair {s},{t} undefined")
    for s, m in F.items():
        for f, xs in m.items():
            if len(xs) > 1: out.append(f"inj f_{s}: {sorted(xs)} -> {f}")
    for y in dom:
        for c in Rp[y]:
            for f in F[y]:
                if (c, f) in P and (c, f) not in B: out.append(f"codebirth {c}*{f} (y={y}, c in {'Rt' if c in Rt[y] else 'Up'}) not a birth")
    for (s, t), xs in requirements(P).items():
        vals = {x for x, k in xs}
        if len(vals) > 1 or P.get((s, t)) not in vals:
            out.append(f"REQ {s}*{t} = {P.get((s, t))} but required {sorted(xs)}")
    print(f"[{label}]", "OK" if not out else "")
    for o in sorted(set(out))[:16]: print("   ", o)
    return Rt, Up, Rp, F


print("domain", dom, "| a,b,w =", a, b, w, "| old", sorted(old))
print("p   :", "  ".join(f"{x}*{y}={z}" + ("(b)" if (x, y) in B else "") for (x, y), z in sorted(P.items())))
Rt, Up, Rp, F = analyse(P, B, "old structure S")
print("Up  :", {s: sorted(v) for s, v in Up.items() if v}, "| Rt+ extra:", {s: sorted(Up[s] - Rt[s]) for s in Up if Up[s] - Rt[s]})
Y = [y for y in sorted(old) if a in Rp[y] and b in F[y]]
xy = {y: sorted(F[y][b]) for y in Y}
P1 = dict(P); P1[(a, b)] = w
for y in Y:
    for x in xy[y]:
        if (y, w) in P1 and P1[(y, w)] != x: print("  level-1 clash at", y)
        P1[(y, w)] = x
Rt1, Up1, Rp1, F1 = struct(P1)
L2 = collections.defaultdict(set)
for c in Rp1[w]:
    for f, xs in F1[w].items():
        if (c, f) in P1:
            for x in xs:
                L2[P1[(c, f)]].add(x)
P2 = dict(P1)
for u, xs in L2.items():
    if len(xs) > 1: print(f"  level-2 clash: w*{u} forced to {sorted(xs)}")
    P2[(w, u)] = min(xs)
B2 = dict(B); B2[(a, b)] = w
print("Y =", Y, "x_y =", xy, "| Rt+(w) after level 1 =", sorted(Rp1[w]), "| F(w) =", {f: sorted(xs) for f, xs in F1[w].items()},
      "| level 2:", {u: sorted(xs) for u, xs in L2.items()})
analyse(P2, B2, "new structure S'")

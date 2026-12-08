"""Mine a minimal FORBIDDEN PATTERN from an extension-lemma countermodel: a set of p/bth atoms of the old structure S
that has no homomorphic match in any simulated reachable structure of the anticipating construction (GA).
  python3 patmine.py MODEL.txt [--keep-undef] [--distinct]
--keep-undef: the match must also leave a*b undefined (pattern + step pair);  --distinct: injective matches only.
Prints the minimal pattern as a TPTP formula  ~?[..]: (atoms)  ready to be added as an invariant template.
Human-written (rule A1): Claude, lab agent, 2026-12-01."""
import re, sys, collections, random
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")


def load_model(path):
    txt = open(path).read()
    name = lambda e: int(e.replace("'fmb_$i_", "").replace("'", ""))
    consts = {c: name(v) for c, v in re.findall(r"tff\((\w+)_definition,axiom,\w+ = ('fmb_\$i_\d+')\)", txt)}
    atoms = collections.defaultdict(set)
    for neg, pred, args in re.findall(r"(~?)(\w+)\(((?:'fmb_\$i_\d+',?)+)\)", txt):
        if not neg:
            atoms[pred].add(tuple(name(x) for x in args.split(",")))
    return consts, atoms


class Target:
    def __init__(self, g):
        self.T = dict(g.T)
        self.B = {k for k, h in g.how.items() if h == "fresh"}
        self.rev = collections.defaultdict(list); self.left = collections.defaultdict(list); self.right = collections.defaultdict(list)
        for (x, y), z in self.T.items():
            self.rev[z].append((x, y)); self.left[x].append((y, z)); self.right[y].append((x, z))


def match(pattern, tgt, undef=None, distinct=False, limit_nodes=2_000_000):
    """pattern: list of (kind, X, Y, Z) with kind in {'p','b'}; returns one assignment or None."""
    T, B = tgt.T, tgt.B
    atoms = list(pattern)
    nodes = [0]

    def ok_final(asg):
        if undef is not None and (asg.get(undef[0]), asg.get(undef[1])) in T:
            return False
        return True

    def cands(atom, asg):
        k, X, Y, Z = atom
        x, y, z = asg.get(X), asg.get(Y), asg.get(Z)
        if x is not None and y is not None:
            v = T.get((x, y))
            if v is not None and (z is None or v == z):
                yield (x, y, v)
        elif z is not None:
            for (p, q) in tgt.rev.get(z, ()):
                if (x is None or p == x) and (y is None or q == y):
                    yield (p, q, z)
        elif x is not None:
            for (q, v) in tgt.left.get(x, ()):
                yield (x, q, v)
        elif y is not None:
            for (p, v) in tgt.right.get(y, ()):
                yield (p, y, v)
        else:
            for (p, q), v in T.items():
                yield (p, q, v)

    def score(atom, asg):
        k, X, Y, Z = atom
        bound = sum(v in asg for v in (X, Y, Z))
        return (-(bound + (1 if (X in asg and Y in asg) else 0)), )

    def rec(rest, asg):
        nodes[0] += 1
        if nodes[0] > limit_nodes:
            raise TimeoutError
        if not rest:
            return dict(asg) if ok_final(asg) else None
        rest = sorted(rest, key=lambda a: score(a, asg))
        atom, rest2 = rest[0], rest[1:]
        k, X, Y, Z = atom
        for (x, y, z) in cands(atom, asg):
            if k == "b" and (x, y) not in B:
                continue
            new = {}
            okk = True
            for V, val in ((X, x), (Y, y), (Z, z)):
                cur = asg.get(V, new.get(V))
                if cur is None:
                    if distinct and (val in asg.values() or val in new.values()):
                        okk = False; break
                    new[V] = val
                elif cur != val:
                    okk = False; break
            if not okk:
                continue
            asg.update(new)
            r = rec(rest2, asg)
            if r is not None:
                return r
            for V in new:
                del asg[V]
        return None
    try:
        return rec(atoms, {})
    except TimeoutError:
        return "TIMEOUT"


def targets():
    from p9 import greedy9663 as G

    class A: pass
    out = []
    for kmax, seed, gens in ((16, None, 2), (14, 3, 3), (16, 7, 2)):
        o = A(); o.kmax = kmax; o.secs = 100; o.report = 10 ** 9; o.order = "mixed"; o.seed = seed
        g = G.GA(gens); G.run_instances(g, o); out.append(("mixed", kmax, seed, gens, Target(g)))
    g = G.GA(2); it = G.dovetail(); done = 0
    while done < 15000:
        p, q = next(it)
        if p < g.n and q < g.n:
            g.step(p, q); done += 1
    out.append(("dovetail", 15000, None, 2, Target(g)))
    return out


def tptp(pattern, distinct=False):
    vs = sorted({v for a in pattern for v in a[1:]})
    nm = {v: f"V{v}" for v in vs}
    body = " & ".join(("{p}" if k == "p" else "{bth}") + f"({nm[X]},{nm[Y]},{nm[Z]})" for k, X, Y, Z in pattern)
    if distinct and len(vs) > 1:
        body += " & " + " & ".join(f"{nm[u]} != {nm[v]}" for i, u in enumerate(vs) for v in vs[i + 1:])
    return f"~?[{','.join(nm[v] for v in vs)}]: ({body})"


def main():
    path = sys.argv[1]
    keep_undef, distinct = "--keep-undef" in sys.argv, "--distinct" in sys.argv
    consts, atoms = load_model(path)
    a, b = consts["a"], consts["b"]
    old = {t[0] for t in atoms["old"]}
    pat = [("p",) + t for t in sorted(atoms["p"]) if set(t) <= old] + [("b",) + t for t in sorted(atoms["bth"]) if set(t) <= old]
    pat = [x for x in pat if not (x[0] == "p" and ("b",) + x[1:] in pat)]       # a bth atom implies the p atom
    print("model: a,b =", a, b, "| S atoms:", len(pat))
    tg = targets()
    print("targets:", [(t[0], t[1], t[2], t[3], len(t[4].T)) for t in tg])
    undef = (a, b) if keep_undef else None

    def occurs(p):
        for t in tg:
            r = match(p, t[4], undef=undef, distinct=distinct)
            if r == "TIMEOUT":
                return "TIMEOUT"
            if r is not None:
                return (t[0], t[1], t[2], r)
        return None
    full = occurs(pat)
    print("full pattern occurs:", full)
    if full is not None:
        return
    # greedy deletion, trying p-atoms before bth-atoms, in random order
    cur = list(pat)
    random.Random(1).shuffle(cur)
    for atom in list(cur):
        trial = [x for x in cur if x != atom]
        if not trial:
            continue
        if keep_undef and not any(a in x[1:] for x in trial) or keep_undef and not any(b in x[1:] for x in trial):
            continue
        r = occurs(trial)
        if r is None:
            cur = trial
    print("minimal forbidden pattern:", cur)
    print("TPTP:", tptp(cur, distinct))


if __name__ == "__main__":
    main()

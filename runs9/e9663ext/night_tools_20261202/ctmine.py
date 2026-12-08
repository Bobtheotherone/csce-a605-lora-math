"""Mine creation-time patterns local to the youngest element (agent-derived, 2026-12-02 ~08:50).
For each open sub-case (core case: every other variable strictly older than the youngest t): L_t = its atoms that
contain t (p, bth, nbth); candidates L_t + up to NMAX connected neighbour atoms; constraint: every variable other than
t is created before t, plus the sub-case's own ct atoms among the pattern's variables.  Candidates are counted on GA
final states (element ids = creation order); never-matched ones are candidate invariants (like ct_noage2).
  python3 ctmine.py OPEN_LIST CANDS_TSV NMAX SECONDS SEED0 OUT_JSON
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, re, json, itertools, random, time, collections
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext")
import pateval as PE
from p9 import greedy9663 as G
import gen_ext27 as g27

ATOM = re.compile(r"(~?)(p|bth|ct)\(([A-Za-z0-9_]+),([A-Za-z0-9_]+)(?:,([A-Za-z0-9_]+))?\)")


def core_atoms(conj, t):
    if ": ~(" not in conj: return None            # implication members (heads) are skipped here
    body = conj.split(": ~(", 1)[1]
    body = re.sub(r"\(ct\([A-Za-z0-9_]+,[A-Za-z0-9_]+\) \| [A-Za-z0-9_]+ = [A-Za-z0-9_]+\)", "", body)
    out = []
    for neg, k, x, y, z in ATOM.findall(body):
        if k == "ct": out.append(("ct", x, y))
        elif k == "bth": out.append(("nbth" if neg else "bth", x, y, z))
        else:
            if neg: return None
            out.append(("p", x, y, z))
    return out


def canon(atoms, t):
    best = None
    for perm in itertools.permutations(atoms):
        m, out = {t: "T"}, []
        for a in perm:
            tt = [a[0]]
            for v in a[1:]:
                if v not in m: m[v] = f"V{len(m)}"
                tt.append(m[v])
            out.append(tuple(tt))
        key = tuple(sorted(out))
        if best is None or key < best: best = key
    return best


class Matcher:
    def __init__(self, g):
        self.g = g

    def exists(self, pat):
        g = self.g; T = g.T
        patp = [a for a in pat if a[0] in ("p", "bth", "nbth")]; cts = [a for a in pat if a[0] == "ct"]
        vars_ = sorted({v for a in pat for v in a[1:]})
        order, bound, rest = [], set(), list(patp)
        if not any("T" in a[1:] for a in rest): return False
        rest.sort(key=lambda a: ("T" not in a[1:]))
        while rest:
            rest.sort(key=lambda a: -sum(v in bound for v in a[1:]))
            a = rest.pop(0); order.append(a); bound |= set(a[1:])
        def ok_partial(e):
            Tv = e.get("T")
            if Tv is not None:
                for v, x in e.items():
                    if v != "T" and x >= Tv: return False
            for _, x, y in cts:
                if x in e and y in e and not e[x] < e[y]: return False
            return True
        def ext(i, e):
            if i == len(order): return True
            k, X, Y, Z = order[i]; x, y, z = e.get(X), e.get(Y), e.get(Z)
            if x is not None and y is not None:
                v = T.get((x, y)); cands = [(x, y, v)] if v is not None else []
            elif x is not None: cands = [(x, yy, v) for yy, v in g.left[x].items()]
            elif y is not None: cands = [(xx, y, v) for xx, v in g.right[y].items()]
            elif z is not None: cands = [(xx, yy, z) for (xx, yy) in g.rev.get(z, ())]
            else: cands = [(xx, yy, v) for (xx, yy), v in T.items()]
            for (xx, yy, v) in cands:
                if z is not None and v != z: continue
                fr = g.how.get((xx, yy)) == "fresh"
                if (k == "bth" and not fr) or (k == "nbth" and fr): continue
                e2 = dict(e); good = True
                for var, val in ((X, xx), (Y, yy), (Z, v)):
                    if var in e2 and e2[var] != val: good = False; break
                    e2[var] = val
                if good and ok_partial(e2) and ext(i + 1, e2): return True
            return False
        return ext(0, {})


def main():
    olist, cands_tsv, nmax, secs, seed, outp = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    g27.patch(cands_tsv)
    import gen_ext11 as g11, ycase
    open_ = {l.strip()[2:] for l in open(olist).read().splitlines() if l.strip().startswith("y_")}
    cands, cover = {}, collections.defaultdict(set)
    for L in sorted({n.split("__")[0] for n in open_}):
        if L not in g11.FAM: continue
        for nm, k, t, conj in ycase.subproblems(L, g11.FAM[L]):
            if nm not in open_: continue
            A = core_atoms(conj, t)
            if A is None: continue
            Lt = [a for a in A if a[0] != "ct" and t in a[1:]]
            if not Lt: continue
            vt = {v for a in Lt for v in a[1:]} - {t}
            nbr = [a for a in A if a[0] != "ct" and t not in a[1:] and set(a[1:]) & vt]
            for r in range(0, nmax + 1):
                for S in itertools.combinations(nbr, r):
                    pat = Lt + list(S)
                    pv = {v for a in pat for v in a[1:]}
                    pat = pat + [a for a in A if a[0] == "ct" and a[1] in pv and a[2] in pv and t not in a[1:]]
                    if len(pat) > 7: continue
                    key = canon(pat, t)
                    cands.setdefault(key, pat); cover[key].add(nm)
    print(len(cands), "candidate patterns over", len({n for s in cover.values() for n in s}), "sub-cases", flush=True)
    alive = set(cands); t0 = time.time(); PE.DEADLINE[0] = t0 + secs; ns = 0
    try:
        while time.time() - t0 < secs and alive:
            rnd = random.Random(seed); g = G.GA(rnd.choice([2, 2, 3, 4]))
            ps, rc, pd = rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0])
            try:
                PE.drive(g, rnd, rnd.choice([300, 800, 1500]), ps, rc, pd)
            except G.Conflict:
                seed += 1; continue
            M = Matcher(g); ns += 1
            for key in list(alive):
                if M.exists(list(key)): alive.discard(key)
            seed += 1
    except PE.Deadline:
        pass
    covered = set().union(*[cover[k] for k in alive]) if alive else set()
    print(f"states {ns}; never matched {len(alive)} of {len(cands)}; sub-cases covered {len(covered)}")
    bym = collections.Counter(n.split("__")[0] for n in covered); print(dict(bym))
    json.dump({"alive": [[list(a) for a in k] for k in alive], "covered": sorted(covered), "states": ns}, open(outp, "w"))
    for k in sorted(alive, key=lambda k: -len(cover[k]))[:30]:
        print(f"{len(cover[k]):5d}  " + " & ".join(f"{a[0]}({','.join(a[1:])})" for a in k))


if __name__ == "__main__":
    main()

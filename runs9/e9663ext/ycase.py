"""Youngest-element case split for the current-step lemmas (round g14).
A lemma forbids a configuration of products around the pending pair (a,b). Expanding the defined predicates
(yy, fv, rtp, rt) turns it into finitely many pure product patterns. In any configuration some element t is the
youngest; every product of the pattern that involves t was created at t's birth step (the GA defines only products
that involve the new element), so the configuration is an instance of a step pattern at t, refuted by the
historical lemmas at t. One sub-problem per (pattern, youngest element):  ![vars]: ~(pattern & max(t))  [or => head].
The sub-problems together imply the lemma (the expansion is exact, merges use only fun and inj, and some element
of a finite configuration is the youngest by ct_tot).
  python3 ycase.py [LEMMA ...]       -> g14/y_<LEMMA>__<k>.p and g14/index.tsv
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import itertools
import re
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext11 as g11  # noqa: E402
import gen_ext12 as g12  # noqa: E402,F401

CONSTS = ("a", "b")


def split_top(s, sep):
    out, depth, cur = [], 0, ""
    i = 0
    while i < len(s):
        ch = s[i]
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if depth == 0 and s.startswith(sep, i):
            out.append(cur.strip()); cur = ""; i += len(sep); continue
        cur += ch; i += 1
    out.append(cur.strip())
    return out


def strip_par(s):
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        d = 0
        for i, ch in enumerate(s):
            d += ch == "("; d -= ch == ")"
            if d == 0 and i < len(s) - 1:
                return s
        s = s[1:-1].strip()
    return s


def parse(f):
    """-> (vars, body atoms, head) ; head None (forbidden pattern) or an atom string"""
    f = f.strip(); vs = []
    m = re.match(r"^!\[([^\]]*)\]:\s*(.*)$", f)
    if m:
        vs = [v.strip() for v in m.group(1).split(",")]; f = m.group(2).strip()
    f = strip_par(f)
    if f.startswith("~"):
        body, head = strip_par(f[1:]), None
    else:
        parts = split_top(f, "=>")
        assert len(parts) == 2, f
        body, head = strip_par(parts[0]), strip_par(parts[1])
    atoms = []
    for a in split_top(body, "&"):
        a = strip_par(a)
        assert not a.startswith("?") and "|" not in a, ("unsupported body", a)
        atoms.append(a)
    return vs, atoms, head


def atom(a):
    m = re.match(r"^([a-z_0-9]+)\(([^()]*)\)$", a)
    if m:
        return (m.group(1),) + tuple(x.strip() for x in m.group(2).split(","))
    m = re.match(r"^([A-Za-z0-9_]+)\s*(!=|=)\s*([A-Za-z0-9_]+)$", a)
    assert m, a
    return ("eq" if m.group(2) == "=" else "neq", m.group(1), m.group(3))


class Fresh:
    def __init__(self):
        self.n = 0

    def __call__(self, base="E"):
        self.n += 1
        return f"{base}{self.n}"


def expand(atoms, fresh):
    """-> list of disjuncts; each a list of tuples ('p',x,y,z) / ('bth',x,y,z) / ('eq'|'neq',x,y)"""
    alts = [[]]
    for a in atoms:
        t = atom(a)
        opts = []
        if t[0] == "yy":
            y = t[1]; x = fresh("X")
            for r in rtp_opts(y, "a", fresh):
                opts.append(r + fv_atoms(y, x, "b", fresh))
        elif t[0] == "fv":
            opts.append(fv_atoms(t[1], t[2], t[3], fresh))
        elif t[0] == "rtp":
            opts.extend(rtp_opts(t[1], t[2], fresh))
        elif t[0] == "rt":
            opts.append([("p", fresh("R"), t[1], t[2])])
        elif t[0] == "p":
            opts.append([t])
        elif t[0] == "bth":
            opts.append([t, ("p",) + t[1:]])
        elif t[0] in ("eq", "neq"):
            opts.append([t])
        else:
            raise ValueError(a)
        alts = [x + o for x in alts for o in opts]
    return alts


def fv_atoms(y, x, f, fresh):
    pp = fresh("P")
    return [("p", x, y, pp), ("p", x, pp, f)]


TYPED = [False]
CT_L2V = [False]     # round g23: ct_l2 replaced by ct_l2v - level-2 products can be VIRTUAL, so (i) Rt-membership by a
                     # non-birth r*s = c with s older than r is a case of its own (no longer a case of Up), and
                     # (ii) translate() renders a level-2 product t*u = v either regularly or virtually.


def rtp_opts(s, c, fresh):
    r = fresh("R"); xx = fresh("X"); qq = fresh("Q")
    up = [("p", c, xx, qq), ("p", xx, qq, s)]
    if TYPED[0]:
        opts = [[("bth", r, s, c), ("p", r, s, c)], [("p", r, s, c), ("nbth", r, s, c), ("ct", r, s)], up]
        if CT_L2V[0]:
            opts.append([("p", r, s, c), ("nbth", r, s, c), ("ct", s, r)])
        return opts
    return [[("p", r, s, c)], up]


def normalise(conj, protect):
    """merge by fun (p(X,Y,Z1) & p(X,Y,Z2) -> Z1=Z2) and inj (p(X,Y,P),p(X,P,F),p(X2,Y,P2),p(X2,P2,F) -> X=X2);
    substitution prefers constants and protected (quantified) variables. Returns (conj, extra equalities) or None."""
    conj = list(dict.fromkeys(conj)); eqs = []
    def rank(v):
        return 0 if v in CONSTS else 1 if v in protect else 2
    changed = True
    while changed:
        changed = False
        ps = [t for t in conj if t[0] == "p"]
        pair = None
        for t1, t2 in itertools.combinations(ps, 2):
            if t1[1:3] == t2[1:3] and t1[3] != t2[3]:
                pair = (t1[3], t2[3]); break
        if pair is None:
            byval = {}
            for t in ps:
                byval.setdefault((t[1], t[2]), t[3])
            for t1, t2 in itertools.combinations(ps, 2):   # inj: same Y, same F, via different X
                x1, y1, p1 = t1[1:]; x2, y2, p2 = t2[1:]
                if y1 == y2 and x1 != x2:
                    f1 = byval.get((x1, p1)); f2 = byval.get((x2, p2))
                    if f1 is not None and f1 == f2:
                        pair = (x1, x2); break
        if pair is None:
            break
        u, v = sorted(pair, key=rank)
        if rank(v) <= 1:
            eqs.append(("eq", u, v))     # v is a constant or a quantified name: keep the identification explicit
        sub = lambda z: u if z == v else z
        conj = list(dict.fromkeys(tuple([t[0]] + [sub(z) for z in t[1:]]) for t in conj))
        eqs = [e if e == ("eq", u, v) else tuple([e[0]] + [sub(z) for z in e[1:]]) for e in eqs]
        changed = True
    return conj, eqs


def fmt(t):
    if t[0] == "eq":
        return f"{t[1]} = {t[2]}"
    if t[0] == "nbth":
        return f"~bth({t[1]},{t[2]},{t[3]})"
    if t[0] == "neq":
        return f"{t[1]} != {t[2]}"
    return f"{t[0]}({','.join(t[1:])})"


def elements(conj):
    es = []
    for t in conj:
        if t[0] in ("p", "bth"):
            for z in t[1:]:
                if z not in es:
                    es.append(z)
    for c in CONSTS:
        if c not in es:
            es.append(c)
    return es


def subproblems(name, formula):
    vs, atoms, head = parse(formula)
    fresh = Fresh()
    out = []
    for k, conj in enumerate(expand(atoms, fresh)):
        r = normalise(conj, set(vs))
        if r is None:
            continue
        conj, eqs = r
        es = elements(conj)
        allv = [e for e in es if e not in CONSTS]
        for z in re.findall(r"\b[A-Z][A-Za-z0-9_]*\b", " ".join(fmt(e) for e in eqs) + " " + (head or "")):
            if z not in allv:
                allv.append(z)
        for t in es:
            if any((c[0] == "ct" and c[1] == t and c[2] != t) or (c[0] == "bth" and t in c[1:3] and c[3] != t) for c in conj):
                continue
            mx = " & ".join(f"(ct({e},{t}) | {e} = {t})" for e in es if e != t)
            body = " & ".join([fmt(c) for c in conj] + [fmt(e) for e in eqs] + ([mx] if mx else []))
            q = f"![{','.join(allv)}]: " if allv else ""
            f = f"{q}~({body})" if head is None else f"{q}(({body}) => {head})"
            out.append((f"{name}__{k}{t}", k, t, f))
    return out


def main():
    want = sys.argv[1:] or [k for k in g11.FAM if k not in ("lx_fww", "lm_M5", "lm_M1", "lm_ubirth", "lm_uyy", "lm_ww")]
    out = HERE / "g14"; out.mkdir(exist_ok=True)
    b0 = g11.slim(g11.base11(0))
    idx = []
    for L in want:
        subs = subproblems(L, g11.FAM[L])
        for nm, k, t, f in subs:
            (out / f"y_{nm}.p").write_text(f"% E9663 GA round g14: lemma {L}, pattern {k}, youngest element {t}\n" + b0 + f"fof(y_{nm}, conjecture, {f}).\n")
            idx.append(f"{L}\t{k}\t{t}\ty_{nm}")
        print(f"{L}: {len(subs)} sub-problems")
    (out / "index.tsv").write_text("\n".join(idx) + "\n")
    print("total", len(idx))


if __name__ == "__main__":
    main()


# ---------------------------------------------------------------- backward translation (round g15 candidates)
def translate(conj, eqs, head, t, virt=(), cross=()):
    """Sub-case (pattern conj, youngest t) -> the step pattern at t's birth: t becomes the new element w of the step
    on (a,b); products with t: value t = the birth (X,Y) = (a,b); s*t = v  -> yy(s) & fv(s,v,b) (level 1);
    t*u = v -> yy(v) & fv(v,X,b) & p(v,X,F) & p(X,F,u) (level 2). The original pending pair (a,b) becomes (A0,B0).
    Returns a TPTP formula string, or None when the sub-case is impossible outright."""
    used = {z for c in conj for z in c[1:]} | {z for e in eqs for z in e[1:]}
    if head is not None:
        used |= set(re.findall(r"\b[A-Z][A-Za-z0-9_]*\b", head))

    def pick(base):                           # names for the old pair that no pattern variable uses
        nm = base
        while nm in used:
            nm += "o"
        used.add(nm)
        return nm
    NA, NB = pick("A0"), pick("B0")
    ren = {"a": NA, "b": NB}
    R = lambda z: ren.get(z, z)
    T = R(t)
    sub = {}
    body = []
    k = [0]

    def nv(base):
        while True:
            k[0] += 1
            nm = f"{base}t{k[0]}"
            if nm not in used:
                used.add(nm)
                return nm
    for ci, c in enumerate(conj):
        c = (c[0],) + tuple(R(z) for z in c[1:])
        if c[0] == "ct":
            if c[2] == T and c[1] != T:
                continue                      # everything else is older than t
            if c[1] == T:
                return None                   # t older than something: impossible for the youngest
            body.append(c); continue
        if c[0] == "nbth":
            if c[3] == T:
                return None                   # a product with value t is t's birth
            if T in c[1:3]:
                continue                      # L1 / L2 products of the step are not births
            body.append(c); continue
        if c[0] not in ("p", "bth"):
            body.append(c); continue
        x, y, z = c[1:]
        nt = (x, y, z).count(T)
        if nt == 0:
            body.append(c); continue
        if nt > 1:
            return None
        if z == T:
            for old, new in ((x, "a"), (y, "b")):
                if old in (NA, NB) or old in sub:
                    body.append(("eq", sub.get(old, old), new))
                else:
                    sub[old] = new
        elif c[0] == "bth":
            return None
        elif y == T:
            body += [("yy", x), ("fv", x, z, "b")]
        elif ci in cross:                                   # cross level-2 product (general route, round g27):
            X, F, CU, W = nv("X"), nv("F"), nv("CU"), nv("W")  # y = CU*(z*x_z), CU = x_W for some W in Y(a,b)
            body += [("yy", z), ("fv", z, X, "b"), ("p", z, X, F), ("p", CU, F, y), ("yy", W), ("fv", W, CU, "b")]
        elif ci in virt:                                    # virtual level-2 product: y = CU*(z*x_z), CU*a = b
            X, F, CU = nv("X"), nv("F"), nv("CU")
            body += [("yy", z), ("fv", z, X, "b"), ("p", z, X, F), ("p", CU, F, y), ("p", CU, "a", "b")]
        else:
            X, F = nv("X"), nv("F")
            body += [("yy", z), ("fv", z, X, "b"), ("p", z, X, F), ("p", X, F, y)]
    S = lambda zz: sub.get(zz, zz)
    body = [(c[0],) + tuple(S(z) for z in c[1:]) for c in body]
    body += [("eq",) + tuple(S(R(z)) for z in e[1:]) for e in eqs]
    A0, B0 = S(NA), S(NB)
    if T not in (A0, B0):
        body.append(("undef", A0, B0))
    elif A0 == T and B0 != T:
        body.append(("notu", B0))
    elif B0 == T and A0 != T:
        body.append(("nyy", A0))
    hd = None
    if head is not None:
        parts = []
        for disj in split_top(strip_par(head), "|"):        # disjunctive heads: translate each disjunct
            ht = atom(strip_par(disj))
            if ht[0] == "eq":
                l, r = S(R(ht[1])), S(R(ht[2]))
                if l == r:
                    return "TRUE"
                if not (T in (l, r)):
                    parts.append(f"{l} = {r}")             # t equal to an older element: impossible, dropped
            elif ht[0] == "bth":
                x, y, z = (S(R(v)) for v in ht[1:])
                if z == T:
                    if (x, y) == ("a", "b"):
                        return "TRUE"
                    parts.append(f"({x} = a & {y} = b)")
                elif T not in (x, y):                      # products with t as a factor are not births
                    parts.append(f"bth({x},{y},{z})")
            elif ht[0] == "p":                             # product disjunct (lx_rtwa): kept if t is not involved;
                x, y, z = (S(R(v)) for v in ht[1:])        # dropping a disjunct only strengthens the translation
                if T not in (x, y, z):
                    parts.append(f"p({x},{y},{z})")
            else:
                raise ValueError(head)
        hd = " | ".join(parts) if parts else None
        if hd is not None and len(parts) > 1:
            hd = f"({hd})"
    if any(T in c[1:] for c in body):
        return None
    def f1(c):
        if c[0] == "undef":
            return f"~?[Vu9]: p({c[1]},{c[2]},Vu9)"
        if c[0] == "notu":
            return f"~?[Su9,Xu9,Fu9]: (yy(Su9) & fv(Su9,Xu9,b) & p(Su9,Xu9,Fu9) & p(Xu9,Fu9,{c[1]}))"
        if c[0] == "nyy":
            return f"~yy({c[1]})"
        return fmt(c)
    txt = " & ".join(f1(c) for c in body)
    vs = []
    for v in re.findall(r"\b[A-Z][A-Za-z0-9_]*\b", txt + " " + (hd or "")):
        if v not in vs and v not in ("Vu9", "Su9", "Xu9", "Fu9"):
            vs.append(v)
    q = f"![{','.join(vs)}]: " if vs else ""
    return f"{q}~({txt})" if hd is None else f"{q}(({txt}) => {hd})"


def subcase_translations(name, formula):
    vs, atoms, head = parse(formula)
    fresh = Fresh()
    res = []
    for k, conj in enumerate(expand(atoms, fresh)):
        r = normalise(conj, set(vs))
        if r is None:
            continue
        conj, eqs = r
        for t in elements(conj):
            res.append((f"{name}__{k}{t}", translate(conj, eqs, head, t)))
    return res


def l2_left(conj, t):
    """indices of the products of conj with the youngest element t as LEFT factor only (level-2 products of t's step)"""
    return [i for i, c in enumerate(conj) if c[0] == "p" and c[1] == t and c[2] != t and c[3] != t]


def variants_g(idx):
    """general route (round g27): every level-2 product of t's step is regular, virtual or cross. Yields (suffix, virt,
    cross); the regular/virtual combinations keep the names of round g26 (suffix v<indices>), cross ones add x<indices>."""
    for code in itertools.product(range(3), repeat=len(idx)):
        virt = {idx[j] for j in range(len(idx)) if code[j] == 1}
        cross = {idx[j] for j in range(len(idx)) if code[j] == 2}
        suf = ("v" + "_".join(str(i) for i in sorted(virt)) if virt else "") + ("x" + "_".join(str(i) for i in sorted(cross)) if cross else "")
        yield suf, virt, cross


def subcase_translations_v(name, formula):
    """as subcase_translations, but every level-2 product of t's step is rendered regularly OR virtually: one
    translation per combination; the regular-only one keeps the old name, the others get suffix v<indices>."""
    vs, atoms, head = parse(formula)
    fresh = Fresh()
    res = []
    for k, conj in enumerate(expand(atoms, fresh)):
        r = normalise(conj, set(vs))
        if r is None:
            continue
        conj, eqs = r
        for t in elements(conj):
            idx = l2_left(conj, t)
            for m in range(1 << len(idx)):
                virt = {idx[j] for j in range(len(idx)) if m >> j & 1}
                suf = "" if not virt else "v" + "_".join(str(i) for i in sorted(virt))
                res.append((f"{name}__{k}{t}{suf}", translate(conj, eqs, head, t, virt)))
    return res

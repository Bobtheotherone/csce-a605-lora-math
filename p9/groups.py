"""p9.groups: small finite groups as multiplication tables (identity = 0), built from permutation generators with
sympy (agent-derived helper, 2026-12-02).  table(name) -> (mul, inv).  Names: C<n>, D<n> (dihedral of order 2n),
Dic<n> (dicyclic of order 4n; Dic2 = Q8), A4, S4, SL23 (= SL(2,3)), F20 (= AGL(1,5)), F21 (= Z7 x| Z3),
and direct products written with 'x', e.g. C2xC2, C3xC3, C2xC2xC2, C2xC4, S3xC3 (S3 = D3), C3xD3 ...
Human-written machinery (rule A1): Claude, lab agent.  No model weights."""
from functools import lru_cache
from itertools import product

from sympy.combinatorics import Permutation, PermutationGroup
from sympy.combinatorics.named_groups import AlternatingGroup, CyclicGroup, DihedralGroup, SymmetricGroup


def _dicyclic(n):
    # Dic_n inside S_{4n}: regular representation from the presentation <a, x | a^{2n}, x^2 = a^n, x a x^-1 = a^-1>
    N = 2 * n
    elems = [(i, j) for j in range(2) for i in range(N)]          # a^i x^j
    idx = {e: t for t, e in enumerate(elems)}

    def mul(p, q):
        (i1, j1), (i2, j2) = p, q
        if j1 == 0:
            return ((i1 + i2) % N, j2)
        # a^i1 x a^i2 x^j2 = a^(i1 - i2) x x^j2
        if j2 == 0:
            return ((i1 - i2) % N, 1)
        return ((i1 - i2 + n) % N, 0)                               # x^2 = a^n
    gens = [Permutation([idx[mul(g, e)] for e in elems]) for g in ((1, 0), (0, 1))]
    return PermutationGroup(gens)


def _frobenius(p, q, r):
    # Z_p x| Z_q with generator r of order q mod p, as permutations of Z_p: x -> x + 1, x -> r x
    return PermutationGroup([Permutation([(x + 1) % p for x in range(p)]), Permutation([(r * x) % p for x in range(p)])])


def _sl23():
    # SL(2,3) acting on the 8 nonzero vectors of F_3^2
    vecs = [(a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
    idx = {v: t for t, v in enumerate(vecs)}

    def perm(M):
        return Permutation([idx[((M[0][0] * a + M[0][1] * b) % 3, (M[1][0] * a + M[1][1] * b) % 3)] for a, b in vecs])
    return PermutationGroup([perm(((1, 1), (0, 1))), perm(((1, 0), (1, 1)))])


def _base(name):
    if name.startswith("Frob"):                                     # Frob<p>_<q>: Z_p x| Z_q, q | p-1
        p, q = (int(t) for t in name[4:].split("_"))
        r = next(r for r in range(2, p) if pow(r, q, p) == 1 and all(pow(r, d, p) != 1 for d in range(1, q)))
        return _frobenius(p, q, r)
    if name == "A5":
        return AlternatingGroup(5)
    if name.startswith("Dic"):
        return _dicyclic(int(name[3:]))
    if name.startswith("C"):
        return CyclicGroup(int(name[1:]))
    if name.startswith("D"):
        return DihedralGroup(int(name[1:]))
    if name == "S3":
        return DihedralGroup(3)
    if name == "Q8":
        return _dicyclic(2)
    if name == "A4":
        return AlternatingGroup(4)
    if name == "S4":
        return SymmetricGroup(4)
    if name == "SL23":
        return _sl23()
    if name == "F20":
        return _frobenius(5, 4, 2)
    if name == "F21":
        return _frobenius(7, 3, 2)
    raise ValueError(name)


@lru_cache(maxsize=None)
def table(name):
    parts = [list(_base(p).generate()) for p in name.split("x")]
    for P in parts:
        P.sort(key=lambda g: (not g.is_Identity, g.array_form))     # identity first
    elems = list(product(*[range(len(P)) for P in parts]))
    idx = {e: t for t, e in enumerate(elems)}
    pidx = [{tuple(g.array_form): t for t, g in enumerate(P)} for P in parts]
    m = len(elems)
    mul = [[0] * m for _ in range(m)]
    for a, ea in enumerate(elems):
        for b, eb in enumerate(elems):
            # (g h)(x) = g(h(x)): sympy's p*q applies p first, so g h = h * g in sympy notation
            prod_ = tuple(pidx[c][tuple((parts[c][eb[c]] * parts[c][ea[c]]).array_form)] for c in range(len(parts)))
            mul[a][b] = idx[prod_]
    inv = [next(b for b in range(m) if mul[a][b] == 0) for a in range(m)]
    # sanity: group axioms
    assert all(mul[0][a] == a == mul[a][0] for a in range(m))
    assert all(mul[mul[a][b]][c] == mul[a][mul[b][c]] for a in range(m) for b in range(m) for c in range(0, m, max(1, m // 7)))
    return mul, inv


def order(name):
    return len(table(name)[0])


def is_abelian(name):
    mul = table(name)[0]
    return all(mul[a][b] == mul[b][a] for a in range(len(mul)) for b in range(len(mul)))


if __name__ == "__main__":
    for nm in ("C2xC2", "S3", "Q8", "D4", "C2xC2xC2", "C2xC4", "C3xC3", "D5", "A4", "Dic3", "D6", "C2xC6", "D7",
               "Q8xC2", "D8", "Dic4", "C4xC4", "C2xC2xC2xC2", "D9", "C3xC6", "S3xC3", "D10", "Dic5", "F20", "F21",
               "C2xC10", "S4", "SL23", "D12", "C2xC2xC6", "Dic6"):
        mul, inv = table(nm)
        print(nm, len(mul), "abelian" if is_abelian(nm) else "nonabelian")

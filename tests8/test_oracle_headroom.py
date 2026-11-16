"""Tests of p8.headroom8's pure parts (no prover call, no stored run needed)."""
from protected.phase5.terms5 import parse_law, show_law

from p8 import headroom8 as H


def _eqs(n, shift=0):
    """n distinct canonical equation texts: x = x * (x * (... * y)) with growing depth."""
    out = []
    for d in range(1 + shift, n + 1 + shift):
        t = 1
        for _ in range(d):
            t = (0, t)
        out.append(show_law(parse_law(show_law((0, t)))))
    return out


def test_allowed_ids():
    assert H.allowed("L0000") and H.allowed("L0299")
    assert not H.allowed("L0300") and not H.allowed("L0437") and not H.allowed("H0207") and not H.allowed("Lxx")


def test_frac_sample_nested_and_ordered():
    lem = _eqs(40)
    prev = set()
    for p in H.PS:
        s = H.frac_sample(lem, p, "L0001")
        assert len(s) == max(1, round(p * 40))
        assert [lem.index(t) for t in s] == sorted(lem.index(t) for t in s)       # proof order kept
        assert prev <= set(s)                                                     # nested in p
        prev = set(s)
    assert H.frac_sample(lem, 1.0, "L0001") == lem
    assert H.frac_sample(lem, 0.05, "L0001") == H.frac_sample(lem, 0.05, "L0001")  # deterministic
    assert H.frac_sample([], 0.3, "x") == [] and H.frac_sample(lem, 0.0, "x") == []
    assert len(H.frac_sample(lem[:3], 0.05, "x")) == 1                            # never empty for p > 0


def test_far_third():
    lem = _eqs(9)
    assert H.far_third(lem) == lem[6:]
    assert H.far_third(lem[:2]) == lem[1:2]
    assert H.far_third([]) == []


def test_distractors_exclude_own():
    a, b, c = _eqs(20), _eqs(30, shift=10), _eqs(25, shift=40)
    lemmas = {"L0001": a, "L0002": b, "L0003": c}
    laws = {i: "x = (x * y) * x" for i in lemmas}
    d = H.distractors("L0002", lemmas, laws, 30)
    assert len(d) == 30 and len(set(d)) == 30
    assert not set(d) & set(b)
    assert set(d) <= set(a) | set(c)
    assert d == H.distractors("L0002", lemmas, laws, 30)


def test_candidates_per_experiment():
    a, b = _eqs(20), _eqs(40, shift=30)
    lemmas = {"L0001": a, "L0002": b}
    laws = {i: "x = (x * y) * x" for i in lemmas}
    q = {c["tag"]: c for c in H.queue()}
    assert len(q) == 3 + 4 * 3 + 3 * 3 and len({c["tag"] for c in H.queue()}) == len(H.queue())
    assert H.candidates(q["base_p000_b10"], "L0001", lemmas, laws) == []
    assert H.candidates(q["density_p100_b10"], "L0001", lemmas, laws) == a
    assert H.candidates(q["far_p000_b05"], "L0001", lemmas, laws) == a[14:]
    d = H.candidates(q["distract_p000_b20"], "L0001", lemmas, laws)
    assert len(d) == 30 and not set(d) & set(a)
    m = H.candidates(q["mixed_p030_b10"], "L0001", lemmas, laws)
    assert len(m) == 36 and len(set(m) & set(a)) == 6 and set(m) - set(a) == set(d)


def test_own_lemmas_drops_goal_and_law():
    proof = "\n".join([
        "% SZS output start Proof for p",
        "fof(f1,axiom,( ! [X0,X1] : (m(m(X0,X1),X0) = X0) ), file('p.p',law)).",
        "fof(f5,plain,( ! [X0,X1] : (m(m(X0,X1),X0) = X0) ), inference(cnf_transformation,[],[f1])).",
        "fof(f7,plain,( ! [X0,X1] : (m(X0,m(X0,X1)) = X0) ), inference(superposition,[],[f5,f5])).",
        "fof(f8,plain,( ! [X0,X1] : (m(m(X0,X1),X0) = X0) ), inference(superposition,[],[f5,f7])).",
        "fof(f9,plain,( ! [X0,X1] : (X0 = X1) ), inference(superposition,[],[f7,f5])).",
        "fof(f10,plain,( sK0 != sK1 ), inference(cnf_transformation,[],[f3])).",
        "fof(f11,plain,( $false ), inference(subsumption_resolution,[],[f10,f9])).",
        "% SZS output end Proof for p"])
    law = show_law(parse_law("x = (x * y) * x"))
    lem = H.own_lemmas(law, proof)
    assert len(lem) == 1                                    # f7 only: f8 is the law, f9 is x = y, f10 is not positive
    assert H.sym_key(parse_law(lem[0])) == H.sym_key(parse_law("x = x * (x * y)"))
    assert H.sym_key(parse_law("x = (x * y) * x")) == H.sym_key(parse_law("(x * y) * x = x"))

"""Tests of p8.closure8 that need neither the prover nor Lean (pure Python, under a second)."""
from protected.phase5.terms5 import dual, parse_law as P, show_law

from p8 import closure8 as C


def test_selftest():
    C.selftest()


def test_instance_direction_and_sides():
    gen, spec = P("x = (y*x)*(z*z)"), P("x = ((y*w)*x)*((u*u)*(u*u))")
    assert C.is_instance(spec, gen) and not C.is_instance(gen, spec)
    th, swapped = C.instance_subst(spec, gen)
    assert not swapped and C.apply_subst(gen, th) == spec
    assert C.is_instance(gen, gen)
    # a repeated pattern variable must be bound consistently
    assert not C.is_instance(P("x = (y*x)*(z*w)"), gen)
    # the sides of the specific law may be exchanged
    assert C.instance_subst(P("(y*x)*(z*z) = x"), gen)[1] is True


def test_duality_commutes_with_instances():
    gen, spec = P("x = (y*x)*(z*z)"), P("x = ((y*w)*x)*((u*u)*(u*u))")
    assert C.is_instance(dual(spec), dual(gen))
    assert dual(dual(gen)) == gen


def test_mirror_text_is_an_involution_and_mirrors_terms():
    s = ("fof(f1,axiom,(! [X0,X1,X2] : m(m(X1,X0),m(X2,X2)) = X0),file('p.p',law)).\n"
         "fof(f7,plain,(sK0 != m(sK1, m(sK0,sK2))),inference(superposition,[],[f5,f6])).\n")
    t = C.mirror_text(s)
    assert "m(m(X2,X2),m(X0,X1)) = X0" in t and "m(m(sK2,sK0),sK1)" in t
    assert "inference(superposition,[],[f5,f6])" in t and "file('p.p',law)" in t
    assert C.mirror_text(t).replace(" ", "") == s.replace(" ", "")


def test_mirror_chain_goals():
    w = P("x*x = (y*x)*x")
    ch = C.mirror_chain([(w, "m(X0,X0) = m(m(X1,X0),X0)"), (None, "X0 = X1")])
    assert ch[0][0] == dual(w) and ch[0][1] == "m(X0,X0) = m(X0,m(X0,X1))" and ch[1] == (None, "X0 = X1")


def test_generalise_gives_strictly_more_general_laws():
    a = P("x = (y*x)*(z*z)")
    gs = C.generalise(a)
    assert gs and all(C.is_instance(a, g) and not C.is_instance(g, a) for g in gs)
    assert "x = (y*z)*(w*w)" in {show_law(g) for g in gs}


def test_candidate_pairs_ranks_instances_first_and_respects_k():
    a = P("x = (y*x)*(z*z)")
    concl = {"A1": P("x = ((y*w)*x)*((u*u)*(u*u))"), "A2": P("x = (y*y)*(x*z)"), "A3": P("x = y*(x*z)"), "A4": a}
    prs = C.candidate_pairs({"B": a}, concl, "prem", k=5)
    assert [(r["c"], r["kind"]) for r in prs] == [("A4", "same"), ("A1", "instance"), ("A2", "shape")]
    assert [r["rank"] for r in prs] == [0, 1, 2]
    assert len(C.candidate_pairs({"B": a}, concl, "prem", k=1)) == 1
    # the model direction groups by the conclusion: B is an instance of the model law M
    prs = C.candidate_pairs({"M": a}, {"B1": concl["A1"], "B2": concl["A3"]}, "concl", k=2)
    assert [(r["p"], r["c"], r["kind"]) for r in prs] == [("M", "B1", "instance")]


def test_compose_trivial_puts_the_solved_law_first():
    a = P("x = (y*x)*(z*z)")
    ch = C.compose_trivial(a, "proof of A from B", [(None, "proof of x = y from A")])
    assert ch == [(a, "proof of A from B"), (None, "proof of x = y from A")]

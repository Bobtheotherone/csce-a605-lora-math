"""CPU unit tests of p8/sample8.py (no model, no GPU).  Run from lab/ with PYTHONPATH = lab/compat;lab:
    python -m pytest tests8/test_sampler.py -q
"""
import itertools
import json
import math
import random
from pathlib import Path

import pytest

from protected.phase5.terms5 import canon, mirror, parse_law, show_law
from p8 import sample8 as S

LAB = Path(__file__).resolve().parents[1]
FREE, SHOW = S.FREE, S.SHOW


def parses(s):
    try:
        parse_law(s)
        return True
    except Exception:
        return False


def all_strings(alphabet, n):
    for k in range(0, n + 1):
        for t in itertools.product(alphabet, repeat=k):
            yield "".join(t)


# ---------------------------------------------------------------- (1) character acceptor
@pytest.mark.parametrize("alphabet,n", [("xy*()=", 7), ("x*()=", 8), ("x*()= ", 7)])
def test_free_is_exactly_parse_law(alphabet, n):
    valid, accepted_prefix, strings = set(), set(), []
    for s in all_strings(alphabet, n):
        strings.append(s)
        st = FREE.feed(FREE.start(), s)
        ok = parses(s)
        assert FREE.complete(st) == ok, s                            # complete <=> parse_law accepts
        if ok:
            valid.add(s)
        if st is not None:
            accepted_prefix.add(s)
            c = s + FREE.shortest_completion(st)                     # every accepted prefix is extendable
            assert parses(c), (s, c)
            assert FREE.complete(FREE.feed(FREE.start(), c))
    prefixes = {v[:i] for v in valid for i in range(len(v) + 1)}
    assert prefixes <= accepted_prefix
    for s in strings:                                                # a refused prefix starts no valid string
        if s not in accepted_prefix:
            assert s not in prefixes


def enumerate_language(g, n):
    """every complete string of length <= n, by walking the acceptor's own allowed characters."""
    out, todo = set(), [("", g.start())]
    while todo:
        s, st = todo.pop()
        if g.complete(st):
            out.add(s)
        if len(s) < n:
            for c in g.allowed(st):
                todo.append((s + c, g.step(st, c)))
    return out


def small_terms(ops, nv):
    if ops == 0:
        return list(range(nv))
    out = []
    for k in range(ops):
        for a in small_terms(k, nv):
            for b in small_terms(ops - 1 - k, nv):
                out.append((a, b))
    return out


def test_show_mode_is_the_image_of_show_law():
    n = 13                                                           # at most 2 products a side and 5 variables
    lang = enumerate_language(SHOW, n)
    terms = [t for o in range(3) for t in small_terms(o, 5)]
    image = set()
    for l in terms:
        for r in terms:
            s = show_law(canon(l, r))
            if len(s) <= n:
                image.add(s)
                if len(s) < n:
                    image.add(" " + s)
    assert lang == image
    assert len(lang) > 100


def test_show_mode_strings_round_trip():
    for s in enumerate_language(SHOW, 13):
        assert show_law(parse_law(s)) == s.strip(), s
        assert FREE.complete(FREE.feed(FREE.start(), s))             # show language is inside the free language


def rand_term(rng, ops, nv):
    if ops == 0:
        return rng.randrange(nv)
    k = rng.randrange(ops)
    return (rand_term(rng, k, nv), rand_term(rng, ops - 1 - k, nv))


def test_random_laws_are_accepted_in_both_modes():
    rng = random.Random(5)
    for _ in range(2000):
        law = canon(rand_term(rng, rng.randint(0, 7), rng.randint(1, 10)), rand_term(rng, rng.randint(0, 7), 10))
        s = show_law(law)
        for g in (FREE, SHOW):
            assert S.first_block(s, g) is None, s
            assert S.first_block(" " + s, g) is None, s
        assert S.first_block(s[:-1] + "(", FREE) is not None


def test_examples():
    al, done = S.prefix_info("x*(y", FREE)
    assert al == frozenset("*) ") and not done
    al, done = S.prefix_info("x*y = z", FREE)
    assert done and al == frozenset("* ")
    assert S.prefix_info("x*y)", FREE) is None
    assert S.prefix_info("x = y = ", FREE) is None
    assert S.prefix_info("xy", FREE) is None
    al, done = S.prefix_info("x*y", SHOW)
    assert al == frozenset(" ") and not done
    al, done = S.prefix_info("(x*y)", SHOW)
    assert al == frozenset("*")                                      # "(x*y) = ..." is not what show_law prints
    assert S.prefix_info("(x)", SHOW) is None and S.prefix_info("x*y*", SHOW) is None
    assert S.prefix_info("y", SHOW) is None                          # names in order of first occurrence
    al, done = S.prefix_info("x*y = ", SHOW)
    assert al == frozenset("xyz(")
    assert S.first_block("x*y = z", SHOW) is None and S.first_block("x*z = y", SHOW) == 2
    assert S.first_block("x*(x*y", FREE) == 6                        # unfinished: index len(text)
    assert S.first_block("x*y = e", FREE) == 6                       # 'e' is outside the ten variables
    g = S.EqGrammar(mode="free", max_depth=1)
    assert g.feed(g.start(), "(x*(") is None and g.feed(g.start(), "(x*y)*(z") is not None


@pytest.mark.parametrize("g", [FREE, SHOW, S.EqGrammar(mode="free", canon_vars=True),
                               S.EqGrammar(mode="show", canon_vars=False)])
def test_min_completion_is_minimal(g):
    rng = random.Random(11)
    for _ in range(300):
        st = g.start()
        for _ in range(rng.randint(0, 14)):
            if not g.allowed(st):                                    # show mode: a finished product on the right
                assert g.complete(st)
                break
            st = g.step(st, rng.choice(sorted(g.allowed(st))))
        m = g.min_completion(st)
        assert g.complete(g.feed(st, g.shortest_completion(st)))
        level = {st}
        for _ in range(min(m, 6)):                                   # nothing complete in fewer than m characters
            assert not any(g.complete(x) for x in level)
            level = {g.step(x, c) for x in level for c in g.allowed(x)}


# ---------------------------------------------------------------- token lift (toy vocabulary)
TOY = {0: "x", 1: "y", 2: "*", 3: "(", 4: ")", 5: "=", 6: " ", 7: "))", 8: ")*(", 9: " = ", 10: "\n", 11: ")\n",
       12: "x*(", 13: "q", 14: "x\ny", 15: "((", 16: "y)\n\n", 17: "z", 18: ")))", 19: "", 20: " =", 21: "(x*y)"}


def brute_allowed(lift, st, remaining):
    g, out = lift.g, set()
    for tid, s in lift.body.items():
        s2 = g.feed(st, s)
        if s2 is not None and (remaining is None or g.min_completion(s2) + int(lift.need_stop) <= remaining - 1):
            out.add(tid)
    for tid, head in lift.stop.items():
        if g.complete(g.feed(st, head)) and (remaining is None or remaining >= 1):
            out.add(tid)
    return out


def walk(lift, rng, max_new, check=False):
    st, toks = lift.start(), []
    for s in range(max_new):
        al = lift.allowed(st, max_new - s)
        if check:
            assert set(al.tolist()) == brute_allowed(lift, st, max_new - s)
            assert set(lift.allowed(st).tolist()) == brute_allowed(lift, st, None)
        assert len(al) > 0
        t = int(al[rng.randrange(len(al))])
        st = lift.advance(st, t)
        assert st is not None
        toks.append(t)
        if st == S.DONE:
            break
    return toks, st


def text_of(lift, toks):
    return "".join(lift.body[t] if t in lift.body else lift.stop[t] for t in toks)


@pytest.mark.parametrize("g", [FREE, SHOW])
def test_toy_lift_tables(g):
    lift = S.TokenLift(g, TOY, eos_ids=[99])
    assert 13 not in lift.body and 14 not in lift.stop and 19 not in lift.body       # foreign, text after the line end, empty
    assert lift.stop[11] == ")" and lift.stop[16] == "y)" and lift.stop[99] == "" and lift.cap == 4
    assert lift.missing_single_chars == sorted(set("wuvabcd"))
    st = g.feed(g.start(), "x*(y*(x*y")
    al = set(lift.allowed(st).tolist())
    assert 7 in al and 4 in al and 18 not in al and 10 not in al and 99 not in al    # "))" fits, ")))" does not
    assert lift.advance(st, 18) is None and lift.advance(st, 13) is None
    done = g.feed(g.start(), "x*y = z")
    assert {10, 99} <= set(lift.allowed(done).tolist()) and lift.advance(done, 10) == S.DONE
    assert len(lift.allowed(S.DONE)) == 0 and lift.advance(S.DONE, 0) is None


@pytest.mark.parametrize("g", [FREE, SHOW])
@pytest.mark.parametrize("max_new", [7, 12, 40])
def test_toy_masked_walks_always_end_in_a_valid_equation(g, max_new):
    lift = S.TokenLift(g, {k: v for k, v in TOY.items()}, eos_ids=[99])
    lift.missing_single_chars = []                                   # the toy has no w u v a b c d; x suffices here
    assert max_new >= lift.min_budget()
    rng = random.Random(3)
    for _ in range(400):
        toks, st = walk(lift, rng, max_new, check=True)              # cached rows == brute force at every step
        assert st == S.DONE and len(toks) <= max_new
        assert parses(text_of(lift, toks))
    assert lift.cold_calls == len(lift._cache)                       # one computation per abstract state


def test_lift_cache_key_is_exact_on_deep_states():
    for g in (FREE, SHOW):
        lift = S.TokenLift(g, TOY, eos_ids=[99])
        rng = random.Random(8)
        for _ in range(300):
            st = g.start()
            for _ in range(rng.randint(0, 40)):
                if not g.allowed(st):
                    break
                st = g.step(st, rng.choice(sorted(g.allowed(st) - {" "}) or [" "]))   # no idling on spaces: go deep
            rem = rng.choice([None, 3, 9, 30, 200])
            assert set(lift.allowed(st, rem).tolist()) == brute_allowed(lift, st, rem)


def check_tables(lift, n_walks, max_new, seed):
    tab = S.compile_tables(lift)
    col = {int(t): j for j, t in enumerate(tab["token_ids"])}
    rng = random.Random(seed)
    for _ in range(n_walks):
        st, s = lift.start(), 0
        for step in range(max_new):
            rem = max_new - step
            assert sorted(S.table_allowed(tab, s, rem).tolist()) == sorted(lift.allowed(st, rem).tolist())
            assert sorted(S.table_allowed(tab, s).tolist()) == sorted(lift.allowed(st).tolist())
            al = lift.allowed(st, rem)
            t = int(al[rng.randrange(len(al))])
            st, s = lift.advance(st, t), int(tab["next"][s, col[t]])
            if st == S.DONE:
                assert s == tab["done"] and len(S.table_allowed(tab, s)) == 0
                break
            assert tab["states"][s] == st
        assert st == S.DONE
    return tab


def test_compiled_tables_agree_with_the_lift():
    for g in (S.EqGrammar(mode="free", max_depth=5), S.EqGrammar(mode="show", max_depth=4, canon_vars=False)):
        lift = S.TokenLift(g, TOY, eos_ids=[99])
        tab = check_tables(lift, 200, 30, 6)
        assert tab["next"].shape == (len(tab["states"]) + 1, len(lift.body) + len(lift.stop))
    with pytest.raises(AssertionError):
        S.compile_tables(S.TokenLift(FREE, TOY))                     # unbounded depth: no finite table


# ---------------------------------------------------------------- token lift (the Qwen3 tokenizer, CPU)
needs_tok = pytest.mark.skipif(not S.TOKENIZER.exists(), reason="Qwen3 tokenizer file not found")


@needs_tok
def test_compiled_tables_with_the_qwen_vocabulary():
    lift = S.TokenLift(S.EqGrammar(mode="free", max_depth=12), S.load_vocab(), eos_ids=[151645, 151643])
    tab = check_tables(lift, 60, 72, 7)
    assert len(tab["states"]) == 4 * 13                              # side x expectation x depth 0..12


@pytest.fixture(scope="module")
def qwen():
    from tokenizers import Tokenizer
    return Tokenizer.from_file(str(S.TOKENIZER)), S.load_vocab()


@needs_tok
def test_qwen_vocab_and_training_targets(qwen):
    tok, vocab = qwen
    free, show = S.TokenLift(FREE, vocab, eos_ids=[151645, 151643]), S.TokenLift(SHOW, vocab, eos_ids=[151645, 151643])
    assert free.missing_single_chars == [] and len(free.body) > 100 and len(free.stop) > 2
    rows = json.loads((LAB / "runs8" / "data" / "step_rows_dev.json").read_text())[:400]
    in_alpha = [r["target"] for r in rows if set(r["target"]) <= FREE.alphabet]
    assert len(in_alpha) > 300
    for t in in_alpha:                                               # certified lemmas of non-target laws
        ids = tok.encode(" " + t + "\n", add_special_tokens=False).ids
        for lift in (free, show):
            st = lift.start()
            for s, x in enumerate(ids):
                assert x in set(lift.allowed(st, 72 - s).tolist()) or len(ids) > 72 - 0, (t, s)
                st = lift.advance(st, x)
                assert st is not None, (t, s)
            assert st == S.DONE, t


@needs_tok
@pytest.mark.parametrize("mode", ["free", "show"])
def test_qwen_masked_walks_always_end_in_a_valid_equation(qwen, mode):
    tok, vocab = qwen
    lift = S.TokenLift(FREE if mode == "free" else SHOW, vocab, eos_ids=[151645, 151643])
    rng = random.Random(4)
    for max_new in (lift.min_budget(), 16, 72):
        for _ in range(150):
            toks, st = walk(lift, rng, max_new)
            assert st == S.DONE
            text = tok.decode(toks, skip_special_tokens=True)
            assert parses(text.strip().split("\n")[0]), text         # the reading p8.arm8 applies to a sample
            if mode == "show":
                first = text.strip().split("\n")[0]
                assert show_law(parse_law(first)) == first


# ---------------------------------------------------------------- (2) sampling without replacement
@pytest.mark.parametrize("seed,vocab,depth,k", [(1, 3, 2, 3), (2, 3, 3, 2), (3, 4, 2, 2)])
def test_sbs_matches_exact_enumeration(seed, vocab, depth, k):
    r = S.sbs_check(seed, vocab, depth, k, runs=12000)
    assert r["duplicates_in_a_sample"] == 0 and r["wrong_logp"] == 0
    assert r["tv_ordered"] < 3 * r["tv_expected_noise"] + 0.005, r
    assert r["max_z_inclusion"] < 4.5 and r["tv_first"] < 0.03, r
    bad = S.sbs_check(seed, vocab, depth, k, runs=12000, condition=False)
    assert bad["tv_ordered"] > 3 * bad["tv_expected_noise"] + 0.005, bad     # the criterion above can fail
    rej = S.sbs_check(seed, vocab, depth, k, runs=6000, sampler="rejection")
    assert rej["tv_ordered"] < 3 * rej["tv_expected_noise"] + 0.005, rej


def test_sbs_basic_properties():
    nl, fin = S.toy_lm(7, 3, 3)
    leaves = S.enumerate_leaves(nl, fin, 4)
    assert abs(sum(math.exp(l) for l in leaves.values()) - 1) < 1e-9
    rng = random.Random(0)
    beam = S.stochastic_beam_search(nl, 1000, 4, fin, rng)           # k above the support: every sequence, once
    assert sorted(y for y, _, _ in beam) == sorted(leaves)
    for k in (1, 2, 5):
        for _ in range(200):
            beam = S.stochastic_beam_search(nl, k, 4, fin, rng)
            ys = [y for y, _, _ in beam]
            assert len(ys) == min(k, len(leaves)) == len(set(ys)) and all(fin(y) for y in ys)
            gs = [g for _, _, g in beam]
            assert gs == sorted(gs, reverse=True) and gs[0] == 0.0
            assert all(abs(phi - leaves[y]) < 1e-9 for y, phi, _ in beam)
    d = S.stochastic_beam_search(lambda y: {"a": math.log(0.25), "b": math.log(0.75)}, 2, 1, lambda y: len(y) == 1, rng)
    assert sorted(y for y, _, _ in d) == [("a",), ("b",)]            # dict form of next_logprobs
    ex = S.exact_ordered({"a": 0.5, "b": 0.3, "c": 0.2}, 2)
    assert abs(ex[("a", "b")] - 0.5 * 0.3 / 0.5) < 1e-12 and abs(sum(ex.values()) - 1) < 1e-12


def test_sbs_over_the_grammar_gives_distinct_valid_equations():
    """the callback a masked model would supply: uniform over the tokens the lift allows."""
    lift = S.TokenLift(SHOW, TOY, eos_ids=[99])
    lift.missing_single_chars = []
    max_new = 12

    def nl(prefix):
        st = lift.start()
        for t in prefix:
            st = lift.advance(st, t)
        al = lift.allowed(st, max_new - len(prefix)).tolist()
        return {t: -math.log(len(al)) for t in al}

    def fin(prefix):
        return len(prefix) > 0 and prefix[-1] in lift.stop
    beam = S.stochastic_beam_search(nl, 24, max_new, fin, random.Random(2))
    texts = [text_of(lift, y) for y, _, _ in beam]
    assert len(beam) == 24 and all(fin(y) for y, _, _ in beam) and all(parses(t) for t in texts)
    assert len({tuple(y) for y, _, _ in beam}) == 24


# ---------------------------------------------------------------- (3) deduplication
def test_eq_key_invariances():
    rng = random.Random(9)
    for _ in range(500):
        l, r = rand_term(rng, rng.randint(0, 5), 4), rand_term(rng, rng.randint(1, 5), 4)
        if l == r:
            continue
        k = S.eq_key((l, r))
        perm = list(range(4))
        rng.shuffle(perm)
        ren = lambda t: perm[t] if isinstance(t, int) else (ren(t[0]), ren(t[1]))
        assert S.eq_key((ren(l), ren(r))) == k and S.eq_key((r, l)) == k
        assert S.eq_key(show_law(canon(r, l))) == k and parse_law(k) in (canon(l, r), canon(r, l))
        assert S.eq_key(k) == k
    assert S.eq_key("x*y = y*x") == S.eq_key("b*a = a*b") == "x*y = y*x"
    assert S.eq_key("x*(y*z) = x") == S.eq_key("x = x*(y*z)")
    assert S.eq_key("x*(y*z) = x") != S.eq_key((mirror(parse_law("x*(y*z) = x")[0]), 0))    # duality is kept apart
    assert S.eq_key("x = y") is None and S.eq_key("x*y = x*y") is None and S.eq_key("x*(y = z") is None


def test_dedup_and_norm_agree_with_the_arm():
    from p8 import chain as CH
    texts = ["x*y = z", "a*b = c", "z = x*y", "x*y = x*y", "x = y", "x*(y", "(x*y)*z = x", "x*(x*x) = x", "u = (u*v)*w"]
    for t in texts:
        assert S.norm(t) == CH.norm_eq(t)
    d = S.dedup(texts)
    assert [(e["key"], e["count"], e["first"]) for e in d] == [("x = y*z", 3, 0), ("(x*y)*z = x", 2, 6), ("x = x*(x*x)", 1, 7)]
    assert all(parse_law(e["key"]) == e["eq"] for e in d)
    assert [e["key"] for e in S.dedup(texts, known=["u = v*w"])] == ["(x*y)*z = x", "x = x*(x*x)"]
    assert [e["key"] for e in S.dedup(texts, max_size=5)] == ["x = y*z"]
    smoke = json.loads((LAB / "runs8" / "arms" / "smoke_dev_s0" / "texts_r0.json").read_text())["texts"]
    for tx in smoke.values():
        for t in tx:
            assert S.norm(t) == CH.norm_eq(t)
        assert len(S.dedup(tx)) <= len({show_law(e) for e in map(S.norm, tx) if e is not None})

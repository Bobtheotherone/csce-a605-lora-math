"""Tests of p8/prompt8.py (alternative encodings of laws and lemmas).  Non-target data only:
runs8/data/proof_rows.json and runs8/data/step_rows.json.
  python -m pytest tests8/test_encodings.py -q
"""
import json

import pytest

from protected.phase5.terms5 import ParseError, parse_law, show_law
from p8 import common as K
from p8 import prompt8 as P
from p8 import steps8 as S

DATA = K.LAB / "runs8" / "data"


@pytest.fixture(scope="module")
def pairs():
    """Distinct (law, canonical text) pairs: every law and every lemma of proof_rows.json."""
    rows = json.loads((DATA / "proof_rows.json").read_text())
    out = []
    for r in rows:
        seen = set()
        for w in [r["law"]] + r["lemmas"]:
            c = show_law(parse_law(w))
            if c not in seen:
                seen.add(c)
                out.append((r["law"], c))
    return out


def test_examples():
    law = "x = ((y*z)*x)*w"
    assert P.encode(law, "infix") == law
    assert P.encode(law, "full") == "x = (((y*z)*x)*w)"
    assert P.encode(law, "lassoc") == "x = y*z*x*w"
    assert P.encode(law, "prefix") == "x = ***yzxw"
    assert P.encode(law, "prefix_sp") == "x = * * * y z x w"
    assert P.encode(law, "postfix") == "x = yz*x*w*"
    assert P.encode(law, "postfix_sp") == "x = y z * x * w *"
    t = "x*(y*z) = (x*y)*(z*(x*x))"
    assert P.encode(t, "full") == "(x*(y*z)) = ((x*y)*(z*(x*x)))"
    assert P.encode(t, "lassoc") == "x*(y*z) = x*y*(z*(x*x))"
    assert P.encode(t, "prefix") == "*x*yz = **xy*z*xx"
    assert P.encode(t, "postfix") == "xyz** = xy*zxx***"
    for n in P.NOTATIONS:
        assert P.decode(P.encode(t, n), n) == t
        assert P.is_exact(P.encode(t, n), n)


def test_lawvars_examples():
    law = "x = ((y*z)*x)*w"
    # (x*y)*z is a renaming of the law's subterm (y*z)*x: x->y, y->z, z->x
    assert P.encode("(x*y)*z = z", "infix", "lawvars", law) == "(y*z)*x = x"
    assert P.decode("(y*z)*x = x", "infix") == "(x*y)*z = z"
    # no product at all: nothing to align, canonical names stay
    assert P.encode("x = y", "infix", "lawvars", law) == "x = y"
    # the names are always distinct (a renaming)
    m = P.law_names(parse_law(law), parse_law("(x*y)*z = (w*u)*v"))
    assert len(set(m.values())) == len(m) == 6
    # min_size above every subterm: canonical naming
    assert P.encode("(x*y)*z = z", "infix", "lawvars", law, min_size=99) == "(x*y)*z = z"


@pytest.mark.parametrize("notation,bad", [
    ("prefix", "x = *x"), ("prefix", "x = **xy"), ("prefix", "x = xy"), ("prefix", "x = *xyz"), ("prefix", "*xy"),
    ("prefix", "x = y = z"), ("prefix", "x = (x*y)"), ("prefix", ""), ("prefix", "x ="), ("prefix", "= x"),
    ("prefix_sp", "x = * x"), ("prefix_sp", "x = * * x y"),
    ("postfix", "x = x*"), ("postfix", "x = xy"), ("postfix", "x = xy**"), ("postfix", "x = *xy"), ("postfix", ""),
    ("postfix_sp", "x = x y"), ("postfix_sp", "x = x y * *"),
    ("infix", "x = x*"), ("infix", "x = (x*y"), ("infix", "x = xy"), ("infix", "x = x*y)"), ("infix", "x == y"),
    ("full", "x = ()"), ("lassoc", "x = *y"), ("lassoc", "x = y**z"),
])
def test_decoders_reject(notation, bad):
    with pytest.raises(ParseError):
        P.decode(bad, notation)
    assert P.try_decode(bad, notation) is None


def test_decoders_accept_spacing_and_names():
    assert P.decode("  a = * *b c   a", "prefix") == "x = (y*z)*x"
    assert P.decode("a=bc*a*", "postfix") == "x = (y*z)*x"
    assert P.decode("a = b*c*a", "lassoc") == "x = (y*z)*x"
    assert P.decode("a = ((b*c)*a)", "full") == "x = (y*z)*x"


@pytest.mark.parametrize("notation", P.NOTATIONS)
def test_roundtrip_every_law_and_lemma(pairs, notation):
    """Exact round trip in both directions for every law and lemma of proof_rows.json, both namings."""
    for naming in P.NAMINGS:
        for law, c in pairs:
            e = P.encode(c, notation, naming, law)
            assert P.decode(e, notation) == c, (notation, naming, law, c, e)
            assert P.encode(P.decode(e, notation), notation, naming, law) == e, (notation, naming, law, c, e)
            if (notation, naming) == ("infix", "canon"):
                assert e == c


def test_law_keeps_its_names_under_lawvars(pairs):
    for law in sorted({p[0] for p in pairs}):
        assert P.encode(law, "infix", "lawvars", law) == show_law(parse_law(law))


def test_infix_canon_reproduces_p8step_v1():
    rows = json.loads((DATA / "step_rows.json").read_text())
    conv = P.convert_rows(rows, "infix", "canon")
    assert P.enc_id("infix", "canon") == S.PROMPT_ID
    for r, c in zip(rows, conv):
        assert c["prompt"] == r["prompt"] and c["target"] == r["target"] and c["law"] == r["law"]


@pytest.mark.parametrize("notation,naming", [("lassoc", "canon"), ("prefix_sp", "lawvars"), ("postfix", "canon")])
def test_convert_rows_roundtrip(notation, naming):
    rows = json.loads((DATA / "step_rows.json").read_text())[:3000]
    conv = P.convert_rows(rows, notation, naming)
    for r, c in zip(rows, conv):
        assert P.decode(c["target"], notation) == r["target"] == c["target_canon"]
        lines = c["prompt"].split("\n")
        law_line = next(ln for ln in lines if ln.startswith("Law: "))
        assert P.decode(law_line[5:], notation) == r["law"]
        known = [P.decode(ln[9:], notation) for ln in lines if ln.startswith("Derived: ")]
        assert known == P.known_of(r["prompt"])
        assert c["prompt"].endswith("Derived:") and c["prompt"].startswith(S.HEAD)


def test_alphabets():
    assert P.ALPHABETS["infix"] == S.ALPHABET
    assert "(" not in P.ALPHABETS["prefix"] and "(" not in P.ALPHABETS["postfix_sp"]
    for n in P.NOTATIONS:
        assert set(P.encode("x = ((y*z)*x)*w", n)) <= P.ALPHABETS[n]

"""Tests of the lassoc conversion of the recommended first-run rows (p8.prompt8 rows --src/--src-dev, reviewer's
extension of 2026-11-16).  CPU only.  Skipped when the converted files are not there."""
import json
import random

import pytest

from p8 import common as K
from p8 import prompt8 as P
from p8 import steps8 as S

DIRS = {"p8enc-lassoc-canon-v1_from_v2": ("lassoc", "canon"), "p8enc-infix-lawvars-v1_from_v2": ("infix", "lawvars")}


@pytest.mark.parametrize("sub", sorted(DIRS))
def test_converted_rows_round_trip_and_hashes(sub):
    D = P.OUT / sub
    if not (D / "step_rows_info.json").exists():
        pytest.skip("converted rows not built")
    notation, naming = DIRS[sub]
    info = json.loads((D / "step_rows_info.json").read_text())
    assert info["prompt"] == P.enc_id(notation, naming) and info["notation"] == notation and info["naming"] == naming
    for name in ("step_rows", "step_rows_dev"):
        assert K.sha_file(D / f"{name}.json") == info[name]["sha256"]
        src = K.LAB / info[name]["source"].replace("\\", "/")
        assert K.sha_file(src) == info[name]["source_sha256"]
        rows, conv = json.loads(src.read_text()), json.loads((D / f"{name}.json").read_text())
        assert len(rows) == len(conv) == info[name]["rows"]
        for i in random.Random(0).sample(range(len(rows)), 400):
            r, c = rows[i], conv[i]
            assert P.decode(c["target"], notation) == r["target"] == c["target_canon"] and c["law"] == r["law"]
            assert c["prompt"].startswith(S.HEAD + P.NOTE[notation]) and c["prompt"].endswith("Derived:")
            known = [P.decode(ln[len("Derived: "):], notation) for ln in c["prompt"].split("\n") if ln.startswith("Derived: ")]
            assert known == P.known_of(r["prompt"])
            assert set(c["target"]) <= P.ALPHABETS[notation]
            assert c["prompt"] == P.prompt(r["law"], P.known_of(r["prompt"]), notation, naming)


def test_lassoc_text_is_read_by_the_existing_parser():
    """lassoc output needs no new decoder at run time: terms5.parse_law (used by p8.chain.norm_eq) is left-associative."""
    from protected.phase5.terms5 import parse_law, show_law
    for t in ["x = ((y*z)*x)*w", "x*(y*z) = (x*y)*(z*(x*x))", "(x*y)*z = x*(y*z)"]:
        assert show_law(parse_law(P.encode(t, "lassoc"))) == t

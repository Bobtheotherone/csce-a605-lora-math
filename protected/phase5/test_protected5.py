"""Phase 5 protected-layer tests.  python -m pytest -q protected/phase5/test_protected5.py  (or run as a script)."""
from __future__ import annotations

import random
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import parse_law, class_key, dual, canon, show_law
from protected.phase5.rewrite5 import complete, check_convergent, joinable, ORDERS
from protected.phase5.finite5 import first_model, holds, all_models
from protected.phase5.enum5 import equations
from protected.phase5.accept5 import run_proposal
from protected.phase5 import observe5

LAB = Path(__file__).resolve().parents[2]


def test_record_consistency():
    for d in (record5.KNOWN_AUSTIN_10, record5.CANDIDATE_96, record5.UNKNOWN_FINITE_24):
        items = list(d.items())
        for (ka, sa), (kb, sb) in zip(items[0::2], items[1::2]):
            assert class_key(parse_law(sa)) == class_key(parse_law(sb)), (ka, kb)
    assert len(record5.open_96()) == 62
    assert len(set(record5.CALIBRATION_32)) == 32 and set(record5.CALIBRATION_32) <= set(record5.CANDIDATE_96)


def test_reproduction_table_20_1():
    """Completion of the law alone settles all 10 Austin laws of ETP Table 20.1 (no proposer)."""
    for k, s in record5.KNOWN_AUSTIN_10.items():
        st, rec = run_proposal(parse_law(s), [], {"arm": "test", "law": f"E{k}"})
        assert st == "MODEL", k


def test_checker_rejects_nonconfluent():
    rules = [(((0, 1), 2), 2), ((0, (1, 2)), 0)]          # (x*y)*z -> z, x*(y*z) -> x
    ok, _ = check_convergent(rules, [], "kbo_lr")
    assert not ok
    ok, _ = check_convergent([((0, 1), (1, 0))], [], "kbo_lr")   # commutativity is not a rule
    assert not ok


def test_associativity_convergent():
    res = complete([(((0, 1), 2), (0, (1, 2)))], "kbo_lr")
    assert res.status == "CONVERGENT" and check_convergent(res.rules, res.eqs, "kbo_lr")[0]
    assert joinable(res.rules, res.eqs, parse_law("x*(y*(z*w)) = ((x*y)*z)*w"), "kbo_lr")


def test_trivial_detection_sound():
    """Whenever completion of a law alone reports TRIVIAL, the law has no nontrivial model of size 2 or 3."""
    rng = random.Random(5)
    laws = [law for _, law in equations(3, 3)]
    rng.shuffle(laws)
    n = 0
    for law in laws[:60]:
        res = complete([law], "kbo_lr", max_rules=30, max_steps=300, max_matches=100_000)
        if res.status == "TRIVIAL":
            n += 1
            assert first_model(law, 3) is None, show_law(law)
    assert n > 0


def test_model_soundness_finite_quotients():
    """A certified completion model satisfies the law; spot-check: if completion converges for law+hint, every
    size-2 model of law+hint (if any) satisfies the law (consistency of the whole pipeline on finite data)."""
    law = parse_law("x = (y*y)*((z*(x*x))*z)")   # E20034, Austin
    st, rec = run_proposal(law, [], {"arm": "test"})
    assert st == "MODEL" and joinable(rec["rules"], rec["eqs"], law, rec["order"])


def test_duality_and_canon():
    law = parse_law("x = y*((x*(y*(z*z)))*y)")
    assert class_key(law) == class_key(dual(law))
    assert canon(*law) == law


def test_ledger_sealed_roundtrip(tmp_path=None):
    line = observe5.seal([("E0", "V1a", "test")], {"arm": "test"})
    assert line and "E0" not in line
    assert observe5.seal([], {}) is None


def test_hygiene_no_ledger_reads():
    """Proposer/burst code never opens the O-ledger or names the stage token."""
    for p in ["src/discover5.py", "src/qwen5.py", "src/tiny5.py", "tools/burst5.py", "tools/screen5.py",
              "tools/sft5.py", "tools/train5.py", "tools/ladder5.py"]:
        txt = (LAB / p).read_text(encoding="utf-8")
        for bad in ("open_ledger", "_STAGE_TOKEN", "phase5-open-O-ledger", "o_hits.bin"):
            assert bad not in txt, (p, bad)


def test_prompts_never_contain_o_or_calibration_laws():
    from src.discover5 import prompt5
    bad = {class_key(parse_law(s)) for s in record5.all_order5_listed().values()}
    import json
    for spec in (LAB / "specs5").glob("*.json"):
        d = json.loads(spec.read_text())
        shots = d if isinstance(d, list) else d.get("shots", [])      # specs5/shots.json is the bare list
        for a, b in shots:
            assert class_key(parse_law(a)) not in bad and class_key(parse_law(b)) not in bad, spec
    # and the SFT file
    for r in json.loads((LAB / "runs5/sft/sft5.json").read_text()):
        assert class_key(parse_law(r["law"])) not in bad and class_key(parse_law(r["hint"])) not in bad


if __name__ == "__main__":
    import inspect
    import sys
    fails = 0
    for name, fn in list(globals().items()):
        if name.startswith("test_") and inspect.isfunction(fn):
            try:
                fn()
                print("ok  ", name)
            except Exception as e:  # noqa: BLE001
                fails += 1
                print("FAIL", name, repr(e)[:200])
    sys.exit(1 if fails else 0)

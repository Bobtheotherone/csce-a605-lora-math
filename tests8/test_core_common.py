"""Tests of p8.common: the target firewall, the non-target law pools and the small helpers.

FIREWALL NOTE.  firewall_keys() is the lab's own gate: it reads the frozen open list and the other target lists
and returns the set of duality-class keys that must stay out of training data and development probes.  These tests
only count that set and test membership; no key and no target law is ever printed (the assertions below compare
counts, never the set itself, so that a failing assertion cannot print a target either)."""
import json
import re
from pathlib import Path

from protected.phase5.terms5 import dual, parse_law, show_law
from p8 import common as K

LAB = Path(__file__).resolve().parents[1]
_c = {}


def bad_keys():
    if "bad" not in _c:
        _c["bad"] = K.firewall_keys()
    return _c["bad"]


def test_firewall_keys_non_empty_and_stable():
    bad = bad_keys()
    assert isinstance(bad, set)
    assert len(bad) > 0
    assert sum(1 for k in bad if not isinstance(k, str)) == 0
    n_diff = len(K.firewall_keys() ^ bad)                             # a count only: a failing assert cannot show a key
    assert n_diff == 0                                                # two calls give the same set


def test_firewall_covers_the_frozen_open_list_file():
    """the frozen list is the one the code expects (hash only; the content is not looked at here)."""
    assert K.OPEN_LIST.exists()
    assert K.sha_file(K.OPEN_LIST) == K.OPEN_LIST_SHA


def test_dev_laws_never_returns_a_firewalled_law():
    bad = bad_keys()
    laws = K.dev_laws("train")
    assert len(laws) > 0
    assert all(isinstance(p, str) and isinstance(t, str) for p, t in laws)
    assert {p for p, _ in laws} <= {"dev_o6", "dev_o7"}
    leaks = sum(1 for _, t in laws if K.key(parse_law(t)) in bad)
    assert leaks == 0
    # also not through the dual law or a renaming
    leaks = sum(1 for _, t in laws if K.key(dual(parse_law(t))) in bad)
    assert leaks == 0


def test_dev_laws_fixed_order_and_no_duplicate_class():
    a, b = K.dev_laws("train"), K.dev_laws("train")
    assert a == b
    keys = [K.key(parse_law(t)) for _, t in a]
    assert len(keys) == len(set(keys))
    assert K.dev_laws("train", status=("HARD",)) == a                 # the default status


def test_dev_laws_other_status_values_also_pass_the_firewall():
    bad = bad_keys()
    pools = [json.loads((LAB / p).read_text())["laws"] for p in ("runs5/pools/dev_o6.json", "runs5/pools/dev_o7.json")]
    statuses = sorted({r["status"] for pool in pools for r in pool if r["split"] == "train"})
    assert "HARD" in statuses
    for st in statuses:
        laws = K.dev_laws("train", status=(st,))
        assert sum(1 for _, t in laws if K.key(parse_law(t)) in bad) == 0, st
    assert K.dev_laws("train", status=("NO-SUCH-STATUS",)) == []
    assert K.dev_laws("no-such-split") == []


def test_non_target_data_files_pass_the_firewall():
    """the files this push may use: proof rows, step rows, the dev set (ids below L0300 only)."""
    bad = bad_keys()
    rows = json.loads((LAB / "runs8" / "data" / "proof_rows.json").read_text())
    assert sum(1 for r in rows if K.key(parse_law(r["law"])) in bad) == 0
    dev = json.loads((LAB / "runs8" / "sets" / "dev.json").read_text())["laws"]
    low = {i: v for i, v in dev.items() if re.fullmatch(r"L\d{4}", i) and int(i[1:]) < 300}
    assert len(low) > 0
    texts = [v if isinstance(v, str) else v["law"] for v in low.values()]
    assert sum(1 for t in texts if K.key(parse_law(t)) in bad) == 0


def test_key_is_a_class_invariant():
    for text in ("x = (y*x)*x", "x*y = y*x", "x = y*((x*y)*z)", "x*(y*z) = (x*y)*z"):
        law = parse_law(text)
        k = K.key(law)
        assert isinstance(k, str) and k
        assert K.key(dual(law)) == k                                  # duality
        assert K.key((law[1], law[0])) == k                           # side swap
        assert K.key(parse_law(show_law(law).replace("x", "q").replace("y", "x"))) == k   # renaming
    assert K.key(parse_law("x = (y*x)*x")) != K.key(parse_law("x = (x*y)*y"))


def test_low_priority_does_not_raise():
    assert K.low_priority() is None
    assert K.low_priority() is None                                   # idempotent


def test_on_ac_returns_a_bool():
    assert isinstance(K.on_ac(), bool)


def test_now_and_log(capsys):
    assert re.fullmatch(r"\d{4}-\d\d-\d\d \d\d:\d\d:\d\d", K.now())
    K.log("abc", 3)
    out = capsys.readouterr().out
    assert re.fullmatch(r"\d\d:\d\d:\d\d abc 3\n", out)


def test_sha_file(tmp_path):
    p = tmp_path / "f.bin"
    p.write_bytes(b"abc")
    assert K.sha_file(p) == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    assert K.sha_file(str(p)) == K.sha_file(p)


def test_lab_path():
    assert K.LAB == LAB and (K.LAB / "p8" / "common.py").exists()

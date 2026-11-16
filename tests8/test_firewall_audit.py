"""Tests of p8.check8 (the phase-8 invariant checker).  They use a SYNTHETIC firewall built from one development law
(a non-target law, id L0000 of runs8/sets/dev.json, quoted in p8 smoke runs); the lab's frozen list is not loaded.
Run from lab/:  python -m pytest tests8/test_firewall_audit.py -q -p no:cacheprovider"""
import json
import os
import time

from protected.phase5.terms5 import dual, parse_law, show_law
from p8 import check8 as C
from p8 import common as K
from p8 import tptp

FAKE = "x = ((((y*(y*z))*z)*x)*x)*z"            # stands in for a firewall law
OTHER = "x = ((((y*(z*y))*z)*x)*x)*z"           # same shape, another class


def fake_fw():
    law = parse_law(FAKE)
    return C.Firewall(keys={K.key(law)}, listed={5001: K.key(law), 5002: K.key(parse_law(OTHER)), 4916: K.key(parse_law("x = y*x"))},
                      ten={4916}, template_numbers={5002})


def classes(text, fw):
    return [fw.classify_eq(l, r) for l, r in C.equations(text)]


def test_infix_forms_are_found():
    fw = fake_fw()
    assert classes(FAKE, fw) == ["fw"]
    assert classes("the law " + FAKE + " (see note) holds", fw) == ["fw"]
    assert classes(FAKE.replace("*", " ◇ "), fw) == ["fw"]
    assert classes(FAKE.replace("=", "≃"), fw) == ["fw"]
    assert classes("theorem t (G : Type) [Magma G] : ∀ x y z : G, " + FAKE.replace("*", " ◇ ") + " := by", fw) == ["fw"]


def test_renamed_swapped_and_dual_forms_are_found():
    fw = fake_fw()
    law = parse_law(FAKE)
    assert classes(show_law(dual(law)), fw) == ["fw"]
    assert classes(show_law((law[1], law[0])), fw) == ["fw"]
    assert classes("a = ((((b*(b*c))*c)*a)*a)*c", fw) == ["fw"]
    assert classes("X0 = ((((X1*(X1*X2))*X2)*X0)*X0)*X2", fw) == ["fw"]


def test_tptp_forms_are_found():
    fw = fake_fw()
    law = parse_law(FAKE)
    assert "fw" in classes(tptp.problem(law), fw)
    assert "fw" in classes("fof(law,axiom,![X,Y,Z]:(" + tptp.t2tptp(law[1], None).replace("m(", "mul(") + "=X)).", fw) or \
        "fw" in classes(tptp.eq2tptp(law), fw)
    assert classes(json.dumps({"p": tptp.problem(law)}), fw).count("fw") == 1


def test_other_laws_and_non_equations_are_not_hits():
    fw = fake_fw()
    assert classes(OTHER, fw) == ["tpl"]                       # the template class is told apart
    assert classes("x = (y*x)*z", fw) == [None]
    assert classes("a == b, c != d, e := f, g <= h, i >= j, k => l", fw) == []
    assert classes("for i in range(3): total = total * (i * i)", fw) == [None]
    assert classes("sK0 != sK1", fw) == []


def test_scan_file_counts_and_never_stores_the_law(tmp_path):
    fw = fake_fw()
    rows = [{"law": "x = (y*x)*z", "prompt": "Law: x = (y*x)*z\nKnown: x = y*x", "target": "x = x*x"},
            {"law": FAKE, "prompt": "Law: " + FAKE, "target": "x = y"}]
    f = tmp_path / "rows.json"
    f.write_text(json.dumps(rows), encoding="utf-8")
    r = C.scan_file(f, fw)
    assert r["mode"] == "json" and r["decl"] == 2
    assert r["decl_fw"] == {"n": 1, "where": ["row 1"]}
    assert r["fw"]["n"] == 2 and r["fw"]["where"] == ["row 1"]
    assert FAKE not in json.dumps(r)
    g = tmp_path / "out.jsonl"
    g.write_text(json.dumps({"id": "a", "tail": "nothing here"}) + "\n" + json.dumps({"id": "b", "laws": {"L1": FAKE}}) + "\n{broken " + FAKE + "\n", encoding="utf-8")
    r = C.scan_file(g, fw)
    assert r["decl_fw"]["where"] == ["line 2"] and r["fw"]["where"] == ["line 2", "line 3"]
    h = tmp_path / "log.txt"
    h.write_bytes(("first line\n" + FAKE + "\n").encode("utf-16"))          # PowerShell 5.1 redirection writes UTF-16
    assert C.scan_file(h, fw)["fw"]["where"] == ["line 2"]
    b = tmp_path / "blob.bin"
    b.write_bytes(b"\x00\x01\x02" + FAKE.encode())
    assert C.scan_file(b, fw)["mode"] == "binary"


def test_equation_numbers(tmp_path):
    fw = fake_fw()
    f = tmp_path / "notes.md"
    f.write_text("public: E4916\nlisted: E5001 and Equation5001\ntemplate: E5002\nother: E60000\nsmall: E4694, 1E5001, sha E5001abc\n", encoding="utf-8")
    r = C.scan_file(f, fw)
    assert r["e_listed"] == {"n": 2, "where": ["line 2"]}
    assert r["e_tpl"]["where"] == ["line 3"] and r["e_other"]["where"] == ["line 4"]
    assert "5001" not in json.dumps(r)


def test_scanner_cache_and_budget(tmp_path):
    fw = fake_fw()
    f = tmp_path / "a.txt"
    f.write_text(FAKE, encoding="utf-8")
    s = C.Scanner(fw, tmp_path / "cache.json", 60)
    res, left, bad = s.scan([f])
    assert s.fresh == 1 and not left and not bad and list(res.values())[0]["fw"]["n"] == 1
    s.save()
    s2 = C.Scanner(fw, tmp_path / "cache.json", 0)
    time.sleep(0.01)
    res2, left2, _ = s2.scan([f])                           # served from the cache although the budget is spent
    assert s2.fresh == 0 and not left2 and res2 == res
    g = tmp_path / "b.txt"
    g.write_text("x = y", encoding="utf-8")
    _, left3, _ = s2.scan([g])
    assert len(left3) == 1                                  # not scanned: budget


def test_static_scan_of_python_sources():
    quar = "external/" + "_quarantine" + "_trace_tree"
    bad = C.scan_py("from pathlib import Path\nrows = open(%r + '/index.json').read()\n" % quar)
    assert bad["paths"] and bad["paths"][0][0] == 2
    assert C.scan_py("'''docs may say never read %s'''\nx = 1\n" % quar)["paths"] == []
    r = C.scan_py("import json\nr = json.loads(line)\nw = r['witness']\nc = r.get('cert_id')\nok = 'gold' in r\n")
    assert sorted(k for _, k in r["reads"]) == ["cert_id", "gold", "witness"]
    r = C.scan_py("rec = {}\nrec['cert'] = 1\nv = rec['cert']\n")
    assert r["reads"] == [] and r["soft_reads"] == [(3, "cert")] and r["writes"] == [(2, "cert")]
    r = C.scan_py("p = 'external/ALPS/corpus/x.jsonl'\nv = row['cert']\nq = Path(p).parent / 'certs'\n")
    assert r["reads"] == [(2, "cert")] and r["paths"] and r["external"]
    assert C.scan_py("def f(:\n  x = r['witness']\n")["reads"] == [(2, "witness")]      # unparseable: raw lines


def _make_run(d, order_ok=True, with_prov=True):
    (d / "legs").mkdir(parents=True)
    if with_prov:
        prov = {k: 0 for k in C.PROV_KEYS}
        prov.update(arm="t", model=None, adapter=None, adapter_sha256=None, symbolic="rand", prompt="p8step-v1",
                    prompt_head_sha256="a" * 64, started="2026-11-13 10:00:00")
        (d / "prov.json").write_text(json.dumps(prov))
    t = d / "texts_r0.json"
    t.write_text(json.dumps({"round": 0, "written": "2026-11-13 10:00:05", "texts": {}}))
    leg = d / "legs" / "r0_r0.jsonl"
    leg.write_text("{}\n")
    now = time.time()
    os.utime(t, (now, now))
    os.utime(leg, (now + 5, now + 5) if order_ok else (now - 5, now - 5))


def test_arm_provenance(tmp_path):
    _make_run(tmp_path / "ok_dev_s0")
    assert C.check_arm_dir(tmp_path / "ok_dev_s0") == ([], [])
    _make_run(tmp_path / "late_dev_s0", order_ok=False)
    p, _ = C.check_arm_dir(tmp_path / "late_dev_s0")
    assert len(p) == 1 and "older than texts_r0.json" in p[0]
    _make_run(tmp_path / "noprov_dev_s0", with_prov=False)
    assert C.check_arm_dir(tmp_path / "noprov_dev_s0")[0] == ["no prov.json"]
    d = tmp_path / "orphan_dev_s0"
    _make_run(d)
    (d / "legs" / "r1_r0.jsonl").write_text("{}\n")
    assert any("round 1 without texts_r1.json" in x for x in C.check_arm_dir(d)[0])
    d = tmp_path / "model_dev_s0"
    _make_run(d)
    prov = json.loads((d / "prov.json").read_text())
    prov.update(symbolic=None, model="Qwen3-4B", adapter="artifacts/none", adapter_sha256=None)
    (d / "prov.json").write_text(json.dumps(prov))
    assert C.check_arm_dir(d)[0] == ["adapter named without its sha256"]

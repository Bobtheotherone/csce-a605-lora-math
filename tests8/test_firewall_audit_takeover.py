"""firewall-audit, takeover (2026-11-16): tests of the changes to p8/check8.py.  A SYNTHETIC firewall only (the lab's
frozen list is not loaded): the same stand-in laws as tests8/test_firewall_audit.py.
  - check 4 false positives of the early run (hunt8.py's stage name "cert", presb.py's own output folder "certs",
    record-status's repository names in labels) are listed for a human look, not failed; real local accesses still fail
  - the post-pass counts distinct firewall classes by kind (open list / other) at the law and at the equation level
"""
import json

from protected.phase5.terms5 import parse_law
from p8 import check8 as C
from p8 import common as K
from p8 import tptp

FAKE = "x = ((((y*(y*z))*z)*x)*x)*z"            # stands in for a law of the frozen open list
OTHER = "x = ((((y*(z*y))*z)*x)*x)*z"           # stands in for another firewall class (e.g. a ladder unit)
FREE = "x = (y*x)*z"                            # not a firewall class


def fw2():
    a, b = K.key(parse_law(FAKE)), K.key(parse_law(OTHER))
    return C.Firewall(keys={a, b}, listed={}, ten=set(), template_numbers=set(), open_keys={a})


def test_stage_name_cert_is_not_an_answer_read():
    src = 'LABEL = "lab checker + ALPS judge accepted"\ndef go(stages):\n    if "cert" in stages:\n        return 1\n'
    r = C.scan_py(src)
    assert r["reads"] == [] and r["soft_reads"] == [(3, "cert")] and not r["external"] and r["mentions"]
    r = C.scan_py('import json\nok = "gold" in row\n')                      # other answer keys stay reads
    assert r["reads"] == [(2, "gold")]


def test_own_output_folder_named_certs_is_not_alps_certs():
    src = ('import os\nLAB = "D:/lab"\np = os.path.join(LAB, "external", "ALPS", "judge")\n'
           'def f(out_dir):\n    return os.path.join(out_dir, "certs")\n')
    r = C.scan_py(src)
    assert r["external"] and r["paths"] == [] and r["soft_paths"] == [(5, "certs")]


def test_component_joined_to_an_alps_path_fails():
    r = C.scan_py('from pathlib import Path\nLAB = Path(".")\nALPS = LAB / "external" / "ALPS"\nd = ALPS / "certs"\n')
    assert [ln for ln, _ in r["paths"]] == [4]
    r = C.scan_py('import os\nbase = "external/ALPS"\nq = base\nf = os.path.join(q, "llm_runs", "x.json")\n')
    assert {ln for ln, _ in r["paths"]} == {4}             # two assignments of data flow ('llm_runs' is also a path mark)
    r = C.scan_py('p = "external/ALPS/certs/a.json"\n')
    assert r["paths"]                                                          # a direct path


def test_repository_names_in_labels_are_web_references():
    src = 'GROUPS = [("2", "Trace-Tree (arXiv 2609.05690, github.com/YanbiaoLab/trace-tree-magmas)"),\n' \
          '          ("3", "YanbiaoLab/Order5-Austin-Law-Proofs and the other YanbiaoLab repositories")]\n'
    r = C.scan_py(src)
    assert r["paths"] == [] and len(r["web"]) == 2
    quar = "external/" + "_quarantine" + "_trace_tree"
    r = C.scan_py("rows = open(%r + '/index.json').read()\n" % quar)
    assert r["paths"] and r["web"] == []                                       # a local path still fails


def test_repository_name_labels_and_deny_lists_are_not_paths():
    r = C.scan_py("GROUPS = [('3', 'YanbiaoLab/Order5-Austin-Law-Proofs')]\n")                    # a repository name
    assert r["paths"] == [] and len(r["web"]) == 1
    src = 'def test_doc():\n    banned = ("model_witness", "_quarantine_trace_tree", "llm_runs", "ALPS/certs")\n' \
          '    assert not [b for b in banned if b in TEXT]\n'
    r = C.scan_py(src)
    assert r["paths"] == [] and len(r["web"]) == 3
    r = C.scan_py('roots = ("llm_runs", "ALPS/certs")\n')                                         # not a deny-list name
    assert len(r["paths"]) == 2


def test_check_py_files_reports(tmp_path):
    f = tmp_path / "a.py"
    f.write_text('LABEL = "lab checker + ALPS judge accepted"\nif "cert" in s:\n    pass\n', encoding="utf-8")
    g = tmp_path / "b.py"
    g.write_text('p = "external/ALPS/baseline/x.json"\n', encoding="utf-8")
    r = C.check_py_files([f, g])
    assert r["n"] == 2 and len(r["bad"]) == 1 and "b.py" in r["bad"][0] and len(r["soft"]) == 1


def test_lemmas_inside_a_laws_container_are_equations_and_rows_kind(tmp_path):
    a, b = K.key(parse_law(FAKE)), K.key(parse_law(OTHER))
    fw = C.Firewall(keys={a, b}, listed={}, ten=set(), template_numbers=set(), open_keys={a, b}, rows_keys={b})
    f = tmp_path / "retime.json"                    # the shape of lawgen's retime_unres.json
    f.write_text(json.dumps({"sets": {"pilot": {"laws": [{"id": "g1", "lemmas": [FAKE, FREE]}]}}}), encoding="utf-8")
    g = tmp_path / "xval.jsonl"
    g.write_text(json.dumps({"law": OTHER, "ok": True}) + "\n", encoding="utf-8")
    cat, tot, _ = C.categorize([f, g], fw, 1e18)
    cf, cg = cat[C.rel(f)], cat[C.rel(g)]
    assert (cf["law_open"], cf["eq_open"]) == (0, 1)                 # a lemma, not a declared law
    assert (cg["law_rows"], cg["law_open"]) == (1, 0)                # a class of the declared non-target clause rows
    assert C.scan_file(f, fw)["decl_fw"]["n"] == 1                   # the cached scanner's rule (unchanged) counts it


def test_provenance_check_of_arm8b_runs_with_an_orphaned_round(tmp_path):
    """check 5 on run directories in arm8b's layout: texts_r<k>.json with 'legs_tag', a set-aside attempt
    orphan_texts_r<k>_<n>.json whose legs are r<k>_..., the new attempt's legs r<k>v1_..."""
    import os
    import time as _t
    d = tmp_path / "x_dev_s0"
    (d / "legs").mkdir(parents=True)
    prov = {k: 0 for k in C.PROV_KEYS}
    prov.update(arm="t", model=None, adapter=None, adapter_sha256=None, symbolic="rand", prompt="p8step-v1",
                prompt_head_sha256="a" * 64, started="2026-11-16 10:00:00")
    (d / "prov.json").write_text(json.dumps(prov))
    now = _t.time()
    files = [("orphan_texts_r1_0.json", {"legs_tag": "r1"}, now), ("legs/r1_r0.jsonl", None, now + 1),
             ("texts_r1.json", {"legs_tag": "r1v1"}, now + 2), ("legs/r1v1_r0.jsonl", None, now + 3),
             ("legs/r1v1_r0.jobs.json", None, now + 3)]
    for name, extra, t in files:
        p = d / name
        if extra is None:
            p.write_text("{}\n")
        else:
            p.write_text(json.dumps(dict(round=1, written="2026-11-16 10:00:05", texts={}, **extra)))
        os.utime(p, (t, t))
    assert C.check_arm_dir(d) == ([], [])
    os.utime(d / "legs" / "r1v1_r0.jsonl", (now + 1, now + 1))                     # a leg older than its proposals
    p, _ = C.check_arm_dir(d)
    assert len(p) == 1 and "r1v1" in p[0] and "older than texts_r1.json" in p[0]
    (d / "legs" / "r2_r0.jsonl").write_text("{}\n")                                # legs without proposals
    assert any("round 2 without texts_r2.json" in x for x in C.check_arm_dir(d)[0])


def test_categorize_law_and_equation_levels(tmp_path):
    fw = fw2()
    rows = [{"law": FAKE, "prompt": "Law: " + FAKE + "\nDerived:", "target": FREE},          # law level, open list
            {"law": FREE, "prompt": "Law: " + FREE + "\nDerived: " + OTHER + "\nDerived:", "target": FREE}]   # eq level, other
    a = tmp_path / "rows.json"
    a.write_text(json.dumps(rows), encoding="utf-8")
    b = tmp_path / "prob.p"
    b.write_text(tptp.problem(parse_law(OTHER)), encoding="utf-8")                          # law axiom of a TPTP problem
    c = tmp_path / "proof.txt"
    c.write_text("lemma: " + FAKE + "\n", encoding="utf-8")                                  # an equation, not a subject
    d = tmp_path / "prompts.jsonl"
    d.write_text(json.dumps({"prompt": "A magma law that forces x = y.\nLaw: " + OTHER + "\nDerived:"}) + "\n", encoding="utf-8")
    cat, tot, left = C.categorize([a, b, c, d], fw, 1e18)
    assert left == []
    ra, rb, rc, rd = (cat[C.rel(p)] for p in (a, b, c, d))
    assert (ra["law_open"], ra["law_other"], ra["eq_open"], ra["eq_other"]) == (1, 0, 1, 1)
    assert (rb["law_open"], rb["law_other"]) == (0, 1)
    assert (rc["law_open"], rc["law_other"], rc["eq_open"]) == (0, 0, 1)
    assert (rd["law_open"], rd["law_other"]) == (0, 1)
    assert tot["law_open"] == 1 and tot["law_other"] == 1 and tot["eq_open"] == 1 and tot["eq_other"] == 1
    assert FAKE not in json.dumps(cat) and OTHER not in json.dumps(cat)                    # counts only
    assert fw.collect is None and not fw.contexts and fw._seen == {}                        # the firewall is left clean
    lines = C._cat_files(cat, ("law_open", "law_other"))
    assert len(lines) == 3 and all(FAKE not in x for x in lines)

"""Clause channel on the AMD box (2026-11-20): the 27B LoRA writes clause programs, the exact clause checker accepts.

A clause program describes an infinite magma (finite binary trees, products given by clauses, every other product the
free pair).  protected.phase6.clause6.check_law accepts a program when it defines a function in which the law holds
for all trees: a nontrivial infinite model, CHECKER-accepted (no Lean certificate is written automatically).
David's design: proposers propose (here the LoRA first, then the phase-6 symbolic arm as the fallback: masks and greedy
repairs), the exact checker accepts, training rows are certified programs of NON-target laws only (phase 6 archive).
Every accepted record says which component wrote the program.
  python -m p8.clausebox rows        -> runs8/clause/rows_clause.json  (training rows, compact prompt)
  python -m p8.clausebox targets     -> runs8/clause/targets.json      (open laws for the box, law texts and ids only)
  python -m p8.clausebox one --id ID --law TEXT --progs JSON --cap S   (one law in this process; prints REC <json>)
"""
from __future__ import annotations

import argparse
import json
import random
import sys
import time

from protected.phase5.terms5 import dual, parse_law, show_law
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D
from p8 import common as K

OUT = K.LAB / "runs8" / "clause"
DSL_CHARS = set("SC()<>,;&=> xyzwuvh0123456789")
MB = 20000


def prompt(law_text: str) -> str:
    return f"Clause program (a model of the magma law in which every other product is the free pair <a,b>).\nLaw: {law_text}\nProgram:"


def cmd_rows(a):
    """certified programs of NON-open laws (runs6/sft, phase 6 archive; firewall re-asserted as in tools.train6c);
    at most 3 programs per law"""
    from protected.phase5 import record5
    from protected.phase5.terms5 import class_key
    rows = json.loads((K.LAB / "runs6/sft/clause_rows.json").read_text()) + json.loads((K.LAB / "runs6/sft/clause_rows_patch.json").read_text())
    bad = {class_key(parse_law(s)) for k, s in record5.all_order5_listed().items() if k not in record5.KNOWN_AUSTIN_10}
    bad |= K.firewall_keys()
    by, dropped = {}, 0
    for r in rows:
        L = parse_law(r["law"])
        if class_key(L) in bad:              # known incident B2 (phase 8): some archive rows are in firewall classes
            dropped += 1
            continue
        # checked 2026-11-20 on 160 archive rows: every stored program models the law AS WRITTEN (both values of the
        # archive's "orientation" field), so the program is paired with that law's text
        by.setdefault(show_law(L), []).append(r["program"])
    rng = random.Random(0)
    ex = []
    for law, progs in sorted(by.items()):
        progs = sorted(set(progs))
        rng.shuffle(progs)
        ex += [{"prompt": prompt(law), "target": p, "law": law} for p in progs[:3]]
    rng.shuffle(ex)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "rows_clause.json").write_text(json.dumps(ex))
    print(f"clause rows: {len(ex)} from {len(by)} law orientations (certified programs of non-open laws); "
          f"archive rows dropped because their law is in a firewall class: {dropped}")
    return 0


def cmd_targets(a):
    """open laws for the box: (1) ALPS-open laws (runs8/sets/open_all.json) with no finite model in the finite sweep and
    not settled by a term model; the clause channel never ran on them; (2) hard-tier targets whose symbolic clause sweep
    ran out of time (runs8/sweep/clause.jsonl), first the 7 that a longer symbolic run accepted (a check that the box
    path works), then the rest.  Fixed random order inside each part."""
    from p8 import harvest9
    from p8 import cone9
    opens = cone9.open_sets()
    kn = {(n, str(j)) for (n, j) in harvest9.known()}
    l3 = K.LAB / "runs8/repair/l3.json"
    if l3.exists():
        kn |= {(r["set"], str(r["open_id"])) for r in json.loads(l3.read_text())["rows"]}
    fin = {json.loads(x)["id"] for x in (K.LAB / "runs8/fin/open_all.jsonl").read_text().splitlines() if json.loads(x)["found"]}
    part1 = [{"id": f"open_all:{j}", "law": show_law(L)} for j, L in sorted(opens["open_all"].items())
             if j not in fin and ("open_all", str(j)) not in kn and D.x_ok(L)]
    random.Random("clause|open").shuffle(part1)
    ol = {e["id"]: e["law"] for e in K.open_list()["entries"]}
    sw = [json.loads(x) for x in (K.LAB / "runs8/sweep/clause.jsonl").read_text().splitlines()]
    probe = {json.loads(x)["id"]: json.loads(x) for x in (K.LAB / "runs8/sweep/budget_probe.jsonl").read_text().splitlines()} \
        if (K.LAB / "runs8/sweep/budget_probe.jsonl").exists() else {}
    capped = sorted(r["id"] for r in sw if r["id"].startswith("H") and not r["accepted"] and (r.get("killed") or r.get("timeout")))
    first = [i for i in capped if probe.get(i, {}).get("accepted")]
    rest = [i for i in capped if i not in probe]
    random.Random("clause|hard").shuffle(rest)
    part2 = [{"id": f"hunt:{i}", "law": ol[i]} for i in first + rest]
    out = part2[:len(first)] + part1 + part2[len(first):]
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "targets.json").write_text(json.dumps(out))
    print(f"targets: {len(first)} check laws (hard tier, accepted by a longer symbolic run), then {len(part1)} ALPS-open laws "
          f"(no finite model, never clause-swept), then {len(part2) - len(first)} time-capped hard-tier laws; total {len(out)}")
    return 0


class _Timeout(Exception):
    pass


def solve(law_text: str, progs: list, cap: float, sym_budget: int = 400) -> dict:
    """the LoRA's programs first (law and dual orientation), then the symbolic arm until cap seconds"""
    from p8 import variants as V
    from p8.probe_depth import TimedSearch, Timeout
    t0 = time.time()
    L = parse_law(law_text)
    rec = {"law": law_text, "lora_programs": len(progs), "lora_parsed": 0, "lora_checked": 0}
    seen = set()
    for tx in progs:
        for o, LL in (("law", L), ("dual", dual(L))):
            if time.time() - t0 > cap * 0.5:
                break
            try:
                prog = D.parse_program(tx, D.nvars(LL))
            except Exception:
                continue
            rec["lora_parsed"] += o == "law"
            key = (o, D.show_program(prog, D.nvars(LL)))
            if key in seen:
                continue
            seen.add(key)
            rec["lora_checked"] += 1
            try:
                ok, _ = C.check_law(LL, prog, max_branches=MB)
            except RecursionError:
                ok = False
            if ok:
                rec.update(accepted=True, by="lora", orientation=o, program=key[1], clauses=len(prog),
                           concrete=list(C.semantic_test(LL, prog, trials=200)[:2]), secs=round(time.time() - t0, 1))
                return rec
    s = TimedSearch(L, MB, 2, t0 + cap)
    try:
        r = V.greedy(s, sym_budget)
    except Timeout:
        r = None
        rec["sym_timeout"] = True
    rec["sym_calls"] = s.calls
    if r is not None:
        o, prog, kind = r
        LL = s.orient[o]
        rec.update(accepted=True, by="symbolic:" + kind, orientation=o, program=V.text(LL, prog), clauses=len(prog),
                   concrete=list(C.semantic_test(LL, prog, trials=200)[:2]))
    else:
        rec["accepted"] = False
    rec["secs"] = round(time.time() - t0, 1)
    return rec


def cmd_one(a):
    rec = solve(a.law, json.loads(a.progs), a.cap, a.sym_budget)
    rec["id"] = a.id
    print("REC " + json.dumps(rec), flush=True)
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["rows", "targets", "one"])
    ap.add_argument("--id", default="")
    ap.add_argument("--law", default="")
    ap.add_argument("--progs", default="[]")
    ap.add_argument("--cap", type=float, default=45.0)
    ap.add_argument("--sym-budget", dest="sym_budget", type=int, default=400)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)

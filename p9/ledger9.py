"""p9.ledger9: the Level-3 ledger of phase 9 (rule A6) for wcheck acceptances on the main universe.

  python -m p9.ledger9 build  --runs runs9/wcheck/a.jsonl runs9/wcheck/b.jsonl ... [--out runs9/ledger/level3_v1.json]
  python -m p9.ledger9 table  [--ledger runs9/ledger/level3_v1.json]

An entry is a pair (program P, oriented law L) that p9.wcheck accepted, with L on an OPEN-entry class (frozen list
or open_all) that is not a home class of P.  D3's instance pairs (L a substitution instance of a home law of P: logic)
are kept apart: the serendipity quantity Q counts only classes with at least one NON-instance entry.

  Q        open classes with a wcheck-accepted model from a program made for a different law, non-instance
  Q_new    those without any program of their own in the lab (the lab had no model for the class at all)

Everything printed is computed here from the stored run files; nothing is typed.  Labels: "checker-accepted
(wcheck)"; no Lean on this machine; novelty against Trace-Tree's results and the public record is NOT part of this
file (tools.tt_check is run separately on the ids of classes already hit, rule A4).
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
D3 = LAB / "runs8" / "swarm" / "D3" / "main"
DEFAULT = "runs9/ledger/level3_v1.json"


def rj(p):
    return [json.loads(l) for l in Path(p).read_text(encoding="utf-8").splitlines() if l.strip()]


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def build(runs, out):
    from p8.serendip10 import instance_pairs
    U = json.loads((D3 / "universe.json").read_text(encoding="utf-8"))
    Pl = json.loads((D3 / "programs.json").read_text(encoding="utf-8"))["programs"]
    P = {p["pid"]: p for p in Pl}
    inst = {(pid, ol): H for pid, ol, H in instance_pairs(U, Pl)}
    bver = {(rec["pid"], r["ol"]): r for rec in rj(D3 / "stageB.jsonl") for r in rec["results"]}
    owned = {k for p in Pl for k in p["home_keys"]}
    acc = {}
    src = {}
    for run in runs:
        rows = rj(LAB / run)
        head = rows[0] if rows and rows[0].get("header") else {}
        src[run] = {"sha256": sha(LAB / run), "wcheck_sha256": head.get("sha256", {}).get("p9/wcheck.py"),
                    "settings": head.get("settings"), "started": head.get("time")}
        for r in rows:
            if r.get("accepted") is True:
                acc.setdefault((r["pid"], r["ol"]), {"run": run, "proof_depth": r.get("proof_depth"),
                                                      "branches": r.get("branches"), "kind": r["kind"]})
    entries = []
    for (pid, ol), a in sorted(acc.items()):
        o = U["olaws"][ol]
        c = U["columns"][o["col"]]
        p = P[pid]
        if not (c["hunt"] or c["open_all"]):
            continue
        if c["key"] in p["home_keys"]:
            continue
        b = bver.get((pid, ol))
        ev = "-" if b is None else ("decided" if b["unknown"] == 0 else "all-unknown" if b["unknown"] == b["tested"]
                                    else "partial")
        entries.append({
            "pid": pid, "program": p["text"], "nclauses": p["nclauses"],
            "program_homes": [x["id"] for x in p["origins"]],
            "program_home_laws": sorted({x["law"] for x in p["origins"]}),
            "program_by": sorted({x["by"] for x in p["origins"]}),
            "law": o["law"], "orientation": o["orient"], "ol": ol, "col": o["col"], "class_key": c["key"],
            "hunt_ids": [h["id"] for h in c["hunt"]], "open_all_ids": [h["id"] for h in c["open_all"]],
            "alps_status": sorted({x["status"] for x in c["alps"]}),
            "class_has_own_program": c["key"] in owned,
            "instance_of": inst.get((pid, ol)),
            "stageB_evidence": ev, "stageB_tested": None if b is None else b["tested"],
            "proof_depth": a["proof_depth"], "branches": a["branches"], "run": a["run"],
            "label": "checker-accepted (wcheck); no Lean; novelty not checked"})
    led = {"written": time.strftime("%Y-%m-%d %H:%M:%S"), "runs": src,
           "inputs": {"universe.json": sha(D3 / "universe.json"), "programs.json": sha(D3 / "programs.json")},
           "entries": entries}
    outp = LAB / out
    outp.parent.mkdir(parents=True, exist_ok=True)
    outp.write_text(json.dumps(led, indent=1), encoding="utf-8")
    print(f"wrote {out}: {len(entries)} entries, sha256 {sha(outp)[:16]}")
    table(out)


def table(ledger):
    led = json.loads((LAB / ledger).read_text(encoding="utf-8"))
    E = led["entries"]
    print(f"ledger {ledger} written {led['written']}; runs: " + ", ".join(
        f"{k} (wcheck {str(v['wcheck_sha256'])[:12]})" for k, v in led["runs"].items()))
    non = [e for e in E if e["instance_of"] is None]
    ins = [e for e in E if e["instance_of"] is not None]

    def classes(rows):
        return {e["class_key"] for e in rows}

    def kind(e):
        return "frozen list (H/E ids)" if e["hunt_ids"] else "open_all (O ids)"
    print(f"\nentries on open classes, not a home class of the program: {len(E)}")
    print(f"  instance of a home law (logic)      : {len(ins):5d} entries, {len(classes(ins)):5d} classes")
    print(f"  NOT an instance (non-instance)      : {len(non):5d} entries, {len(classes(non)):5d} classes")
    q = classes(non)
    qnew = {e["class_key"] for e in non if not e["class_has_own_program"]}
    only_non = q - classes(ins)
    print(f"\nQ     = {len(q)} open classes with a non-instance accepted model from another law's program")
    print(f"Q_new = {len(qnew)} of them without any program of their own in the lab")
    print(f"        {len(only_non)} classes of Q have no instance entry either (reached only by non-instance pairs)")
    print(f"        {len(qnew - classes(ins))} classes of Q_new have no instance entry either")
    # classes the lab already reached by D3's instance closure (stored file; every instance pair, not only the sample
    # this ledger's runs re-checked)
    d3 = json.loads((D3 / "level3.json").read_text(encoding="utf-8"))["rows"]
    d3_open = {z["class_key"] for z in d3 if z["hunt_ids"] or z["open_all_ids"]}
    beyond = {e["class_key"] for e in non if not e["class_has_own_program"]} - d3_open
    print(f"\nD3's instance closure (stored level3.json) covers {len(d3_open)} open classes.")
    print(f"Q_beyond = {len(beyond)} classes of Q had NO model in the lab before (no own program, not reached by "
          f"instance closure)")
    bl = collections.Counter(("frozen list" if e["hunt_ids"] else "open_all") + " / " + "+".join(e["alps_status"])
                             for e in {e["class_key"]: e for e in non if e["class_key"] in beyond}.values())
    print("           by list / ALPS status:", dict(bl))
    print(f"\n{'list':24} {'ALPS status':22} {'own program':>11} {'entries':>8} {'classes':>8}")
    tab = collections.defaultdict(lambda: [0, set()])
    for e in non:
        k = (kind(e), "+".join(e["alps_status"]) or "-", "yes" if e["class_has_own_program"] else "no")
        tab[k][0] += 1
        tab[k][1].add(e["class_key"])
    for k in sorted(tab):
        print(f"{k[0]:24} {k[1]:22} {k[2]:>11} {tab[k][0]:8d} {len(tab[k][1]):8d}")
    print("\nnon-instance entries by the program's origin, clause count, stage-B evidence, deepest nesting:")
    for name, f in (("origin", lambda e: "+".join(sorted({b.split(':')[0] for b in e['program_by']}))),
                    ("clauses", lambda e: e["nclauses"]),
                    ("evidence", lambda e: e["stageB_evidence"]),
                    ("nesting", lambda e: e["proof_depth"])):
        c = collections.Counter(f(e) for e in non)
        print(f"  {name:9}", dict(sorted(c.items(), key=lambda z: str(z[0]))))
    per = collections.Counter(e["pid"] for e in non)
    print(f"  programs with a non-instance entry: {len(per)}; most entries per program: {per.most_common(5)}")
    cov = collections.defaultdict(set)
    for e in non:
        cov[e["pid"]].add(e["class_key"])
    left, order = set(q), []
    while left:
        pid = max(cov, key=lambda z: len(cov[z] & left))
        g = cov[pid] & left
        if not g:
            break
        order.append((pid, len(g)))
        left -= g
    print(f"  greedy cover of Q: {len(order)} programs; first five cover {order[:5]}")


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.ledger9")
    ap.add_argument("cmd", choices=["build", "table"])
    ap.add_argument("--runs", nargs="*", default=[])
    ap.add_argument("--out", default=DEFAULT)
    ap.add_argument("--ledger", default=DEFAULT)
    a = ap.parse_args(argv)
    if a.cmd == "build":
        build(a.runs, a.out)
    else:
        table(a.ledger)


if __name__ == "__main__":
    main()

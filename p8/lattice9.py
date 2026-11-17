"""Phase 8, cone calculus: the generalisation lattice above a law, labelled with certified verdicts, with cone
inference (research/PHASE8_CONE_CALCULUS.md; directive research/LORA_PHASE_DIRECTIVE.md).

Level 1 of a law L is its stored one-step menu (p8.gen8 episodes).  Level d+1 holds the one-step generalisations
(p8.saturate8.generalisations) of the level-d nodes that did NOT collapse.  A new node that is more general than a
collapsed node of the same law collapses by the cone lemma (up) and costs no checker call ('how': 'cone'); every other
new node gets one saturation call (the judge's query (B) on E = [G]; query (A) holds because G >= L).

  explore   runs8/lattice/<set>_d<depth>.jsonl: {id, law, alone, nodes: [{G, depth, status, how, parents}]}
  stats     nodes per level, share labelled by cone inference, certified nodes per level, maximal certified nodes
  ascent    the L3 measurement: laws of the pool settled by the first-level artifacts against the maximal ones
Non-target pool by default.  No answer file is read.
  python -m p8.lattice9 explore --depth 3 --workers 10 --t 1     python -m p8.lattice9 stats     python -m p8.lattice9 ascent
"""
from __future__ import annotations

import argparse
import json
import sys

from protected.phase5.terms5 import parse_law, show_law
from p8 import common as K
from p8 import cone9
from p8 import gen8
from p8 import saturate8 as S8
from p8 import tptp as T

OUT = K.LAB / "runs8" / "lattice"


def out_file(set_name: str, depth: int):
    return OUT / f"{set_name or 'pool'}_d{depth}.jsonl"


def cmd_explore(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    OUT.mkdir(parents=True, exist_ok=True)
    recs = gen8.records(a.set)
    if a.limit:
        recs = recs[:a.limit]
    st = {}
    for r in recs:
        nodes = {}
        for c in r["cands"]:
            nodes.setdefault(c["G"], {"G": c["G"], "depth": 1, "status": c["status"], "how": "checked", "parents": ["L"]})
        st[r["id"]] = {"id": r["id"], "law": r["law"], "alone": r["alone"]["status"], "nodes": nodes}
    n_checked = n_cone = 0
    for d in range(2, a.depth + 1):
        jobs, meta = [], {}
        for i, s in st.items():
            nodes = s["nodes"]
            collapsed = [parse_law(n["G"]) for n in nodes.values() if n["status"] == "collapses"]
            frontier = [n for n in nodes.values() if n["depth"] == d - 1 and n["status"] in ("open", "saturates")]
            new = 0
            for f in frontier:
                for _, H in S8.generalisations(parse_law(f["G"]), a.cap):
                    key = show_law(H)
                    if key in nodes:
                        if f["G"] not in nodes[key]["parents"]:
                            nodes[key]["parents"].append(f["G"])
                        continue
                    if new >= a.max_new:
                        break
                    new += 1
                    node = {"G": key, "depth": d, "status": None, "how": "checked", "parents": [f["G"]]}
                    if any(cone9.more_general(H, C) for C in collapsed):
                        node.update(status="collapses", how="cone")
                        n_cone += 1
                    else:
                        jid = f"{i}|{d}|{len(jobs)}"
                        jobs.append(gen8.b_job(jid, [H], a.t))
                        meta[jid] = (i, key)
                    nodes[key] = node
        K.log(f"level {d}: {len(jobs)} saturation calls, {n_cone} nodes labelled by cone inference so far")
        res = T.run_batch(jobs, OUT / "legs" / f"{a.set or 'pool'}_d{d}.jsonl", a.workers, K.log) if jobs else {}
        for jid, (i, key) in meta.items():
            st[i]["nodes"][key]["status"] = gen8.status_of(res.get(jid, {}))
            n_checked += 1
    with out_file(a.set, a.depth).open("w") as fh:
        for s in st.values():
            fh.write(json.dumps({"id": s["id"], "law": s["law"], "alone": s["alone"], "nodes": list(s["nodes"].values())}) + "\n")
    K.log(f"lattice written: {len(st)} laws, {n_checked} checker calls above level 1, {n_cone} labels by cone inference")
    return cmd_stats(a)


def records(set_name: str, depth: int):
    f = out_file(set_name, depth)
    return [json.loads(l) for l in f.read_text().splitlines() if l.strip()] if f.exists() else []


def maximal_certified(nodes: list) -> list:
    cert = [(n, parse_law(n["G"])) for n in nodes if n["status"] == "saturates"]
    return [n for n, G in cert if not any(H != G and cone9.more_general(H, G) for _, H in cert)]


def cmd_stats(a):
    rs = records(a.set, a.depth)
    by = {}
    for r in rs:
        for n in r["nodes"]:
            b = by.setdefault(n["depth"], {"nodes": 0, "cone": 0, "collapses": 0, "saturates": 0, "open": 0})
            b["nodes"] += 1
            b["cone"] += n["how"] == "cone"
            b[n["status"]] = b.get(n["status"], 0) + 1
    print(f"lattice {a.set or 'pool'} to depth {a.depth}: {len(rs)} laws")
    for d in sorted(by):
        b = by[d]
        print(f"   level {d}: {b['nodes']} nodes; labelled by cone inference {b['cone']} "
              f"({b['cone'] / max(1, b['nodes']):.0%}); collapses {b['collapses']}, saturates {b['saturates']}, undecided {b['open']}")
    laws_cert = [r for r in rs if any(n["status"] == "saturates" for n in r["nodes"])]
    deeper = [r for r in laws_cert if not any(n["status"] == "saturates" and n["depth"] == 1 for n in r["nodes"])]
    print(f"   laws with a certified node: {len(laws_cert)}; of these with none at level 1 (reached only by depth): {len(deeper)}")
    return 0


def cmd_ascent(a):
    """L3 yield of the first-level artifacts against the maximal certified artifacts above them (same laws)."""
    rs = records(a.set, a.depth)
    pool = {r["id"]: parse_law(r["law"]) for r in gen8.records(a.set)}

    def settled(G, src):
        return {j for j, B in pool.items() if j != src and cone9.settles(G, B)}
    first_cov, max_cov, n_first, n_max, strict = [], [], 0, 0, 0
    all_first, all_max = set(), set()
    arts = []
    for r in rs:
        cert = [n for n in r["nodes"] if n["status"] == "saturates"]
        if not cert:
            continue
        lvl1 = [n for n in cert if n["depth"] == 1]
        mx = maximal_certified(r["nodes"])
        strict += any(n["depth"] > 1 for n in mx)
        for n in lvl1:
            s = settled(parse_law(n["G"]), r["id"])
            first_cov.append(len(s))
            all_first |= s
            n_first += 1
        for n in mx:
            s = settled(parse_law(n["G"]), r["id"])
            max_cov.append(len(s))
            all_max |= s
            n_max += 1
            arts.append({"artifact_from": r["id"], "G": n["G"], "depth": n["depth"], "settles": len(s)})
    print(f"laws with a certified node: {sum(1 for r in rs if any(n['status'] == 'saturates' for n in r['nodes']))}; "
          f"laws whose maximal certified artifacts include one above level 1: {strict}")
    print(f"   level-1 artifacts: {n_first}; other pool laws settled per artifact: mean {sum(first_cov) / max(1, n_first):.2f}; "
          f"distinct other laws settled: {len(all_first)}")
    print(f"   maximal artifacts: {n_max}; other pool laws settled per artifact: mean {sum(max_cov) / max(1, n_max):.2f}; "
          f"distinct other laws settled: {len(all_max)}")
    (OUT / f"{a.set or 'pool'}_d{a.depth}_maximal.json").write_text(json.dumps({"written": K.now(), "artifacts": arts}, indent=0))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["explore", "stats", "ascent"])
    ap.add_argument("--set", default="")
    ap.add_argument("--depth", type=int, default=3)
    ap.add_argument("--cap", type=int, default=40)
    ap.add_argument("--max-new", dest="max_new", type=int, default=120, help="new nodes per law and level")
    ap.add_argument("--t", type=float, default=1.0)
    ap.add_argument("--workers", type=int, default=10)
    ap.add_argument("--limit", type=int, default=0)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)

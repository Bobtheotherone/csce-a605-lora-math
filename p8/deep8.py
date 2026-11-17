"""Phase 8, obstruction channel, construction side: DEEP repair trajectories and the C14.1 arms
(research/LORA_BREAKTHROUGH_BRIEF.md; spec 4.2 hypothesis repair, 5 l_repair, 6 baseline 8 and the obstruction arms).

A clause program for a law is built by repairing failing branches one after the other:
    state   (law orientation, program P)                      P = [] at the start
    check   protected.phase6.clause6.check_law: accepted -> CERTIFIED program (a nontrivial infinite model);
            rejected -> OBSTRUCTION: the failing branch (root inputs A, B, required value x, exceptional products)
    repair  a clause C(A, B, x) whose premises are a subset of the branch's exceptional products
            (p8.variants.obstruction / repair_clause); P := P + [repair]
CEGIS without learning (baseline 8) is the breadth-first search of this tree with the fixed order "no premises, all
premises, then proper subsets".  The learned proposer q(repair | law, program, obstruction) picks the repair.

  mine    non-target laws (pool of p8.obs8): the tree to --depth with at most --calls checker calls, breadth first.
          runs8/deep/trees.jsonl: {id, law, nodes: [{o, path, program, status, obstruction, options}], accepted: [...]}.
  stats   how many laws have a certified program at each depth, and the breadth-first cost of the first one.
  build   training rows for the four arms of C14.1 from the certified trajectories of the TRAIN laws (I7: only steps
          on a path that ends in an accepted program), and the held-out task file.
            act    law, program, the actual obstruction (failing branch)
            facts  law, program, the same products as plain facts, without saying which product failed
            unrel  law, program, a valid obstruction of another law's state
            none   law, program
  eval    offline, exact: the adapter of an arm samples repairs at every state of the held-out trees; a sample that is
          one of the mined options moves to that child, whose verdict the exact checker already gave.
  python -m p8.deep8 mine --workers 12 --limit 400    |  stats  |  build  |  eval --arm act --adapter <dir>
"""
from __future__ import annotations

import argparse
import hashlib
import json
import random
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations

from protected.phase5.terms5 import parse_law, show_law
from protected.phase6 import clausedsl6 as D
from p8 import common as K
from p8 import obs8
from p8 import variants as V

OUT = K.LAB / "runs8" / "deep"
PROMPT_ID = "p8repair-v1"
HEAD = ("A magma law and a clause program for a model of it (S: a product that was computed, C: a product that the "
        "program defines). The checker found a branch on which the law fails. Write the clause that repairs it.\n")
ALPHABET = set("SC(),<>&=; xyzwuvh0123456789")
ARMS = ("act", "facts", "unrel", "none")


def options(k: int, proper: bool) -> list:
    """repair choices at an obstruction with k exceptional products, in the order of CEGIS without learning."""
    out = [()]
    if k:
        out.append(tuple(range(k)))
    if proper:
        for size in range(k - 1, 0, -1):
            out += list(combinations(range(k), size))
    return out


def mine_tree(law_text: str, depth: int, calls: int, mb: int, proper: bool, emit=None) -> dict:
    law = parse_law(law_text)
    s = V.Search(law, mb=mb, depth=2)
    nodes, accepted = [], []
    frontier = [(o, (), []) for o, L in s.orient.items() if D.x_ok(L)]
    for d in range(depth + 1):
        nxt = []
        for o, path, prog in frontier:
            if s.calls >= calls:
                break
            L = s.orient[o]
            ok, ob = s.check(o, prog)
            node = {"o": o, "path": list(path), "program": V.text(L, prog) if prog else "", "call": s.calls,
                    "status": "accepted" if ok else "dead" if ob is None else "fail"}
            if ok:
                accepted.append({"o": o, "path": list(path), "program": node["program"], "call": s.calls, "clauses": len(prog)})
            elif ob is not None:
                k = len(ob[3])
                opts = options(k, proper)
                node["obstruction"] = obs8.trace(L, ob)
                node["k"] = k
                node["options"] = [{"keep": list(kp), "clause": V.text(L, [V.repair_clause(ob, set(kp))])} for kp in opts]
                node["facts"] = [V.text(L, [V.repair_clause((f[0], f[1], f[2], []), set())]) for f in ob[3]]
                if d < depth:
                    for j, kp in enumerate(opts):
                        nxt.append((o, path + (j,), prog + [V.repair_clause(ob, set(kp))]))
            nodes.append(node)
            if emit:
                emit(node)
        frontier = nxt
    return {"nodes": nodes, "accepted": accepted, "calls": s.calls}


def laws_of(set_name: str) -> dict:
    """the non-target mining pool (default), or a law set of runs8/sets/ in the training notation."""
    if set_name in ("", "pool"):
        return json.loads((obs8.OUT / "pool.json").read_text())
    raw = json.loads((K.LAB / "runs8" / "sets" / f"{set_name}.json").read_text())["laws"]
    return {i: show_law(parse_law(t)) for i, t in raw.items()}


def trees_file(set_name: str):
    return OUT / ("trees.jsonl" if set_name in ("", "pool") else f"trees_{set_name}.jsonl")


def cmd_one(a):
    laws = laws_of(a.set)
    t0 = time.time()
    r = mine_tree(laws[a.id], a.depth, a.calls, a.mb, a.proper, emit=lambda n: print("ND " + json.dumps(n), flush=True))
    print("REC " + json.dumps({"id": a.id, "law": laws[a.id], "secs": round(time.time() - t0, 1), **r}), flush=True)
    return 0


def cmd_mine(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    OUT.mkdir(parents=True, exist_ok=True)
    laws = laws_of(a.set)
    of = trees_file(a.set)
    done = {json.loads(l)["id"] for l in of.read_text().splitlines()} if of.exists() else set()
    todo = [i for i in laws if i not in done]
    random.Random(2).shuffle(todo)
    if a.limit:
        todo = todo[:a.limit]
    K.log(f"deep repair trees ({a.set or 'pool'}): {len(todo)} laws ({len(done)} done), depth {a.depth}, {a.calls} calls")

    def one(i):
        t0 = time.time()
        cmd = [sys.executable, "-m", "p8.deep8", "one", "--id", i, "--set", a.set, "--depth", str(a.depth), "--calls", str(a.calls),
               "--mb", str(a.mb)] + (["--proper"] if a.proper else [])
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=a.wall, cwd=K.LAB)
            line = next((l for l in r.stdout.splitlines() if l.startswith("REC ")), None)
            if line:
                return json.loads(line[4:])
            return {"id": i, "law": laws[i], "secs": round(time.time() - t0, 1), "nodes": [], "accepted": [], "calls": 0,
                    "error": (r.stderr or "")[-200:]}
        except subprocess.TimeoutExpired as e:
            so = e.stdout or ""
            so = so.decode("utf-8", "replace") if isinstance(so, bytes) else so
            nodes = []
            for l in so.splitlines():
                if l.startswith("ND "):
                    try:
                        nodes.append(json.loads(l[3:]))
                    except ValueError:
                        pass
            acc = [{"o": n["o"], "path": n["path"], "program": n["program"], "call": n["call"],
                    "clauses": len(n["path"])} for n in nodes if n["status"] == "accepted"]
            return {"id": i, "law": laws[i], "secs": round(time.time() - t0, 1), "nodes": nodes, "accepted": acc,
                    "calls": max((n["call"] for n in nodes), default=0), "killed": True}

    with ThreadPoolExecutor(a.workers) as ex, of.open("a") as fh:
        for n, r in enumerate(ex.map(one, todo)):
            fh.write(json.dumps(r) + "\n")
            fh.flush()
            if (n + 1) % 100 == 0:
                K.log(f"  {n + 1}/{len(todo)} laws")
    K.log("deep mining finished")
    return 0


def trees(set_name: str = ""):
    of = trees_file(set_name)
    return [json.loads(l) for l in of.read_text().splitlines() if l.strip()] if of.exists() else []


def cmd_stats(a):
    ts = trees(a.set)
    by_depth, first_calls = {}, []
    n_acc = 0
    for t in ts:
        if not t["accepted"]:
            continue
        n_acc += 1
        dmin = min(x["clauses"] for x in t["accepted"])
        by_depth[dmin] = by_depth.get(dmin, 0) + 1
        first_calls.append(min(x["call"] for x in t["accepted"]))
    first_calls.sort()
    print(f"laws {len(ts)} (killed at the wall limit {sum(1 for t in ts if t.get('killed'))}); with a certified program {n_acc}")
    print(f"  smallest certified program, by number of repair clauses: {dict(sorted(by_depth.items()))}")
    if first_calls:
        print(f"  checker calls of breadth-first CEGIS to the first certified program: median {first_calls[len(first_calls) // 2]}, "
              f"mean {sum(first_calls) / len(first_calls):.1f}, max {first_calls[-1]}")
    states = sum(1 for t in ts for n in t["nodes"] if n["status"] == "fail")
    print(f"  failing states (obstructions) {states}")
    return 0


# ------------------------------------------------------------------ rows and tasks
def is_test(i: str) -> bool:
    return int(hashlib.sha256(("p8deep|" + i).encode()).hexdigest(), 16) % 5 == 0


def law_of(t, o) -> str:
    from protected.phase5.terms5 import dual
    law = parse_law(t["law"])
    return show_law(law if o == "law" else dual(law))


def prompt(arm: str, law_text: str, program: str, node: dict, other: dict | None, rng) -> str:
    s = HEAD + f"Law: {law_text}\nProgram: {program or '(empty)'}\n"
    if arm == "act":
        s += f"Failing branch: {node['obstruction']}\n"
    elif arm == "facts":
        head = node["options"][0]["clause"].replace("=> ", "").replace("C(", "S(", 1)
        facts = list(node.get("facts", [])) + [head]
        facts = [f.replace("=> ", "").replace("C(", "S(", 1) for f in facts]
        rng.shuffle(facts)
        s += "Products: " + " ; ".join(facts) + "\n"
    elif arm == "unrel":
        s += f"Failing branch: {other['obstruction']}\n"
    return s + "Repair:"


def certified_steps(t) -> list:
    """[(node, option index)] for every step on a path that ends in an accepted program."""
    by_path = {(n["o"], tuple(n["path"])): n for n in t["nodes"]}
    out, seen = [], set()
    for acc in t["accepted"]:
        p = tuple(acc["path"])
        for j in range(len(p)):
            key = (acc["o"], p[:j])
            if key in by_path and by_path[key]["status"] == "fail" and (key, p[j]) not in seen:
                seen.add((key, p[j]))
                out.append((by_path[key], p[j]))
    return out


def cmd_build(a):
    ts = [t for t in trees() if t["accepted"] and any(x["clauses"] > 0 for x in t["accepted"])]
    train = [t for t in ts if not is_test(t["id"])]
    test = [t for t in ts if is_test(t["id"])]
    pool_nodes = [n for t in train for n in t["nodes"] if n["status"] == "fail"]
    info = {"prompt": PROMPT_ID, "written": K.now(), "train_laws": len(train), "test_laws": len(test), "rows": {}}
    for arm in ARMS:
        rng = random.Random("rows|" + arm)
        rows = []
        for t in train:
            for node, j in certified_steps(t):
                other = rng.choice(pool_nodes)
                while other is node and len(pool_nodes) > 1:
                    other = rng.choice(pool_nodes)
                rows.append({"prompt": prompt(arm, law_of(t, node["o"]), node["program"], node, other, rng),
                             "target": node["options"][j]["clause"], "law": t["law"]})
        rows = [e for e in rows if len(e["prompt"]) + len(e["target"]) <= a.max_chars]      # long rows cost GPU memory
        (OUT / f"rows_{arm}.json").write_text(json.dumps(rows))
        held = []                      # the same rows for the held-out laws: their cross-entropy is the T12.3 quantity
        for t in test:
            for node, j in certified_steps(t):
                other = rng.choice(pool_nodes)
                held.append({"prompt": prompt(arm, law_of(t, node["o"]), node["program"], node, other, rng),
                             "target": node["options"][j]["clause"], "law": t["law"]})
        held = [e for e in held if len(e["prompt"]) + len(e["target"]) <= a.max_chars]
        (OUT / f"rows_{arm}_test.json").write_text(json.dumps(held))
        info["rows"][arm] = {"n": len(rows), "sha256": K.sha_file(OUT / f"rows_{arm}.json"), "held_out": len(held)}
    (OUT / "test_ids.json").write_text(json.dumps([t["id"] for t in test]))
    (OUT / "build_info.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info))
    return 0


# ------------------------------------------------------------------ offline exact evaluation on the held-out trees
def cmd_eval(a):
    from src import qwen5
    test_ids = set(json.loads((OUT / "test_ids.json").read_text()))
    ts = [t for t in trees() if t["id"] in test_ids]
    train_nodes = [n for t in trees() if t["accepted"] and not is_test(t["id"]) for n in t["nodes"] if n["status"] == "fail"]
    K.high_priority()
    m = qwen5.load(a.model, str(K.LAB / a.adapter) if a.adapter not in (None, "none") else None)
    res = {"arm": a.arm, "adapter": a.adapter, "model": a.model, "k": a.k, "tasks": len(ts), "written": K.now()}
    solved, calls_used, cert_mass, valid, n_s = 0, [], 0, 0, 0
    per = {}
    for t in ts:
        by_path = {(n["o"], tuple(n["path"])): n for n in t["nodes"]}
        best = None
        for o in sorted({n["o"] for n in t["nodes"]}):
            path, calls = (), 1                                   # the check of the empty program
            while True:
                node = by_path.get((o, path))
                if node is None:
                    break                                         # outside the mined tree: unknown, counted as a miss
                if node["status"] == "accepted":
                    best = calls if best is None else min(best, calls)
                    break
                if node["status"] != "fail":
                    break
                rng = random.Random(f"eval|{a.arm}|{t['id']}|{o}|{path}")
                other = rng.choice(train_nodes)
                p = prompt(a.arm, law_of(t, o), node["program"], node, other, rng)
                outs = qwen5.generate(m, [p], a.k, T=a.T, top_p=0.95, max_new=120, seed=a.seed + len(path),
                                      alphabet=ALPHABET, budget=30000)[0]
                texts = [x.strip().split("\n")[0].strip() for x in outs]
                opt = {x["clause"]: j for j, x in enumerate(node["options"])}
                good = {j for j in range(len(node["options"])) if (o, path + (j,)) in by_path
                        and _leads(by_path, o, path + (j,))}
                votes = {}
                for x in texts:
                    n_s += 1
                    if x in opt:
                        valid += 1
                        votes[opt[x]] = votes.get(opt[x], 0) + 1
                        cert_mass += opt[x] in good
                if not votes:
                    break
                j = max(votes, key=lambda q: (votes[q], -q))
                path += (j,)
                calls += 1
        per[t["id"]] = best
        if best is not None:
            solved += 1
            calls_used.append(best)
    bfs = [min(x["call"] for x in t["accepted"]) for t in ts]
    res.update(solved=solved, mean_calls=round(sum(calls_used) / max(1, len(calls_used)), 2),
               option_rate=round(valid / max(1, n_s), 4), certified_mass=round(cert_mass / max(1, n_s), 4),
               bfs_mean_calls=round(sum(bfs) / max(1, len(bfs)), 2), per_task=per)
    (OUT / f"eval_{a.name or a.arm}.json").write_text(json.dumps(res))
    print(json.dumps({k: v for k, v in res.items() if k != "per_task"}))
    return 0


def _leads(by_path, o, path) -> bool:
    """True if the mined tree has an accepted program at or below this node."""
    n = by_path.get((o, path))
    if n is None:
        return False
    if n["status"] == "accepted":
        return True
    if n["status"] != "fail":
        return False
    return any(_leads(by_path, o, path + (j,)) for j in range(len(n.get("options", []))))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["mine", "one", "stats", "build", "eval"])
    ap.add_argument("--id", default=None)
    ap.add_argument("--set", default="", help="mine/stats: a law set of runs8/sets (default: the non-target pool)")
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--depth", type=int, default=4)
    ap.add_argument("--calls", type=int, default=120)
    ap.add_argument("--mb", type=int, default=3000)
    ap.add_argument("--proper", action="store_true")
    ap.add_argument("--wall", type=float, default=40)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--max-chars", dest="max_chars", type=int, default=1000, help="build: longest row kept (prompt + target)")
    ap.add_argument("--arm", default="act", choices=list(ARMS))
    ap.add_argument("--name", default="")
    ap.add_argument("--model", default="Qwen3-1.7B")
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--k", type=int, default=8)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)

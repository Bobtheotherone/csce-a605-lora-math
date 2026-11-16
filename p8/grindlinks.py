"""Phase 8: lemma chains checked by the Lean kernel directly, one core-automation call per link.

Question: can a chain  law, W1, ..., Wk, x = y  be accepted by the Lean kernel WITHOUT translating a prover's proof?
Each link  law, W1..W(i-1) |- Wi  becomes one Lean theorem proved by core automation only:
  config "grind"  : `grind` (it uses the universally quantified local hypotheses for E-matching by itself);
  config "big"    : `grind` with larger generation / E-matching / instance limits;
  config "step"   : a one-inference script searched for in Python from the STATEMENTS alone (is Wi an instance of an
                    earlier statement, or one rewriting / superposition step between two earlier statements?  the
                    search reuses p8.lean_cert.explain), written as explicit instances and closed with `grind`;
                    when no such step exists the link falls back to plain `grind`;
  config "stepbig": the same with the "big" fallback;
  config "step2"  : (reviewer, 2026-11-16) "step", and if no single inference exists, a two-inference script: an
                    intermediate equation W one step from the statements, then the link one step from the statements
                    and W (consequences / find_step2: rewrites of one statement by another, newest first, budgeted).
The file proves ALPS's Problem.TrivialGoal (header and footer of p8.lean_cert).  No prover output is read anywhere in
this module: the chain is a list of equations.  The Lean kernel is the acceptor; this generator is untrusted.

Measured on 60 non-target training laws (6 proof-length bins x 10; runs8/agents/grind-links/summary.json and
review_fail_modes.json, 2026-11-13 builder and 2026-11-16 reviewer):
  dense (every lemma of the clean proof), config step : 60 / 60 files compile; 666 links, all one-inference scripts,
                                                        Lean refused none; median 1.29 s per file
  dense, config grind (no instances)                  : 0 / 12 files; 43 of 76 links closed (in files without a
                                                        timeout), 4 files hit the 15-20 s limit
  half (every second lemma), config step              : 0 / 60 files
  half, config step2                                  : 23 / 60 files (1-3 lemmas 7/10, 4-5 7/10, 6-7 5/10, 8-10 2/10,
                                                        11-20 1/10, 21+ 1/10; 7 files hit the 30 s limit); 349 links:
                                                        66 one-step and 137 two-step scripts, Lean refused none of
                                                        them; all 46 refusals are plain-grind fallback links
  third, config step                                  : 0 / 46;  only x = y: 0 / 60
So the kernel can check a chain directly when every link is one inference (or two, with the two-step search) from
the statements before it; plain grind cannot instantiate the quantified statements reliably by itself.

  python -m p8.grindlinks sample                       fixed stratified sample of non-target laws
  python -m p8.grindlinks run --config step [--launch-secs 50]      resumable; one command stays under 120 s
  python -m p8.grindlinks report
Outputs: runs8/agents/grind-links/ (sample.json, results.jsonl, lean/*.lean, summary.json).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import random
import re
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from protected.phase5.terms5 import canon, parse_law, show_law, variables
from p8.lean_cert import Clause, explain, lean_term, _fix_free, problem_header, FOOTER, rewrites, shift

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "agents" / "grind-links"
# the toolchain's own binary (not the elan shim), so that a timeout kills the compiler itself
LEAN = "C:/Users/dimen/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean.exe"
XY = (0, 1)

BIG = "grind (gen := 16) (ematch := 12) (instances := 4000)"
CONFIGS = {
    "grind": {"search": False, "tac": "grind"},
    "big": {"search": False, "tac": BIG},
    "step": {"search": True, "tac": "grind"},
    "stepbig": {"search": True, "tac": BIG},
    # reviewer 2026-11-16: a two-inference script (one intermediate equation W, itself one step from the statements,
    # then the link one step from the statements and W), searched from the statements alone
    "step2": {"search": 2, "tac": "grind"},
}
BINS = [(1, 3), (4, 5), (6, 7), (8, 10), (11, 20), (21, 10 ** 6)]
DENSITIES = ("dense", "half", "third", "only")


# ------------------------------------------------------------------ chains
def chain_of(lemmas: list, density: str) -> list:
    """lemmas: equations in proof order.  Returns the chain (always ending with x = y)."""
    ws = [w for w in lemmas if w != XY]
    if density == "dense":
        out = ws
    elif density == "half":
        out = ws[1::2]
    elif density == "third":
        out = ws[2::3]
    elif density == "only":
        out = []
    else:
        raise ValueError(density)
    return list(out) + [XY]


# ------------------------------------------------------------------ the one-step search (statements only)
def find_step(known: list, goal, budget: float = 3.0):
    """known: [Clause] (the law first, then the earlier lemmas); goal: (lhs, rhs).
    Returns [(Clause, substitution)]: instances from which the goal follows by ground congruence closure, or None.
    Tried: an instance of one statement; one rewriting step with an instance of one statement inside another
    (superposition / demodulation, both orientations, the newest statements first)."""
    t0 = time.time()
    concl = (goal[0], goal[1], True)
    ks = list(reversed(known))
    for c in ks:
        ex = explain([c], concl)
        if ex:
            return ex
    n = len(ks)
    for s in range(2 * n - 1):
        for i in range(max(0, s - n + 1), min(s, n - 1) + 1):
            j = s - i
            if j < i:
                continue
            ex = explain([ks[i], ks[j]], concl)
            if ex:
                return ex
            if time.time() - t0 > budget:
                return None
    return None


def consequences(known: list, limit: int = 4000, budget: float = 3.0) -> list:
    """one-inference consequences of the statements (reviewer 2026-11-16): every rewrite of a side of one statement
    with an instance of a side of another (or the same) statement at a non-variable position, the one-position and
    the all-occurrences readings (p8.lean_cert.rewrites), canonical, without trivial equations; at most `limit`,
    newest statements first.  Returns [(canonical equation, (rewriting clause, rewritten clause))]."""
    t0, seen, out = time.time(), set(), []
    ks = list(reversed(known))
    for cf in ks:
        lf, rf = shift(cf.lhs, 100000), shift(cf.rhs, 100000)
        for ci in ks:
            li, ri = shift(ci.lhs, 200000), shift(ci.rhs, 200000)
            for a, b in ((lf, rf), (rf, lf)):
                if isinstance(a, int):
                    continue                                       # a variable side rewrites everything: skip
                for side, other in ((li, ri), (ri, li)):
                    for _, (ns, no) in rewrites(side, other, a, b):
                        if ns == no:
                            continue
                        eq = canon(ns, no)
                        k = show_law(eq)
                        if k in seen:
                            continue
                        seen.add(k)
                        out.append((eq, (cf, ci)))
                        if len(out) >= limit or time.time() - t0 > budget:
                            return out
    return out


def find_step2(known: list, goal, budget: float = 6.0):
    """a two-inference derivation from the statements alone: W one step from `known`, the goal one step from
    `known` and W.  Returns (W, [(Clause, substitution)] for W, [(Clause, substitution)] for the goal) or None.
    Only proposals: the Lean kernel checks both steps (each closed by grind on explicit instances)."""
    t0 = time.time()
    concl = (goal[0], goal[1], True)
    for eq, _ in consequences(known, budget=budget / 2):
        if time.time() - t0 > budget:
            return None
        w = Clause("w1", eq[0], eq[1], True)
        ex = explain([w], concl)
        if not ex:
            for k in known:
                ex = explain([w, k], concl) or explain([k, w], concl)
                if ex:
                    break
        if not ex:
            continue
        exw = find_step(known, eq, budget=1.0)
        if exw is not None:
            return w, exw, ex
    return None


def _haves(ex, c, prefix="h"):
    d, allowed = c.vars[0] if c.vars else 0, set(c.vars)
    return "; ".join(f"have {prefix}{i} := {pc.inst(_fix_free(s, allowed, d), d)}" for i, (pc, s) in enumerate(ex))


def link_tactic(known: list, goal, cfg: dict, budget: float = 3.0):
    """(tactic text for the link, 'step', 'step2' or 'auto')."""
    c = Clause("goal", goal[0], goal[1], True)
    intro = ("intro " + " ".join(f"X{v}" for v in c.vars) + "; ") if c.vars else ""
    if cfg["search"]:
        ex = find_step(known, goal, budget)
        if ex is not None:
            return f"{intro}{_haves(ex, c)}; grind", "step"
    if cfg["search"] == 2:
        r = find_step2(known, goal, 2 * budget)
        if r is not None:
            w, exw, ex = r
            wintro = ("intro " + " ".join(f"X{v}" for v in w.vars) + "; ") if w.vars else ""
            inner = f"have w1 : {w.stmt()} := by {wintro}{_haves(exw, w, 'g')}; grind"
            return f"{inner}\n  {intro}{_haves(ex, c)}; grind", "step2"
    return intro + cfg["tac"], "auto"


# ------------------------------------------------------------------ the Lean file
def emit(law, chain: list, config: str = "step", budget: float = 3.0, style: str = "split"):
    """law: canonical (lhs, rhs), variables 0..n-1 in first-seen order.  chain: equations, the last one x = y.
    Returns (file text, [{"name", "line", "how"}]): one automation call per link.
    style "split": every link is its own top-level theorem (errors and heartbeats are per link);
    style "single": one `theorem solution` with a `have` per link (the shape of p8.lean_cert's certificates)."""
    if chain[-1] != XY:
        raise ValueError("the last link must be x = y")
    cfg = CONFIGS[config]
    nv = len(variables(law[0]) | variables(law[1]))
    vs = " ".join(f"X{i}" for i in range(nv))
    known = [Clause("ax0", law[0], law[1], True)]
    head = problem_header(law)
    lines = head.rstrip("\n").split("\n") + [""]
    links = []
    main = ["theorem solution : Problem.TrivialGoal := by", "  intro M op h",
            f"  have ax0 : ∀ {vs} : M, {lean_term(law[0])} = {lean_term(law[1])} := fun {vs} => h {vs}"]
    for i, goal in enumerate(chain):
        name = "fin" if i == len(chain) - 1 else f"lem{i + 1}"
        c = Clause(name, goal[0], goal[1], True)
        tac, how = link_tactic(known, goal, cfg, budget)
        tl = [t.strip() for t in tac.split("\n")]                  # a step2 script has two tactic lines
        if style == "split":
            hyps = " ".join(f"({k.name} : {k.stmt()})" for k in known)
            links.append({"name": name, "line": len(lines) + 1, "how": how})
            lines.append(f"theorem gl_{name} (M : Type) (op : M → M → M) {hyps} :")
            lines.append(f"    {c.stmt()} := by")
            lines += [f"  {t}" for t in tl]
            lines.append("")
            main.append(f"  have {name} := gl_{name} M op {' '.join(k.name for k in known)}")
        else:
            links.append({"name": name, "line": len(lines) + len(main) + 1, "how": how})
            main.append(f"  have {name} : {c.stmt()} := by")
            main += [f"    {t}" for t in tl]
        known.append(c)
    main.append("  exact fun a b => fin a b")
    text = "\n".join(lines + main) + "\n" + FOOTER
    return text, links


# ------------------------------------------------------------------ compiling
_ERR = re.compile(r":(\d+):(\d+): error")


def compile_file(path: Path, limit: float = 60.0) -> dict:
    t0 = time.time()
    try:
        r = subprocess.run([LEAN, str(path)], capture_output=True, timeout=limit)
        out = (r.stdout + r.stderr).decode("utf-8", "replace")
        rc, timed_out = r.returncode, False
    except subprocess.TimeoutExpired as e:
        out = ((e.stdout or b"") + (e.stderr or b"")).decode("utf-8", "replace")
        rc, timed_out = -1, True
    secs = round(time.time() - t0, 2)
    err_lines = sorted({int(m.group(1)) for m in _ERR.finditer(out)})
    ax = re.search(r"'solution' depends on axioms: \[([^\]]*)\]", out)
    no_ax = "'solution' does not depend on any axioms" in out
    axioms = [a.strip() for a in ax.group(1).split(",")] if ax else ([] if no_ax else None)
    ok = (rc == 0 and not err_lines and axioms is not None and "sorryAx" not in axioms
          and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"})
    return {"ok": ok, "rc": rc, "timeout": timed_out, "secs": secs, "err_lines": err_lines, "axioms": axioms,
            "out_head": out[:300] if not ok else ""}


def failed_links(links: list, err_lines: list, n_lines: int) -> list:
    """names of the links whose lines carry an error (split style: 4 lines per link)."""
    bad = []
    for k, ln in enumerate(links):
        end = links[k + 1]["line"] if k + 1 < len(links) else n_lines + 1
        if any(ln["line"] <= e < end for e in err_lines):
            bad.append(ln["name"])
    return bad


# ------------------------------------------------------------------ the experiment
def cmd_sample(a):
    rows = json.loads((LAB / "runs8" / "data" / "proof_rows.json").read_text(encoding="utf-8"))
    rng = random.Random(a.seed)
    out = []
    for b, (lo, hi) in enumerate(BINS):
        pool = [r for r in rows if lo <= len([w for w in r["lemmas"] if w != "x = y"]) + 1 <= hi]
        pool.sort(key=lambda r: r["law"])
        for r in rng.sample(pool, min(a.per_bin, len(pool))):
            out.append({"id": "P" + hashlib.sha1(r["law"].encode()).hexdigest()[:12], "law": r["law"],
                        "lemmas": r["lemmas"], "bin": b, "bin_range": [lo, hi], "strategy": r.get("strategy")})
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "sample.json").write_text(json.dumps(out, indent=0), encoding="utf-8")
    print(f"sample: {len(out)} laws in {len(BINS)} proof-length bins (seed {a.seed}) -> {OUT / 'sample.json'}")


def _load_results() -> dict:
    p = OUT / "results.jsonl"
    res = {}
    if p.exists():
        for line in p.read_text(encoding="utf-8").splitlines():
            if line.strip():
                r = json.loads(line)
                res[(r["id"], r["density"], r["config"])] = r
    return res


def cmd_run(a):
    sample = json.loads((OUT / "sample.json").read_text(encoding="utf-8"))
    done = _load_results()
    label = a.config + ("" if a.style == "split" else "+" + a.style)
    sample = sample[::a.stride]                            # the sample is ordered by bin: a stride keeps the strata
    todo = [(s, d) for d in a.densities.split(",") for s in sample if (s["id"], d, label) not in done]
    if a.limit:
        todo = todo[:a.limit]
    (OUT / "lean").mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    print(f"run: config {a.config}, {len(todo)} files to do, launch window {a.launch_secs}s, limit {a.limit_secs}s per file")

    def one(job):
        s, d = job
        if time.time() - t0 > a.launch_secs:
            return None
        law = parse_law(s["law"])
        chain = chain_of([parse_law(w) for w in s["lemmas"]], d)
        tg = time.time()
        text, links = emit(law, chain, a.config, a.budget, a.style)
        gen = round(time.time() - tg, 2)
        path = OUT / "lean" / f"{s['id']}_{d}_{label.replace('+', '-')}.lean"
        path.write_text(text, encoding="utf-8")
        r = compile_file(path, a.limit_secs)
        bad = failed_links(links, r["err_lines"], text.count("\n") + 1)
        rec = {"id": s["id"], "law": s["law"], "density": d, "config": label, "bin": s["bin"],
               "n_lemmas": len(s["lemmas"]), "n_links": len(chain), "gen_secs": gen,
               "how": [ln["how"] for ln in links], "failed": bad, "file": path.name,
               "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest()}
        rec.update(r)
        return rec

    n = 0
    with ThreadPoolExecutor(max_workers=2) as ex, open(OUT / "results.jsonl", "a", encoding="utf-8") as f:
        for rec in ex.map(one, todo):
            if rec is None:
                continue
            f.write(json.dumps(rec) + "\n")
            f.flush()
            n += 1
    print(f"run: {n} files compiled in {time.time() - t0:.0f}s; {len(todo) - n} left for the next command")


def cmd_report(a):
    sample = json.loads((OUT / "sample.json").read_text(encoding="utf-8"))
    res = _load_results()
    summ = {"n_sample": len(sample), "bins": BINS, "tables": {}}
    configs = sorted({k[2] for k in res})
    for cfg in configs:
        rs = [r for r in res.values() if r["config"] == cfg]
        tab = {}
        for d in DENSITIES:
            rd = [r for r in rs if r["density"] == d]
            if not rd:
                continue
            row = {"files": len(rd), "ok": sum(r["ok"] for r in rd), "timeouts": sum(r["timeout"] for r in rd),
                   "links": sum(r["n_links"] for r in rd),
                   "links_failed": sum(len(r["failed"]) for r in rd if not r["timeout"]),
                   "links_step": sum(h == "step" for r in rd for h in r["how"]),
                   "links_step2": sum(h == "step2" for r in rd for h in r["how"]),
                   "secs_median": sorted(r["secs"] for r in rd)[len(rd) // 2], "secs_max": max(r["secs"] for r in rd),
                   "by_bin": {}}
            for b in range(len(BINS)):
                rb = [r for r in rd if r["bin"] == b]
                if rb:
                    row["by_bin"][f"{BINS[b][0]}-{BINS[b][1] if BINS[b][1] < 10 ** 6 else 'max'}"] = [sum(r["ok"] for r in rb), len(rb)]
            tab[d] = row
        summ["tables"][cfg] = tab
    (OUT / "summary.json").write_text(json.dumps(summ, indent=1), encoding="utf-8")
    for cfg, tab in summ["tables"].items():
        print(f"== config {cfg}")
        for d, row in tab.items():
            print(f"  {d:6s} files ok {row['ok']}/{row['files']}  timeouts {row['timeouts']}  links {row['links']} "
                  f"(step-scripted {row['links_step']}, two-step {row['links_step2']}, failed {row['links_failed']})"
                  f"  secs median {row['secs_median']} max {row['secs_max']}")
            print("         by proof length:", "  ".join(f"{k}: {v[0]}/{v[1]}" for k, v in row["by_bin"].items()))
    print(f"-> {OUT / 'summary.json'}")


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["sample", "run", "report"])
    ap.add_argument("--config", default="step", choices=sorted(CONFIGS))
    ap.add_argument("--densities", default="dense,third,only,half")
    ap.add_argument("--style", default="split", choices=["split", "single"])
    ap.add_argument("--seed", type=int, default=8)
    ap.add_argument("--per-bin", type=int, default=10)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--stride", type=int, default=1)
    ap.add_argument("--limit-secs", type=float, default=60.0)
    ap.add_argument("--launch-secs", type=float, default=50.0)
    ap.add_argument("--budget", type=float, default=3.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()

"""Phase 8: proposer arms for the collapse channel.  Proposers only propose; Vampire decides each leg and the Lean
kernel accepts the final chain (p8.lean_cert).  Provenance is on disk before any prover call.

  python -m p8.arm8 run --set dev --name L1 --model Qwen3-4B --adapter artifacts/phase8/step-4B-r0 --k 32 --rounds 6
  python -m p8.arm8 run --set dev --name L0 --model Qwen3-4B                       (untrained base model, same prompt)
  python -m p8.arm8 run --set dev --name Srand --symbolic rand                     (no model: random small equations)
  python -m p8.arm8 cert --run <run name>                                          (Lean certificates for solved laws)
  python -m p8.arm8 table
Sets: dev = held-out non-target laws (runs8/sets/dev.json); targets are run only through p8.hunt8.
A run directory runs8/arms/<name>_<set>_s<seed>/ holds prov.json (settings, hashes), texts_r<k>.json (raw proposals
of round k, written before the prover sees them), legs/ (prover outputs) and states.json.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import random
import subprocess
import time
from pathlib import Path

from protected.phase5.terms5 import parse_law, show_law, size
from p8 import chain as CH
from p8 import common as K
from p8 import lean_cert as LC
from p8 import steps8 as S

ARMS = K.LAB / "runs8" / "arms"
SETS = K.LAB / "runs8" / "sets"
LEAN = [r"C:\Users\dimen\.elan\bin\lean.exe", "+leanprover/lean4:v4.35.0"]


def load_set(name) -> dict:
    return json.loads((SETS / f"{name}.json").read_text())["laws"]          # {id: law text}


def rand_equations(rng, n, max_ops=3, nvars=3):
    """symbolic control: uniformly random small equations (at most max_ops operations per side)."""
    def term(ops):
        if ops == 0:
            return rng.randrange(nvars)
        k = rng.randrange(ops)
        return (term(k), term(ops - 1 - k))
    out = []
    while len(out) < n:
        a, b = term(rng.randint(0, max_ops)), term(rng.randint(0, max_ops))
        if a != b:
            out.append(show_law(parse_law(show_law((a, b)))))
    return out


def run(a, laws: dict, run_dir: Path):
    run_dir.mkdir(parents=True, exist_ok=True)
    pf = run_dir / "prov.json"
    prov = {"arm": a.name, "model": a.model if not a.symbolic else None, "adapter": a.adapter, "symbolic": a.symbolic,
            "adapter_sha256": K.sha_file(K.LAB / a.adapter / "lora.pt") if a.adapter else None, "seed": a.seed, "k": a.k,
            "T": a.T, "top_p": 0.95, "max_new": a.max_new, "prompt": S.PROMPT_ID, "prompt_head_sha256": hashlib.sha256(S.HEAD.encode()).hexdigest(),
            "rounds": a.rounds, "leg_seconds": a.b, "budget_seconds": a.budget, "started": K.now(), "n_laws": len(laws)}
    if not pf.exists():
        pf.write_text(json.dumps(prov, indent=1))
    sf = run_dir / "states.json"
    states = CH.load_states(sf) if sf.exists() else {i: CH.new_state(t) for i, t in laws.items()}
    done_rounds = len(list(run_dir.glob("texts_r*.json")))
    m = None
    rng = random.Random(a.seed)
    gpu_secs = 0.0
    for rnd in range(done_rounds, a.rounds):
        live = [i for i, s in states.items() if not s["solved"] and s["secs"] < a.budget and not s.get("stalled")]
        if not live:
            break
        t0 = time.time()
        if a.symbolic == "rand":
            texts = {i: rand_equations(rng, a.k) for i in live}
        else:
            if not K.on_ac():
                K.log("on battery: stop (resumable)")
                return 2
            from src import qwen5
            if m is None:
                m = qwen5.load(a.model, str(K.LAB / a.adapter) if a.adapter else None)
            prompts = [S.prompt(states[i]["law"], [show_law(c) for c in states[i]["cuts"]]) for i in live]
            texts = {}
            for s0 in range(0, len(live), a.chunk):
                outs = qwen5.generate(m, prompts[s0:s0 + a.chunk], a.k, T=a.T, top_p=0.95, max_new=a.max_new,
                                      seed=a.seed * 1000 + rnd, alphabet=S.ALPHABET, budget=a.tok_budget)
                for i, o in zip(live[s0:s0 + a.chunk], outs):
                    texts[i] = [x.strip().split("\n")[0] for x in o]
        gpu_secs += time.time() - t0
        (run_dir / f"texts_r{rnd}.json").write_text(json.dumps({"round": rnd, "written": K.now(), "gen_secs": round(time.time() - t0, 1),
                                                                 "texts": texts}))            # provenance before any prover call
        cands = {}
        for i in live:
            seen, cs = set(), []
            known = {show_law(c) for c in states[i]["cuts"]} | {states[i]["law"]}
            for tx in texts[i]:
                e = CH.norm_eq(tx)
                if e is None:
                    continue
                k = show_law(e)
                if k in seen or k in known or size(e[0]) + size(e[1]) > a.max_size:
                    continue
                seen.add(k)
                cs.append(e)
            cands[i] = cs
        before = {i: len(states[i]["cuts"]) for i in live}
        CH.legs(states, cands, a.b, run_dir / "legs", f"r{rnd}", a.workers, max_rounds=a.sub_legs, budget=a.budget)
        for i in live:
            s = states[i]
            s.setdefault("history", []).append({"round": rnd, "proposed": len(texts[i]), "distinct_valid": len(cands[i]),
                                                "new_cuts": len(s["cuts"]) - before[i]})
            if not s["solved"] and len(s["cuts"]) == before[i]:
                s["idle"] = s.get("idle", 0) + 1
                if s["idle"] >= a.patience:
                    s["stalled"] = True
            else:
                s["idle"] = 0
        CH.dump_states(states, sf)
        K.log(f"{a.name} round {rnd}: live {len(live)}, solved so far {sum(s['solved'] for s in states.values())}, "
              f"laws with a new cut {sum(1 for i in live if len(states[i]['cuts']) > before[i])}, gen {time.time() - t0:.0f}s")
        if not K.on_ac():
            K.log("on battery: stop (resumable)")
            return 2
    prov = json.loads(pf.read_text())
    prov.update(finished=K.now(), solved=sum(s["solved"] for s in states.values()))
    pf.write_text(json.dumps(prov, indent=1))
    return 0


def certify(run_dir: Path, limit=None) -> dict:
    """Lean certificate for every solved law of a run: generated, compiled by core Lean 4.35, axioms recorded."""
    states = CH.load_states(run_dir / "states.json")
    cd = run_dir / "lean"
    cd.mkdir(exist_ok=True)
    out = {}
    for i, s in states.items():
        if not s["solved"]:
            continue
        law = parse_law(s["law"])
        rec = {"law": s["law"], "cuts": len(s["cuts"])}
        try:
            src = LC.full_file(law, s["proofs"])
            f = cd / f"{i}.lean"
            f.write_text(src, encoding="utf-8")
            p = subprocess.run(LEAN + [str(f)], capture_output=True, text=True, timeout=600)
            o = p.stdout + p.stderr
            ax = [l for l in o.splitlines() if "axioms" in l]
            bad = p.returncode != 0 or "error" in o or "sorry" in o
            ok_ax = bool(ax) and all(x.strip() in ("propext", "Classical.choice", "Quot.sound") for l in ax if "depends on axioms" in l
                                     for x in l.split("[", 1)[1].rstrip("]").split(","))
            rec.update(lean_ok=(not bad) and ok_ax, axioms=ax, sha256=K.sha_file(f), file=str(f.relative_to(K.LAB)))
            if bad:
                rec["lean_output"] = o[:600]
        except (LC.CertError, subprocess.TimeoutExpired) as e:
            rec.update(lean_ok=False, error=f"{type(e).__name__}: {e}")
        out[i] = rec
        if limit and len(out) >= limit:
            break
    (run_dir / "lean_report.json").write_text(json.dumps(out, indent=1))
    return out


def cmd_run(a):
    laws = load_set(a.set)
    if a.limit:
        laws = dict(list(laws.items())[:a.limit])
    return run(a, laws, ARMS / f"{a.name}_{a.set}_s{a.seed}")


def cmd_cert(a):
    rep = certify(ARMS / a.run)
    print(json.dumps({"solved": len(rep), "lean_ok": sum(r["lean_ok"] for r in rep.values())}))


def cmd_table(a):
    print(f"{'run':34s} {'laws':>5s} {'solved':>6s} {'with cut':>8s} {'prover s/law':>12s} {'Lean ok':>8s}")
    for d in sorted(ARMS.glob("*")):
        if not (d / "states.json").exists():
            continue
        st = CH.load_states(d / "states.json")
        lr = json.loads((d / "lean_report.json").read_text()) if (d / "lean_report.json").exists() else {}
        n = len(st)
        print(f"{d.name:34s} {n:5d} {sum(s['solved'] for s in st.values()):6d} {sum(1 for s in st.values() if s['cuts']):8d} "
              f"{sum(s['secs'] for s in st.values()) / max(n, 1):12.1f} {sum(r['lean_ok'] for r in lr.values()) if lr else '-':>8}")


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "cert", "table"])
    ap.add_argument("--set", default="dev")
    ap.add_argument("--name", default="L1")
    ap.add_argument("--model", default="Qwen3-4B")
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--symbolic", default=None, choices=[None, "rand"])
    ap.add_argument("--run", default=None)
    ap.add_argument("--k", type=int, default=32)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--max-new", dest="max_new", type=int, default=72)
    ap.add_argument("--max-size", dest="max_size", type=int, default=45)
    ap.add_argument("--rounds", type=int, default=6)
    ap.add_argument("--sub-legs", dest="sub_legs", type=int, default=6)
    ap.add_argument("--patience", type=int, default=2)
    ap.add_argument("--b", type=float, default=2)
    ap.add_argument("--budget", type=float, default=120)
    ap.add_argument("--chunk", type=int, default=24)
    ap.add_argument("--tok-budget", dest="tok_budget", type=int, default=40000)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--limit", type=int, default=0)
    a = ap.parse_args(argv)
    K.low_priority()
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    import sys
    sys.exit(main() or 0)

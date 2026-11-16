"""Phase 8 (CPU, NON-TARGET laws only): oracle headroom of lemma guidance in the collapse channel.

How much can candidate lemmas help the prover, if the proposer were as good as an oracle that samples lemmas of a
known proof?  Used to set the proposer arm's parameters (k candidates, leg seconds b, rounds, per-law budget).

  python -m p8.headroom8 select            laws: tier-2 proofs and the 20 slowest tier-1 proofs, ids below L0300
  python -m p8.headroom8 reprove           clean strategies (D10, LRS), 5 s: direct proof time and the oracle lemmas
  python -m p8.headroom8 run [--max-seconds 95] [--only TAG ...]
                                           runs the queue of configurations through p8.chain.legs, one leg per
                                           prover batch; resumable; stops before the time limit of one command
  python -m p8.headroom8 table             tables from the stored files (tables.json, tables.md)

Experiments (each for leg seconds b in 0.5, 1, 2):
  base      no candidate (the prover alone, conjecture x = y)
  density   a random fraction p of the Skolem-free lemmas of the law's own proof (nested samples: p = 0.05 is a
            subset of p = 0.1, ...), p in 0.05, 0.1, 0.3, 1.0
  far       only the last third of the proof's lemmas (cuts far from the axioms)
  distract  30 lemmas of OTHER laws' proofs and nothing else
  mixed     density p = 0.3 plus the same 30 distractors, shuffled
Everything is written under runs8/agents/oracle-headroom/.  Rule of this hour: 2 workers, batches of at most 60
prover jobs, timeouts of at most 5 s.
"""
from __future__ import annotations

import argparse
import json
import random
import time
from pathlib import Path

from protected.phase5.terms5 import canon, parse_law, show_law
from p8 import chain as CH
from p8 import common as K
from p8 import tptp as T

OUT = K.LAB / "runs8" / "agents" / "oracle-headroom"
PROBE = K.LAB / "runs8" / "probe"
DEV = K.LAB / "runs8" / "sets" / "dev.json"
ID_LIMIT = 300                      # only development ids below L0300 may be used
PS = (0.05, 0.1, 0.3, 1.0)
BS = (0.5, 1.0, 2.0)
N_DISTRACT = 30
MAX_LEGS = 10
WORKERS = 2
STRATS = ("D10", "LRS")


def allowed(i: str) -> bool:
    return i.startswith("L") and i[1:].isdigit() and int(i[1:]) < ID_LIMIT


def read_jsonl(p) -> list:
    return [json.loads(l) for l in Path(p).read_text().splitlines() if l.strip()]


# ------------------------------------------------------------------ candidate builders (pure)
def sym_key(eq) -> str:
    """key of an equation up to renaming and side swap (terms5.canon renames only; it does not orient)."""
    return min(show_law(canon(eq[0], eq[1])), show_law(canon(eq[1], eq[0])))


def own_lemmas(law_text: str, proof_text: str) -> list:
    """texts of the Skolem-free lemmas of a proof, in proof order, without x = y itself and without the law
    (in either orientation)."""
    law_key = sym_key(parse_law(law_text))
    out, seen = [], set()
    for eq, _, _ in T.proof_lemmas(proof_text):
        if isinstance(eq[0], int) and isinstance(eq[1], int):
            continue
        t, k = show_law(eq), sym_key(eq)
        if k == law_key or CH.norm_eq(t) is None or k in seen:
            continue
        seen.add(k)
        out.append(t)
    return out


def frac_sample(lemmas: list, p: float, key: str, seed: int = 0) -> list:
    """a random fraction p of the lemmas (at least one), in proof order; nested in p for a fixed key and seed."""
    n = len(lemmas)
    if n == 0 or p <= 0:
        return []
    m = min(n, max(1, int(round(p * n))))
    perm = random.Random(f"{seed}|{key}").sample(range(n), n)
    return [lemmas[j] for j in sorted(perm[:m])]


def far_third(lemmas: list) -> list:
    n = len(lemmas)
    return lemmas[n - max(1, n // 3):] if n else []


def distractors(i: str, lemmas: dict, laws: dict, n: int = N_DISTRACT, seed: int = 0) -> list:
    """n lemmas drawn from the proofs of the other laws, none of them a lemma of law i or law i itself (in either
    orientation)."""
    own = {sym_key(parse_law(t)) for t in lemmas[i]} | {sym_key(parse_law(laws[i]))}
    pool = sorted({t for j, ls in lemmas.items() if j != i for t in ls if sym_key(parse_law(t)) not in own})
    return random.Random(f"{seed}|distract|{i}").sample(pool, min(n, len(pool)))


def candidates(cfg: dict, i: str, lemmas: dict, laws: dict, seed: int = 0) -> list:
    e = cfg["exp"]
    if e == "base":
        return []
    if e == "density":
        return frac_sample(lemmas[i], cfg["p"], i, seed)
    if e == "far":
        return far_third(lemmas[i])
    d = distractors(i, lemmas, laws, N_DISTRACT, seed)
    if e == "distract":
        return d
    if e == "mixed":
        c = frac_sample(lemmas[i], cfg["p"], i, seed) + d
        random.Random(f"{seed}|mix|{i}").shuffle(c)
        return c
    raise ValueError(e)


def queue() -> list:
    q = []

    def add(exp, p, b):
        q.append({"exp": exp, "p": p, "b": b, "tag": f"{exp}_p{int(round(p * 100)):03d}_b{int(round(b * 10)):02d}"})
    for b in BS:
        add("base", 0.0, b)
    for p in PS:
        add("density", p, 1.0)
    for e, p in (("far", 0.0), ("distract", 0.0), ("mixed", 0.3)):
        add(e, p, 1.0)
    for b in (0.5, 2.0):
        for p in PS:
            add("density", p, b)
    for b in (0.5, 2.0):
        for e, p in (("far", 0.0), ("distract", 0.0), ("mixed", 0.3)):
            add(e, p, b)
    return q


# ------------------------------------------------------------------ steps
def cmd_select(a):
    dev = json.loads(DEV.read_text())["laws"]
    sel, info = {}, {}
    for tier, n in ((2, None), (1, a.n_slow)):
        rs = [r for r in read_jsonl(PROBE / f"triv_tier{tier}.jsonl") if r["status"] == "Theorem"]
        ok = [r for r in rs if allowed(r["id"]) and r["id"] in dev and r["id"] not in sel]
        ok.sort(key=lambda r: (-r["secs"], r["id"]))
        info[f"tier{tier}"] = {"proved": len(rs), "ids_below_limit": len(ok), "taken": len(ok[:n] if n else ok)}
        for r in (ok[:n] if n else ok):
            sel[r["id"]] = {"law": dev[r["id"]], "tier": tier, "casc_secs": r["secs"]}
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "laws.json").write_text(json.dumps({"written": K.now(), "id_limit": ID_LIMIT, "info": info, "laws": sel}, indent=1))
    print(json.dumps(info), "| selected", len(sel))


def cmd_reprove(a):
    sel = json.loads((OUT / "laws.json").read_text())["laws"]
    probs = {i: T.problem(parse_law(v["law"])) for i, v in sel.items()}
    assert len(probs) * len(STRATS) <= 60
    t0 = time.time()
    res = T.prove_many(probs, OUT / "reprove_t5.jsonl", 5, STRATS, WORKERS, K.log)
    raw = {r["id"]: r for r in read_jsonl(OUT / "reprove_t5.jsonl")}
    stored = {r["id"]: r for tier in (1, 2) for r in read_jsonl(PROBE / f"triv_tier{tier}.jsonl")
              if r["status"] == "Theorem" and r["id"] in sel}
    out = {}
    for i, v in sel.items():
        r = res.get(i, {})
        rec = dict(v, clean_status=r.get("status"), clean_secs_sum=r.get("secs"), clean_first_secs=r.get("first_secs"),
                   clean_strategy=r.get("strategy"),
                   per_strategy={s: {"status": raw.get(f"{i}|{s}", {}).get("status"), "secs": raw.get(f"{i}|{s}", {}).get("secs")}
                                 for s in STRATS})
        if r.get("status") == "Theorem":
            lem, src = own_lemmas(v["law"], r["proof"]), "clean"
        else:                                   # no clean proof within 5 s: lemmas of the stored portfolio proof, if they parse
            try:
                lem, src = own_lemmas(v["law"], stored[i].get("proof", "")), "casc_stored"
            except Exception as e:              # noqa: BLE001
                lem, src = [], f"none ({type(e).__name__})"
        rec.update(lemmas=lem, lemma_source=src if lem else None)
        out[i] = rec
    (OUT / "direct.json").write_text(json.dumps({"written": K.now(), "wall_secs": round(time.time() - t0, 1), "laws": out}, indent=1))
    print(f"reproved {sum(1 for r in out.values() if r['clean_status'] == 'Theorem')} of {len(out)} within 5 s; "
          f"with lemmas {sum(1 for r in out.values() if r['lemmas'])}; wall {time.time() - t0:.0f}s")


def load_direct():
    d = json.loads((OUT / "direct.json").read_text())["laws"]
    lemmas = {i: r["lemmas"] for i, r in d.items() if r["lemmas"]}
    laws = {i: d[i]["law"] for i in lemmas}
    return d, lemmas, laws


def run_config(cfg: dict, lemmas: dict, laws: dict, t_end: float, max_legs: int = MAX_LEGS, workers: int = WORKERS) -> bool:
    """one configuration, one leg per prover batch (p8.chain.legs with max_rounds = 1), until every law is solved or
    proves nothing in a leg, or max_legs.  Returns True when finished; False when stopped for time (resumable)."""
    cdir = OUT / "cfg"
    cdir.mkdir(parents=True, exist_ok=True)
    mf, sf = cdir / f"{cfg['tag']}.json", cdir / f"{cfg['tag']}.states.json"
    ids = sorted(lemmas)
    if mf.exists():
        meta, states = json.loads(mf.read_text()), CH.load_states(sf)
    else:
        c0 = {i: candidates(cfg, i, lemmas, laws) for i in ids}
        meta = {"cfg": cfg, "leg": 0, "active": ids, "cands0": c0, "rest": {i: list(c) for i, c in c0.items()}, "untold": {},
                "leg_wall": [], "cap_hit": [], "done": False, "started": K.now()}
        states = {i: CH.new_state(laws[i]) for i in ids}
    b = cfg["b"]
    while not meta["done"]:
        act = meta["active"]
        if not act or meta["leg"] >= max_legs:
            meta["cap_hit"] = list(act)
            meta["done"] = True
            break
        assert len(act) * len(STRATS) <= 60
        if time.time() + len(act) * len(STRATS) * b / workers + 8 > t_end:
            break
        cands = {i: [parse_law(t) for t in meta["rest"][i]] for i in act}
        before = {i: len(states[i]["cuts"]) for i in act}
        t0 = time.time()
        leg_dir = OUT / "legs" / cfg["tag"]
        CH.legs(states, cands, b, leg_dir, f"leg{meta['leg']}", workers, max_rounds=1, strategies=STRATS)
        meta["leg_wall"].append(round(time.time() - t0, 1))
        raw = {r["id"]: r for r in read_jsonl(leg_dir / f"leg{meta['leg']}_r0.jsonl")}
        nxt = []
        for i in act:
            s = states[i]
            if s["solved"]:
                continue
            if len(s["cuts"]) > before[i]:
                cut = show_law(s["cuts"][-1])
                meta["rest"][i] = [t for t in meta["rest"][i] if show_law(parse_law(t)) != cut]
                nxt.append(i)
            elif any(raw.get(f"{i}|{st}", {}).get("status") == "Theorem" for st in STRATS):
                meta["untold"][i] = meta["untold"].get(i, 0) + 1          # proved something, but which goal is unclear
        meta["active"], meta["leg"] = nxt, meta["leg"] + 1
        CH.dump_states(states, sf)
        mf.write_text(json.dumps(meta))
    if meta["done"] and "finished" not in meta:
        meta["finished"] = K.now()
    CH.dump_states(states, sf)
    mf.write_text(json.dumps(meta))
    return meta["done"]


def run_config2(cfg: dict, lemmas: dict, laws: dict, mode: str = "multi_c", strategies=STRATS, collapse=None,
                max_legs: int = MAX_LEGS, workers: int = WORKERS, sub: str = "cfg2") -> dict:
    """Reviewer's runner (2026-11-16): the same configuration and the same candidates as run_config, but the legs are
    p8.chain2.legs2 (one driver call per leg for all laws, exact ledger) in `mode`, with at most max_legs legs per
    law (the cap of run_config).  Writes <sub>/<tag>__<mode>_<strategies>.states.json and .json (info, per-law rows).
    Not resumable inside a configuration: one configuration is one command (about 10-60 s at b = 1)."""
    from p8 import chain2 as C2
    ids = sorted(lemmas)
    c0 = {i: candidates(cfg, i, lemmas, laws) for i in ids}
    name = f"{cfg['tag']}__{mode}_{'+'.join(strategies)}" + (f"_c{'+'.join(collapse)}" if collapse else "")
    d = OUT / sub
    d.mkdir(parents=True, exist_ok=True)
    states = {i: CH.new_state(laws[i]) for i in ids}
    t0 = time.time()
    info = C2.legs2(states, {i: [parse_law(t) for t in c0[i]] for i in ids}, cfg["b"], OUT / "legs2" / name, "leg",
                    workers=workers, max_rounds=max_legs, strategies=tuple(strategies), mode=mode, log=K.log,
                    collapse_strategies=tuple(collapse) if collapse else None)
    info.update(cfg=cfg, name=name, written=K.now(), wall_total=round(time.time() - t0, 1),
                laws={i: {"cands": len(c0[i]), "solved": s["solved"], "cuts": len(s["cuts"]), "legs": s["legs"],
                          "secs": s["secs"], "capped": (not s["solved"]) and s["legs"] >= max_legs,
                          "oracle_cuts": sum(1 for c in s["cuts"] if show_law(c) in set(lemmas[i]))}
                      for i, s in states.items()})
    CH.dump_states(states, d / f"{name}.states.json")
    (d / f"{name}.json").write_text(json.dumps(info, indent=1))
    return info


def cmd_run2(a):
    """python -m p8.headroom8 run2 --only <tag> ... [--mode multi_c] [--strats D10 LRS] [--collapse D10]"""
    if not K.on_ac():
        print("on battery: run2 not started (needs AC)")
        return 2
    from p8 import strategies8 as S8
    S8.install([n for n in set(a.strats) | set(a.collapse or []) if n not in T.CLEAN])
    _, lemmas, laws = load_direct()
    q = {c["tag"]: c for c in queue()}
    for tag in a.only or []:
        info = run_config2(q[tag], lemmas, laws, a.mode, tuple(a.strats), tuple(a.collapse) if a.collapse else None)
        L = info["laws"]
        print(info["name"], "solved", sum(r["solved"] for r in L.values()), "of", len(L), "capped",
              sum(r["capped"] for r in L.values()), "prover s", info["prover_secs"], "wall", info["wall_total"],
              "legs max", max(r["legs"] for r in L.values()), flush=True)


def cmd_run(a):
    t_end = time.time() + a.max_seconds
    _, lemmas, laws = load_direct()
    for cfg in queue():
        if a.only and cfg["tag"] not in a.only:
            continue
        done = run_config(cfg, lemmas, laws, t_end)
        K.log(cfg["tag"], "done" if done else "stopped for time (resumable)")
        if not done:
            break
    left = [c["tag"] for c in queue() if not ((OUT / "cfg" / f"{c['tag']}.json").exists()
                                              and json.loads((OUT / "cfg" / f"{c['tag']}.json").read_text())["done"])]
    print("configurations left:", len(left), left[:4])


# ------------------------------------------------------------------ tables
def _mean(xs):
    xs = list(xs)
    return round(sum(xs) / len(xs), 2) if xs else None


def summarize() -> dict:
    direct, lemmas, _ = load_direct()
    metas, base = {}, {}
    for cfg in queue():
        mf = OUT / "cfg" / f"{cfg['tag']}.json"
        if not mf.exists():
            continue
        meta = json.loads(mf.read_text())
        st = json.loads((OUT / "cfg" / f"{cfg['tag']}.states.json").read_text())
        metas[cfg["tag"]] = (cfg, meta, st)
        if cfg["exp"] == "base" and meta["done"]:
            base[cfg["b"]] = {i: s["solved"] for i, s in st.items()}
    rows = []
    for tag, (cfg, meta, st) in metas.items():
        ids = sorted(st)
        solved = [i for i in ids if st[i]["solved"]]
        bs = base.get(cfg["b"])
        total = round(sum(st[i]["secs"] for i in ids), 1)
        own_cuts = sum(1 for i in ids for c in st[i]["cuts"] if c in set(lemmas[i]))
        rows.append({
            "tag": tag, "exp": cfg["exp"], "p": cfg["p"], "b": cfg["b"], "done": meta["done"], "laws": len(ids),
            "solved": len(solved),
            "gained_vs_base": None if bs is None else sum(1 for i in solved if not bs.get(i)),
            "lost_vs_base": None if bs is None else sum(1 for i in ids if bs.get(i) and not st[i]["solved"]),
            "mean_cands": _mean(len(meta["cands0"][i]) for i in ids),
            "mean_cuts_solved": _mean(len(st[i]["cuts"]) for i in solved),
            "mean_cuts_all": _mean(len(st[i]["cuts"]) for i in ids),
            "max_cuts": max((len(st[i]["cuts"]) for i in ids), default=0),
            "oracle_cuts": own_cuts, "other_cuts": sum(len(st[i]["cuts"]) for i in ids) - own_cuts,
            "mean_legs": _mean(st[i]["legs"] for i in ids), "max_legs": max((st[i]["legs"] for i in ids), default=0),
            "prover_secs_total": total, "prover_secs_per_law": round(total / max(len(ids), 1), 2),
            "prover_secs_per_solved": round(total / len(solved), 2) if solved else None,
            "direct5_secs_per_law": _mean(direct[i]["clean_secs_sum"] for i in ids if direct[i]["clean_secs_sum"] is not None),
            "cap_hit": len(meta.get("cap_hit", [])), "untold": sum(meta["untold"].values()),
            "wall_secs": round(sum(meta["leg_wall"]), 1)})
    per_law = []
    for i, r in direct.items():
        per_law.append({"id": i, "tier": r["tier"], "casc_secs": r["casc_secs"], "clean_status": r["clean_status"],
                        "clean_first_secs": r["clean_first_secs"], "clean_secs_sum": r["clean_secs_sum"],
                        "lemmas": len(r["lemmas"]), "lemma_source": r["lemma_source"],
                        "base_solved": {str(b): base[b].get(i) for b in sorted(base)}})
    return {"written": K.now(), "rows": rows, "per_law": per_law}


COLS = ["tag", "done", "laws", "solved", "gained_vs_base", "lost_vs_base", "mean_cands", "mean_cuts_solved", "max_cuts",
        "oracle_cuts", "other_cuts", "mean_legs", "max_legs", "prover_secs_per_law", "prover_secs_per_solved",
        "direct5_secs_per_law", "cap_hit", "untold", "wall_secs"]


def to_md(tab: dict) -> str:
    out = ["| " + " | ".join(COLS) + " |", "|" + "---|" * len(COLS)]
    for r in tab["rows"]:
        out.append("| " + " | ".join("-" if r[c] is None else str(r[c]) for c in COLS) + " |")
    pc = ["id", "tier", "casc_secs", "clean_status", "clean_first_secs", "clean_secs_sum", "lemmas", "lemma_source", "base_solved"]
    out += ["", "| " + " | ".join(pc) + " |", "|" + "---|" * len(pc)]
    for r in tab["per_law"]:
        out.append("| " + " | ".join("-" if r[c] is None else str(r[c]) for c in pc) + " |")
    return "\n".join(out) + "\n"


def cmd_table(a):
    tab = summarize()
    (OUT / "tables.json").write_text(json.dumps(tab, indent=1))
    md = to_md(tab)
    (OUT / "tables.md").write_text(md)
    print(md)


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["select", "reprove", "run", "run2", "table"])
    ap.add_argument("--n-slow", dest="n_slow", type=int, default=20)
    ap.add_argument("--max-seconds", dest="max_seconds", type=float, default=95)
    ap.add_argument("--only", nargs="*", default=None)
    ap.add_argument("--mode", default="multi_c", choices=["multi", "multi_c", "single"])
    ap.add_argument("--strats", nargs="+", default=list(STRATS))
    ap.add_argument("--collapse", nargs="*", default=None)
    a = ap.parse_args(argv)
    K.low_priority()
    OUT.mkdir(parents=True, exist_ok=True)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    import sys
    sys.exit(main() or 0)

"""p9.hintlora: a learned proposer of substitution instances for A4's prover of finite collapse (the experiment of
A4.md section 9 / 10.3, never run before 2026-11-30).

David's design on the finite side: the proposer names substitution instances {variable := term} of the law; the
prover applies the finite inverse rule T1 to them (fintheory.Prover(inst_hints=...)); every derived equation is
replayed by fintheory's independent checker; only checked derivations count; training rows are instances that
occur IN CHECKED DERIVATIONS (rule A3).  A bad proposal costs time and nothing else.

Controls of the channel (all measured on 2026-11-30): no hints; the unifiers of two subterms (p9.finhint.u_hints);
the unifiers plus 30 random instances per orientation (p9.finhint.r_hints, seeded).  The learned arm gets the
unifiers plus at most 30 distinct sampled instances, so the comparison with the random arm is at equal numbers.

  python -m p9.hintlora rows   --out runs9/hintlora/rows_dev.jsonl [--sets ...] [--secs 3]      development laws only
  python -m p9.hintlora train  --name h1 [--steps 200]
  python -m p9.hintlora sample --name h1 --laws <file.json> --tag <t> [--n 64]
  python -m p9.hintlora eval   --name h1 --tag <t> --out runs9/hintlora/<name>.jsonl [--secs 6] [--arms ...]
  python -m p9.hintlora table  --out ...
Human-written machinery (rule A1): this module (Claude, lab agent, 2026-11-30); the prover, its checker and the
hint channel are A4's (p8/fintheory.py, unchanged).
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import random
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs9" / "hintlora"
FROZEN_SHA = "93543ca498b3b8a8b275e1ee65c78986786f347f77f8e3d8517e9930989872ea"
NAMES = "xyzwuv"
ALPHABET = set("xyzwuv:=*(); ")


def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def rj(p):
    p = Path(p)
    out = []
    if p.exists():
        for l in p.read_text(encoding="utf-8").splitlines():
            if l.strip():
                try:
                    out.append(json.loads(l))
                except json.JSONDecodeError:
                    pass
    return out


def prompt(law_text: str) -> str:
    return ("Substitution instance of a magma law for the finite inverse rule (variable := term ; ...).\n"
            f"Law: {law_text}\nInstance:")


# ---------------------------------------------------------------------------------------------- substitutions
def sub_text(sg) -> str:
    from p8 import fintheory as F
    return " ; ".join(f"{F.show(v)} := {F.show(t)}" for v, t in sorted(sg.items()))


def parse_sub(text, law):
    """'w := y*y ; x := z' -> {3: (1, 1), 0: 2}, or None.  Only the law's own variables; x must go to a variable."""
    from p8 import fintheory as F
    x, t = law
    vs = F.tvars(t) | {x}
    out = {}
    for part in text.split(";"):
        part = part.strip()
        if not part:
            continue
        if ":=" not in part:
            return None
        lhs, rhs = (z.strip() for z in part.split(":=", 1))
        if len(lhs) != 1 or lhs not in NAMES:
            return None
        v = NAMES.index(lhs)
        if v not in vs or v in out:
            return None
        term = _term(rhs)
        if term is None or not (F.tvars(term) <= vs):
            return None
        if term != v:
            out[v] = term
    if not out or (x in out and not isinstance(out[x], int)):
        return None
    return out


def _term(s):
    toks = [c for c in s if not c.isspace()]
    pos = [0]

    def atom():
        if pos[0] >= len(toks):
            raise ValueError
        c = toks[pos[0]]
        pos[0] += 1
        if c == "(":
            t = expr()
            if pos[0] >= len(toks) or toks[pos[0]] != ")":
                raise ValueError
            pos[0] += 1
            return t
        if c in NAMES:
            return NAMES.index(c)
        raise ValueError

    def expr():
        t = atom()
        while pos[0] < len(toks) and toks[pos[0]] == "*":
            pos[0] += 1
            t = (t, atom())
        return t
    try:
        t = expr()
        return t if pos[0] == len(toks) else None
    except ValueError:
        return None


def used_instances(der):
    """The substitution instances of the law (equation 0) that a derivation uses, without the identity and without
    pure renamings of the variables."""
    from p8 import fintheory as F
    out = []
    for e in der["eqs"]:
        j = e["just"]
        if e["id"] == 0 or j["rule"] != "chain" or len(j["steps"]) != 1 or j["steps"][0][0] != 0:
            continue
        sub = j["steps"][0][3]
        items = sub.items() if isinstance(sub, dict) else sub
        sg = {int(a): F.from_json(b) for a, b in items}
        nz = {v: t for v, t in sg.items() if t != v}
        if not nz:
            continue
        vals = list(sg.values())
        if all(isinstance(t, int) for t in vals) and len(set(vals)) == len(vals):
            continue                                     # a renaming
        out.append(nz)
    return out


# -------------------------------------------------------------------------------------------------------- rows
_G = {}


def _rows_task(i):
    from p8 import fintheory as F
    from p9.finhint import r_hints, u_hints
    it = _G["laws"][i]
    law = F.parse(it["law"])
    kw = _G["prover"]
    row = {"id": it["id"], "set": it["set"], "law": it["law"], "found": []}
    for orient, L in (("law", law), ("dual", F.dual_law(law))):
        plain = F.Prover(L, secs=_G["secs"], **kw).run()["status"] == "PROVED"
        for seed in _G["seeds"]:
            uh = u_hints(L)
            rh = r_hints(L, seed=seed)
            res = F.Prover(L, secs=_G["secs"], inst_hints=uh + rh, **kw).run()
            if res["status"] != "PROVED":
                continue
            ok, _ = F.check(res["derivation"], it["law"], orient)
            if not ok:
                continue
            ukeys = {sub_text(h) for h in uh}
            for sg in used_instances(res["derivation"]):
                tx = sub_text(sg)
                row["found"].append({"law": F.show_eq(*L), "sub": tx, "from": "unifier" if tx in ukeys else "random",
                                     "plain_proves": plain, "seed": seed, "orientation": orient})
    return row


def cmd_rows(a):
    from p8 import fintheory as F
    from p9 import pool9
    if sha(LAB / "p8" / "fintheory.py") != FROZEN_SHA:
        raise SystemExit("p8/fintheory.py is not the file A4 froze on 2026-11-20")
    st = json.loads((LAB / "runs8/swarm/A4/target_settings.json").read_text())
    ds = json.loads((LAB / "runs8/swarm/A4/devsets.json").read_text())
    laws = []
    for name in a.sets.split(","):
        for k, d in enumerate(ds["sets"][name]):
            if d["held_out"] or F.held_out(F.parse(d["law"])):
                continue                                  # held-out development laws are never trained on
            laws.append({"id": f"{name}:{k}", "set": name, "law": d["law"]})
    random.Random(0).shuffle(laws)
    if a.limit:
        laws = laws[:a.limit]
    _G.update(laws=laws, secs=a.secs, prover=dict(st["prover"]), seeds=[int(s) for s in a.seeds.split(",")])
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "sets": a.sets, "n": len(laws), "secs": a.secs,
                                 "seeds": a.seeds, "prover": st["prover"], "fintheory_sha256": FROZEN_SHA,
                                 "sha256": {f: sha(LAB / f) for f in ("p9/hintlora.py", "p9/finhint.py")}}) + "\n")
    todo = [i for i, l in enumerate(laws) if l["id"] not in done]
    print(f"{now()} rows: {len(laws)} non-held-out development laws, {len(done)} done, {len(todo)} to do", flush=True)
    fh = out.open("a")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": laws[item]["id"], "set": laws[item]["set"], "law": laws[item]["law"], "found": [], **res}
        fh.write(json.dumps(res) + "\n")
    t0 = time.time()
    dn, k, stp = pool9.run(_rows_task, todo, workers=a.workers, wall=a.wall,
                           per_task=a.secs * 2 * (1 + len(_G["seeds"])) * 1.5 + 30, on_result=on_result)
    fh.close()
    rows = [r for r in rj(out) if "id" in r]
    f = [x for r in rows for x in r["found"]]
    print(f"{now()} this call: {dn} laws, {k} killed, {'wall limit' if stp else 'complete'}, {time.time() - t0:.1f} s; "
          f"laws {len(rows)}; laws with a used instance {sum(1 for r in rows if r['found'])}; instances {len(f)}: "
          f"{dict(collections.Counter(x['from'] for x in f))}; where the plain prover fails "
          f"{sum(1 for x in f if not x['plain_proves'])}; distinct (law, instance) {len({(x['law'], x['sub']) for x in f})}")


# ------------------------------------------------------------------------------------------------------- train
def cmd_train(a):
    from src import qwen5 as Q
    rows = [x for r in rj(LAB / a.rows) if "id" in r for x in r["found"]]
    seen, ex = set(), []
    per = collections.Counter()
    for x in rows:
        key = (x["law"], x["sub"])
        if key in seen or per[x["law"]] >= 4:
            continue
        seen.add(key)
        per[x["law"]] += 1
        ex.append({"prompt": prompt(x["law"]), "target": x["sub"], "from": x["from"], "plain_proves": x["plain_proves"]})
    random.Random(0).shuffle(ex)
    od = OUT / a.name
    od.mkdir(parents=True, exist_ok=True)
    (od / "rows_train.json").write_text(json.dumps(ex))
    logs = []

    def log(s):
        logs.append(s)
        print(s, flush=True)
    ad = od / f"{a.model}_s{a.seed}"
    info = Q.train_lora([{"prompt": e["prompt"], "target": e["target"]} for e in ex], ad, name=a.model, r=32,
                        steps=a.steps, batch=16, micro=16, seed=a.seed, log=log)
    meta = {"finished": now(), "rows_file": a.rows, "rows_sha256": sha(LAB / a.rows), "examples": len(ex),
            "laws": len(per), "by_source": dict(collections.Counter(e["from"] for e in ex)),
            "where_plain_fails": sum(1 for e in ex if not e["plain_proves"]), "model": a.model, "steps": a.steps,
            "seed": a.seed, "adapter_sha256": sha(ad / "lora.pt"), "info": info, "log": logs,
            "prompt_template_sha256": hashlib.sha256(prompt("@").encode()).hexdigest()}
    (ad / "train_meta.json").write_text(json.dumps(meta, indent=1))
    print(f"examples {len(ex)} on {len(per)} laws {meta['by_source']}; where the plain prover fails "
          f"{meta['where_plain_fails']}; adapter sha256 {meta['adapter_sha256'][:16]}")


# ------------------------------------------------------------------------------------------------------ sample
def cmd_sample(a):
    from p8 import fintheory as F
    from src import qwen5 as Q
    od = OUT / a.name
    ad = od / f"{a.model}_s{a.seed_adapter}"
    laws = json.loads((LAB / a.laws).read_text())
    laws = laws["laws"] if isinstance(laws, dict) else laws
    out = od / f"samples_{a.tag}.jsonl"
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "name": a.name, "model": a.model,
                                 "adapter_sha256": sha(ad / "lora.pt"), "laws_file": a.laws,
                                 "laws_sha256": sha(LAB / a.laws), "n": a.n, "T": a.T, "top_p": 0.95, "seed": a.seed,
                                 "prompt_template_sha256": hashlib.sha256(prompt("@").encode()).hexdigest(),
                                 "alphabet": "".join(sorted(ALPHABET))}) + "\n")
    todo = [l for l in laws if l["id"] not in done]
    print(f"{now()} sampling instances: {len(laws)} laws, {len(done)} done, {len(todo)} to do, n {a.n} per orientation", flush=True)
    t0 = time.time()
    m = Q.load(a.model, str(ad))
    ns = 0
    with out.open("a") as fh:
        for s0 in range(0, len(todo), a.chunk):
            if time.time() - t0 > a.wall:
                print("wall limit; resume with the same command", flush=True)
                break
            part = todo[s0:s0 + a.chunk]
            texts = []
            for l in part:
                L = F.parse(l["law"])
                texts += [F.show_eq(*L), F.show_eq(*F.dual_law(L))]
            res = Q.generate(m, [prompt(t) for t in texts], a.n, T=a.T, top_p=0.95, max_new=40,
                             seed=a.seed * 100003 + s0, alphabet=ALPHABET, budget=a.budget)
            for k, l in enumerate(part):
                fh.write(json.dumps({"id": l["id"], "law": l["law"], "oriented": [texts[2 * k], texts[2 * k + 1]],
                                     "samples": [[o.split("\n")[0].strip() for o in res[2 * k]],
                                                 [o.split("\n")[0].strip() for o in res[2 * k + 1]]], "time": now()}) + "\n")
                ns += len(res[2 * k]) + len(res[2 * k + 1])
            fh.flush()
    print(f"{now()} {ns} samples in {time.time() - t0:.1f} s")


# -------------------------------------------------------------------------------------------------------- eval
def _eval_task(i):
    from p8 import fintheory as F
    from p9.finhint import r_hints, u_hints
    it = _G["items"][i]
    law = F.parse(it["law"])
    kw = _G["prover"]
    row = {"id": it["id"], "law": it["law"], "set": it.get("set")}
    orients = [("law", law), ("dual", F.dual_law(law))]
    for arm in _G["arms"]:
        c0 = time.process_time()
        best = None
        nh = 0
        for oi, (orient, L) in enumerate(orients):
            if arm == "plain":
                hints = []
            elif arm == "uhints":
                hints = u_hints(L)
            elif arm.startswith("rhints"):
                hints = u_hints(L) + r_hints(L, seed=int(arm.split(":")[1]) if ":" in arm else 0)
            else:                                         # lora: the unifiers plus the sampled instances
                cnt = collections.Counter(it["samples"][oi])
                subs, seen = [], set()
                for tx, _ in cnt.most_common():
                    sg = parse_sub(tx, L)
                    if sg is None:
                        continue
                    key = sub_text(sg)
                    if key in seen:
                        continue
                    seen.add(key)
                    subs.append(sg)
                    if len(subs) >= 30:
                        break
                hints = u_hints(L) + subs
                row.setdefault("lora_distinct", []).append(len(subs))
            nh += len(hints)
            res = F.Prover(L, secs=_G["secs"] / 2, inst_hints=hints, **kw).run()
            rec = {"status": res["status"], "orientation": orient, "secs": res["secs"]}
            if res["status"] == "PROVED":
                ok, why = F.check(res["derivation"], it["law"], orient)
                rec.update(checked=bool(ok), used=[sub_text(s) for s in used_instances(res["derivation"])],
                           n_eqs=len(res["derivation"]["eqs"]))
                if ok and _G.get("keep"):
                    rec["derivation"] = res["derivation"]
                best = rec
                break
            if best is None:
                best = rec
        best["hints"] = nh
        best["cpu"] = round(time.process_time() - c0, 2)
        row[arm] = best
    return row


def cmd_eval(a):
    from p9 import pool9
    st = json.loads((LAB / "runs8/swarm/A4/target_settings.json").read_text())
    samp = [r for r in rj(OUT / a.name / f"samples_{a.tag}.jsonl") if "id" in r]
    _G.update(items=samp, secs=a.secs, prover=dict(st["prover"]), arms=a.arms.split(","), keep=a.keep)
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "name": a.name, "tag": a.tag, "n": len(samp),
                                 "secs_per_law_and_arm": a.secs, "arms": a.arms, "prover": st["prover"],
                                 "samples_sha256": sha(OUT / a.name / f"samples_{a.tag}.jsonl"),
                                 "fintheory_sha256": FROZEN_SHA,
                                 "sha256": {f: sha(LAB / f) for f in ("p9/hintlora.py", "p9/finhint.py")}}) + "\n")
    todo = [i for i, r in enumerate(samp) if r["id"] not in done]
    print(f"{now()} eval: {len(samp)} laws, {len(done)} done, {len(todo)} to do; arms {a.arms}; {a.secs} CPU-s per law and arm", flush=True)
    fh = out.open("a")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": samp[item]["id"], "law": samp[item]["law"], **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    dn, k, stp = pool9.run(_eval_task, todo, workers=a.workers, wall=a.wall,
                           per_task=a.secs * 1.5 * len(_G["arms"]) + 40, on_result=on_result)
    fh.close()
    print(f"{now()} this call: {dn} laws, {k} killed, {'wall limit' if stp else 'complete'}, {time.time() - t0:.1f} s")
    cmd_table(a)


def cmd_table(a):
    rows = rj(LAB / a.out)
    head = rows[0] if rows and rows[0].get("header") else {}
    rows = [r for r in rows if "id" in r]
    arms = (head.get("arms") or "").split(",")
    print(f"file {a.out}: adapter {head.get('name')}, samples {head.get('tag')}, laws {len(rows)} of {head.get('n')}, "
          f"{head.get('secs_per_law_and_arm')} CPU-s per law and arm")
    ok = {arm: {r["id"] for r in rows if arm in r and r[arm]["status"] == "PROVED" and r[arm].get("checked")} for arm in arms}
    for arm in arms:
        st = collections.Counter(r[arm]["status"] for r in rows if arm in r)
        print(f"  {arm:10} proved+checked {len(ok[arm]):4d} | " + ", ".join(f"{k} {v}" for k, v in sorted(st.items()) if k != "PROVED"))
    if "lora" in ok:
        others = set().union(*[v for k, v in ok.items() if k != "lora"]) if len(ok) > 1 else set()
        only = sorted(ok["lora"] - others)
        print(f"  proved with the adapter's instances and by NO other arm of this file: {len(only)} {only[:20]}")
        for r in rows:
            if r["id"] in only:
                print(f"     {r['id']} {r['law']} | instances used in the checked derivation: {r['lora'].get('used')}")
        used = [u for r in rows if r["id"] in ok["lora"] for u in r["lora"].get("used", [])]
        print(f"  derivations of the adapter arm that use an instance: {sum(1 for r in rows if r['id'] in ok['lora'] and r['lora'].get('used'))}")
        ld = [x for r in rows for x in r.get("lora_distinct", [])]
        if ld:
            print(f"  distinct parsed instances per orientation from the adapter: median {sorted(ld)[len(ld) // 2]}, max {max(ld)}")


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.hintlora")
    ap.add_argument("cmd", choices=["rows", "train", "sample", "eval", "table"])
    ap.add_argument("--out", default="")
    ap.add_argument("--rows", default="runs9/hintlora/rows_dev.jsonl")
    ap.add_argument("--sets", default="NO_FINITE_MODEL,KNOWN_AUSTIN_10,TRIVIAL")
    ap.add_argument("--seeds", default="0,1")
    ap.add_argument("--secs", type=float, default=3.0)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--name", default="h1")
    ap.add_argument("--model", default="Qwen3-8B")
    ap.add_argument("--steps", type=int, default=200)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--seed-adapter", dest="seed_adapter", type=int, default=0)
    ap.add_argument("--laws", default="")
    ap.add_argument("--tag", default="t")
    ap.add_argument("--n", type=int, default=64)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--budget", type=int, default=600_000)
    ap.add_argument("--chunk", type=int, default=24)
    ap.add_argument("--arms", default="plain,uhints,rhints:0,lora")
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--wall", type=float, default=280.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()

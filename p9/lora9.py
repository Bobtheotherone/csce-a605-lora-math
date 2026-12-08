"""p9.lora9: the clause-program proposer on the workstation (the lab's runtime src/qwen5.py, the witness-aware
checker as the acceptor).

David's design, unchanged: the adapter proposes program text; only an exact checker accepts (here p9.wcheck); the
training rows are certified programs only (rule A3); every sample is written to disk with its provenance before any
checker sees it (rule A5); accepted programs go to the ledger with the component that wrote them.

  python -m p9.lora9 rows   --name devA                      training rows from development material only
  python -m p9.lora9 train  --name devA --model Qwen3-8B --steps 300 [--seed 0]
  python -m p9.lora9 sample --name devA --model Qwen3-8B --laws <file.json> --tag <t> [--n 64] [--T 1.0] [--seed 0]
  python -m p9.lora9 check  --samples runs9/lora/<name>/samples_<t>.jsonl
  python -m p9.lora9 table  --samples ...

rows (development material only; D3's forbidden-class filter is applied to every row):
  archive      runs8/clause/rows_clause.json (phase-6 archive, certified by clause6)
  mask         p9.msweep on the dev HARD laws: the first mask either checker accepts
  implication  wcheck-accepted survivors of D3's dev universe: a law with the program of ANOTHER law that implies it
  instance     the same, where the law is a substitution instance of the program's home law
  repair       p9.vsearch repair arm: programs with more than one clause
A fixed fraction of the laws (by a hash of the class key) is held out: no row of a held-out law is trained on.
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
OUT = LAB / "runs9" / "lora"
WCFG = {"sld_depth": 6, "sld_steps_root": 200000, "inner_depth": 3, "sld_steps_inner": 5000}
HOLDOUT_PCT = 15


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


def held_out(class_key: str) -> bool:
    return int(hashlib.sha256(("p9-holdout|" + class_key).encode()).hexdigest(), 16) % 100 < HOLDOUT_PCT


# ----------------------------------------------------------------------------------------------------------- rows
def cmd_rows(a):
    from protected.phase5.terms5 import class_key, dual, parse_law, show_law
    from p8 import serendip10 as S10
    from p8.clausebox import prompt
    bad = S10._forbidden_dev_keys()
    rows, dropped = [], collections.Counter()

    def add(law_text, prog, kind, src):
        L = parse_law(law_text)
        k = str(class_key(L))
        if k in bad:
            dropped[kind] += 1
            return
        try:
            canon = S10.canon_program(prog)
        except Exception:                                    # noqa: BLE001
            dropped[kind + ":unparsable"] += 1
            return
        rows.append({"prompt": prompt(show_law(L)), "target": prog, "law": show_law(L), "kind": kind, "src": src,
                     "class_key": k, "canon": canon, "held_out": held_out(k)})

    for r in json.loads((LAB / "runs8" / "clause" / "rows_clause.json").read_text()):
        add(r["law"], r["target"], "archive", "runs8/clause/rows_clause.json")
    for r in rj(LAB / "runs9" / "msweep" / "dev_hard.jsonl"):
        if r.get("w"):
            L = parse_law(r["law"])
            add(show_law(L if r["w"]["orientation"] == "law" else dual(L)), r["w"]["program"], "mask",
                "runs9/msweep/dev_hard.jsonl")
    d = LAB / "runs8" / "swarm" / "D3" / "dev"
    P = {p["pid"]: p for p in json.loads((d / "programs.json").read_text())["programs"]}
    oldC = {(r["pid"], r["ol"]): r for r in rj(d / "stageC.jsonl")}
    for r in rj(LAB / "runs9" / "wcheck" / "dev_v1_d6.jsonl"):
        if r.get("kind") == "survivor" and r.get("accepted") is True:
            kind = "instance" if oldC[(r["pid"], r["ol"])]["accepted"] is True else "implication"
            add(r["law"], P[r["pid"]]["text"], kind, "runs9/wcheck/dev_v1_d6.jsonl")
    for f in sorted((LAB / "runs9" / "vsearch").glob("dev_repair*.jsonl")):
        for r in rj(f):
            if r.get("solved") and r.get("clauses", 1) > 1 and not r.get("alarm"):
                L = parse_law(r["law"])
                add(show_law(L if r["orientation"] == "law" else dual(L)), r["program"], "repair",
                    str(f.relative_to(LAB)))
    # one row per (law, program up to renaming); at most 4 programs per law, kinds mixed
    seen, by_law = set(), collections.defaultdict(list)
    for r in rows:
        key = (r["law"], r["canon"])
        if key in seen:
            continue
        seen.add(key)
        by_law[r["law"]].append(r)
    rng = random.Random(0)
    keep = []
    for law in sorted(by_law):
        rs = by_law[law]
        rng.shuffle(rs)
        rs.sort(key=lambda r: {"repair": 0, "implication": 1, "instance": 2, "mask": 3, "archive": 4}[r["kind"]])
        picked, kinds = [], collections.Counter()
        for r in rs:
            if len(picked) < 4 and kinds[r["kind"]] < 2:
                picked.append(r)
                kinds[r["kind"]] += 1
        keep += picked
    rng.shuffle(keep)
    train = [r for r in keep if not r["held_out"]]
    test = [r for r in keep if r["held_out"]]
    od = OUT / a.name
    od.mkdir(parents=True, exist_ok=True)
    (od / "rows_train.json").write_text(json.dumps(train))
    (od / "rows_heldout.json").write_text(json.dumps(test))
    try:
        from tokenizers import Tokenizer
        tok = Tokenizer.from_file(str(Path(os.environ["MDLAB_MODELS"]) / "Qwen3-8B" / "tokenizer.json"))
        tl = sorted(len(tok.encode(" " + r["target"] + "\n", add_special_tokens=False).ids) for r in keep)
        pl = sorted(len(tok.encode(r["prompt"], add_special_tokens=False).ids) for r in keep)
        lens = f"target tokens median {tl[len(tl) // 2]}, max {tl[-1]}; prompt tokens median {pl[len(pl) // 2]}, max {pl[-1]}"
    except Exception as e:                                   # noqa: BLE001
        lens = f"token lengths not measured ({e!r})"
    info = {"written": now(), "name": a.name, "rows_all_sources": len(rows), "rows_distinct": len(seen),
            "rows_kept": len(keep), "train": len(train), "held_out": len(test),
            "train_laws": len({r["law"] for r in train}), "held_out_laws": len({r["law"] for r in test}),
            "train_by_kind": dict(collections.Counter(r["kind"] for r in train)),
            "held_out_by_kind": dict(collections.Counter(r["kind"] for r in test)),
            "dropped_by_forbidden_class": dict(dropped), "holdout_pct": HOLDOUT_PCT, "lengths": lens,
            "sha256": {"rows_train.json": sha(od / "rows_train.json"), "rows_heldout.json": sha(od / "rows_heldout.json")}}
    (od / "rows_info.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info, indent=1))


# ---------------------------------------------------------------------------------------------------------- train
def cmd_train(a):
    from src import qwen5 as Q
    od = OUT / a.name
    rows = json.loads((od / "rows_train.json").read_text())
    ad = od / f"{a.model}_s{a.seed}"
    logs = []

    def log(s):
        logs.append(s)
        print(s, flush=True)
    t0 = time.time()
    info = Q.train_lora([{"prompt": r["prompt"], "target": r["target"]} for r in rows], ad, name=a.model, r=a.rank,
                        steps=a.steps, batch=a.batch, micro=a.micro, seed=a.seed, log=log)
    meta = {"finished": now(), "name": a.name, "model": a.model, "seed": a.seed, "rank": a.rank, "steps": a.steps,
            "batch": a.batch, "rows": len(rows), "rows_sha256": sha(od / "rows_train.json"),
            "adapter_sha256": sha(ad / "lora.pt"), "train_seconds": round(time.time() - t0, 1), "info": info,
            "log": logs, "code_sha256": {"p9/lora9.py": sha(LAB / "p9" / "lora9.py"), "src/qwen5.py": sha(LAB / "src" / "qwen5.py")}}
    (ad / "train_meta.json").write_text(json.dumps(meta, indent=1))
    print("adapter", ad.relative_to(LAB), "sha256", meta["adapter_sha256"][:16], "seconds", meta["train_seconds"])


# --------------------------------------------------------------------------------------------------------- sample
def cmd_sample(a):
    import torch
    from src import qwen5 as Q
    from p8.clausebox import DSL_CHARS, prompt
    od = OUT / a.name
    ad = od / f"{a.model}_s{a.seed_adapter}"
    laws = json.loads((LAB / a.laws).read_text())
    if a.limit:
        laws = laws[:a.limit]
    out = od / f"samples_{a.tag}.jsonl"
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        head = {"header": True, "time": now(), "name": a.name, "model": a.model, "adapter": str(ad.relative_to(LAB)),
                "adapter_sha256": sha(ad / "lora.pt") if not a.base else None, "base_model_only": bool(a.base),
                "laws_file": a.laws, "laws_sha256": sha(LAB / a.laws), "n": a.n, "T": a.T, "top_p": a.top_p,
                "max_new": a.max_new, "seed": a.seed, "prompt_template_sha256":
                    hashlib.sha256(prompt("@LAW@").encode()).hexdigest(), "alphabet": "".join(sorted(DSL_CHARS)),
                "code_sha256": {"p9/lora9.py": sha(LAB / "p9" / "lora9.py"), "src/qwen5.py": sha(LAB / "src" / "qwen5.py")}}
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(head) + "\n")
    todo = [l for l in laws if l["id"] not in done]
    print(f"{now()} sampling: {len(laws)} laws, {len(done)} done, {len(todo)} to do, n {a.n}, wall {a.wall} s", flush=True)
    t0 = time.time()
    m = Q.load(a.model, None if a.base else str(ad))
    print(f"{now()} model loaded in {time.time() - t0:.1f} s", flush=True)
    ns = 0
    with out.open("a", encoding="utf-8") as fh:
        for s0 in range(0, len(todo), a.chunk):
            if time.time() - t0 > a.wall:
                print(f"{now()} wall limit; resume with the same command", flush=True)
                break
            part = todo[s0:s0 + a.chunk]
            res = Q.generate(m, [prompt(l["law"]) for l in part], a.n, T=a.T, top_p=a.top_p, max_new=a.max_new,
                             seed=a.seed * 100003 + s0, alphabet=DSL_CHARS, budget=a.budget)
            for l, outs in zip(part, res):
                fh.write(json.dumps({"id": l["id"], "law": l["law"], "tag": l.get("tag"),
                                     "samples": [o.split("\n")[0].strip() for o in outs], "time": now()}) + "\n")
                ns += len(outs)
            fh.flush()
    dt = time.time() - t0
    print(f"{now()} {ns} samples in {dt:.1f} s ({ns / max(dt, 1e-9):.1f} samples/s incl. load); "
          f"peak memory {torch.cuda.max_memory_allocated() / 2 ** 30:.1f} GB")


# ---------------------------------------------------------------------------------------------------------- check
def _check_task(item):
    from protected.phase5.terms5 import dual, parse_law, show_law
    from protected.phase6 import clausedsl6 as D
    from p8 import serendip10 as S10
    from p8 import variants as V
    from p9.wcheck import wcheck
    lid, law_text, tag, samples = item
    c0 = time.process_time()
    L0 = parse_law(law_text)
    orient = {"law": L0, "dual": dual(L0)}
    cnt = collections.Counter(samples)
    rec = {"id": lid, "law": law_text, "tag": tag, "n": len(samples), "distinct_strings": len(cnt), "parsed": 0,
           "distinct_programs": 0, "accepted": [], "checked": 0}
    from protected.phase5.terms5 import law_key
    from p9.conserv import reading
    from p9.vsearch import share_clause
    masks, shared = {}, {}
    for o, L in orient.items():
        if D.x_ok(L):
            masks[o] = {S10.canon_program(V.text(L, [V.base_clause(L, m)])) for m in V.all_masks(L)}
            shared[o] = set()
            for m in V.all_masks(L):
                c, ch = share_clause(V.base_clause(L, m))
                if ch:
                    shared[o].add(S10.canon_program(V.text(L, [c])))
    seen = set()
    for tx, mult in cnt.most_common():
        parsed_any = False
        for o, L in orient.items():
            if not D.x_ok(L):
                continue
            try:
                prog = D.parse_program(tx, D.nvars(L))
            except Exception:                                # noqa: BLE001
                continue
            if not prog:
                continue
            parsed_any = True
            text = D.show_program(prog, D.nvars(L))
            key = (o, text)
            if key in seen:
                continue
            seen.add(key)
            rec["checked"] += 1
            try:
                ok, info, cert = wcheck(L, prog, **WCFG)
            except RecursionError:
                ok = False
            if ok:
                canon = S10.canon_program(text)
                if canon in masks.get(o, ()):
                    cls = "mask of the law"
                elif canon in shared.get(o, ()):
                    cls = "shared mask of the law"
                elif len(prog) > 1:
                    cls = "more than one clause"
                else:
                    rd = reading(S10.parse_clauses(text)[0])
                    if rd is None:
                        cls = "one clause, conditional"
                    elif law_key(rd) == law_key(L):
                        cls = "one clause, reads as the law, other form"
                    else:
                        cls = "one clause, reads as another law"
                acc = {"orientation": o, "program": text, "clauses": len(prog), "multiplicity": mult, "class": cls,
                       "canon": canon}
                try:
                    T = S10.Trees()
                    model = S10.Model(T, S10.Prog(text), deadline=time.process_time() + 5)
                    pool, _ = S10.build_pool(model, random.Random("pool:" + text))
                    e = S10.test_law(model, L, pool, random.Random("law:" + text))
                    acc["evaluator"] = [e["verdict"], e["tested"], e["unknown"]]
                    if e["verdict"] == "reject":
                        acc["alarm"] = {"env": e.get("env"), "value": e.get("value")}
                except Exception as e:                       # noqa: BLE001
                    acc["evaluator"] = ["error", repr(e)[:60], 0]
                rec["accepted"].append(acc)
        rec["parsed"] += mult if parsed_any else 0
    rec["distinct_programs"] = len({t for _, t in seen})
    rec["secs"] = round(time.process_time() - c0, 2)
    return rec


def cmd_check(a):
    from p9 import pool9
    src = LAB / a.samples
    rows = rj(src)
    head = rows[0] if rows and rows[0].get("header") else {}
    rows = [r for r in rows if "id" in r]
    out = src.with_name(src.stem.replace("samples_", "checked_") + ".jsonl")
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "samples": a.samples, "samples_sha256": sha(src),
                                 "sampling": head, "wcheck_settings": WCFG,
                                 "sha256": {f: sha(LAB / f) for f in ("p9/lora9.py", "p9/wcheck.py")}}) + "\n")
    todo = [(r["id"], r["law"], r.get("tag"), r["samples"]) for r in rows if r["id"] not in done]
    print(f"{now()} checking: {len(rows)} laws sampled, {len(done)} done, {len(todo)} to do", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item[0], "law": item[1], "tag": item[2], "n": len(item[3]), "accepted": [], **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    d, k, st = pool9.run(_check_task, todo, workers=a.workers, wall=a.wall, per_task=a.per_task, on_result=on_result)
    fh.close()
    print(f"{now()} this call: {d} laws checked, {k} killed, {'wall limit' if st else 'complete'}, {time.time() - t0:.1f} s")
    a.checked = str(out.relative_to(LAB))
    cmd_table(a)


def cmd_table(a):
    f = getattr(a, "checked", None) or a.samples.replace("samples_", "checked_")
    rows = rj(LAB / f)
    head = rows[0] if rows and rows[0].get("header") else {}
    rows = [r for r in rows if "id" in r]
    sm = head.get("sampling", {})
    print(f"file {f}: model {sm.get('model')}, adapter {str(sm.get('adapter_sha256'))[:12]} (base only: "
          f"{sm.get('base_model_only')}), n {sm.get('n')}, T {sm.get('T')}, top_p {sm.get('top_p')}, seed {sm.get('seed')}, "
          f"laws checked {len(rows)}")
    tab = collections.defaultdict(lambda: collections.Counter())
    for r in rows:
        t = tab[r.get("tag") or "-"]
        t["laws"] += 1
        t["samples"] += r.get("n", 0)
        t["parsed"] += r.get("parsed", 0)
        t["distinct"] += r.get("distinct_programs", 0)
        t["checked"] += r.get("checked", 0)
        t["killed"] += 1 if (r.get("killed") or r.get("crashed")) else 0
        cls = {x["class"] for x in r["accepted"]}
        t["laws accepted"] += 1 if cls else 0
        t["laws: only non-mask"] += 1 if cls and "mask of the law" not in cls else 0
        for c in cls:
            t["laws: " + c] += 1
        for x in r["accepted"]:
            t["programs: " + x["class"]] += 1
        t["programs accepted"] += len(r["accepted"])
        t["alarms"] += sum(1 for x in r["accepted"] if x.get("alarm"))
    for tag in sorted(tab):
        t = tab[tag]
        print(f"[{tag}]")
        for c in sorted(t, key=lambda z: (z.startswith("programs"), z.startswith("laws:"), z)):
            print(f"    {c:58} {t[c]}")


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.lora9")
    ap.add_argument("cmd", choices=["rows", "train", "sample", "check", "table"])
    ap.add_argument("--name", default="devA")
    ap.add_argument("--model", default="Qwen3-8B")
    ap.add_argument("--steps", type=int, default=300)
    ap.add_argument("--rank", type=int, default=32)
    ap.add_argument("--batch", type=int, default=16)
    ap.add_argument("--micro", type=int, default=16)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--seed-adapter", dest="seed_adapter", type=int, default=0)
    ap.add_argument("--base", action="store_true", help="sample from the base model without the adapter (control)")
    ap.add_argument("--laws", default="")
    ap.add_argument("--tag", default="t")
    ap.add_argument("--n", type=int, default=64)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--top-p", dest="top_p", type=float, default=0.95)
    ap.add_argument("--max-new", dest="max_new", type=int, default=200)
    ap.add_argument("--budget", type=int, default=600_000)
    ap.add_argument("--chunk", type=int, default=24)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--samples", default="")
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--wall", type=float, default=280.0)
    ap.add_argument("--per-task", dest="per_task", type=float, default=60.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()

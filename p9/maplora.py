"""p9.maplora: the LoRA as a proposer of MAPS for the finite-collapse provers (premise selection).

What the experiments of 2026-12-01 showed: a real prover with THREE finiteness axioms proves 97 of 103 development
laws, with 165 axioms only 51 at the same time; the certified prover's own search for injective maps spends up to
half its budget screening candidates in a fixed order.  WHICH maps to look at first is a choice, and a wrong choice
only costs time.  That is a proposer's job in the sense of the lab's design: the adapter names maps; the symbolic
side proves each one injective (sub-derivation, both checkers) or drops it; nothing the adapter says is trusted.

Rows (rule A3): maps that occur IN CHECKED CERTIFICATES: for a law proved by p9.qp4 / p9.qp5 with both checkers
accepting, the maps of its inj lines, in the certificate's order; the oriented law is the prompt.  A proof without an
inj line gives the target "-".  15 % of the classes (the hash of p9.lora9) are held out.
Arms of the evaluation, at equal prover time (p9.qp4 with a tight budget, so that order matters):
  fixed    the built-in order (x*x, x*y, y*x, the law's subterms, three-leaf terms)
  lora     the adapter's most frequent maps first, then the built-in order
  random   as many random maps of the same menu first, then the built-in order            (control at equal count)
  oracle   the maps of the law's own checked certificate first (upper bound; held-out laws with a certificate)

  python -m p9.maplora rows   --name m1 --from runs9/qprover/hard_v4.jsonl,runs9/qprover/dev_v4.jsonl
  python -m p9.maplora train  --name m1 [--steps 200]
  python -m p9.maplora sample --name m1 [--n 32]
  python -m p9.maplora eval   --name m1 --arm lora --secs 4 --out runs9/maplora/m1/eval_lora.jsonl
  python -m p9.maplora table  --name m1
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import random
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs9" / "maplora"
CHARS = set("()* xyzwuv;-")


def rj(p):
    p = Path(p)
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()] if p.exists() else []


def prompt(law_text):
    return ("Maps of x that are one-to-one in every model of the magma law (they prove that its finite models have one element).\n"
            f"Law: {law_text}\nMaps:")


def parse_maps(text):
    """'x*x ; (y*x)*x' -> [term in the form of p9.satmod with x = 0]; unreadable items are dropped."""
    from protected.phase5.terms5 import parse_law
    from p9 import satmod as S
    out = []
    for part in text.split(";"):
        part = part.strip()
        if not part or part == "-":
            continue
        try:
            x, t = parse_law("x = " + part)
        except Exception:                                    # noqa: BLE001
            continue
        if isinstance(t, int) or x not in S.tvars(S.from_magma(t)):
            continue
        u = S.from_magma(t)
        ren = {x: 0}
        for w in sorted(S.tvars(u) - {x}):
            ren[w] = len(ren)
        u = S.subst(u, ren)
        if u not in out and S.size(u) <= 25:
            out.append(u)
    return out


def cmd_rows(a):
    from protected.phase5.terms5 import class_key, dual, parse_law, show_law
    from p9.lora9 import held_out
    o5 = json.loads((LAB / "runs9/order5/laws_finite_open.json").read_text())["laws"]
    forbidden = {str(class_key(parse_law(l["law"]))) for l in o5}
    rows, seen = [], set()
    for fn in a.source.split(","):
        for r in rj(LAB / fn):
            if r.get("status") != "PROVED" or not r.get("ok") or not r.get("folded") or r.get("expect"):
                continue
            L = parse_law(r["law"])
            k = str(class_key(L))
            if k in forbidden:
                continue
            Lo = L if r["orientation"] == "law" else dual(L)
            maps = list(r["folded"].get("inverses", {}).values())
            key = (show_law(Lo), tuple(maps))
            if key in seen:
                continue
            seen.add(key)
            rows.append({"prompt": prompt(show_law(Lo)), "target": " ; ".join(maps) if maps else "-", "law": show_law(Lo), "id": r["id"],
                         "law_as_written": r["law"], "orientation": r["orientation"], "class_key": k, "held_out": held_out(k), "src": fn,
                         "n_maps": len(maps)})
    rng = random.Random(0)
    rng.shuffle(rows)
    with_maps = [r for r in rows if r["n_maps"]]
    without = [r for r in rows if not r["n_maps"]][: max(1, len(with_maps) // 2)]       # "-" rows: at most a third
    keep = with_maps + without
    rng.shuffle(keep)
    od = OUT / a.name
    od.mkdir(parents=True, exist_ok=True)
    train = [r for r in keep if not r["held_out"]]
    test = [r for r in rows if r["held_out"]]
    (od / "rows_train.json").write_text(json.dumps(train))
    (od / "rows_heldout.json").write_text(json.dumps(test))
    info = {"written": time.strftime("%Y-%m-%d %H:%M:%S"), "sources": a.source, "rows_all": len(rows), "train": len(train),
            "train_with_maps": sum(1 for r in train if r["n_maps"]), "held_out_laws": len(test),
            "held_out_with_maps": sum(1 for r in test if r["n_maps"]),
            "most_common_targets": collections.Counter(r["target"] for r in train).most_common(8),
            "sha256": {f: hashlib.sha256((od / f).read_bytes()).hexdigest() for f in ("rows_train.json", "rows_heldout.json")}}
    (od / "rows_info.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info, indent=1))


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
    info = Q.train_lora([{"prompt": r["prompt"], "target": r["target"]} for r in rows], ad, name=a.model, r=32, steps=a.steps, batch=16,
                        micro=16, seed=a.seed, log=log)
    (ad / "train_meta.json").write_text(json.dumps({"finished": time.strftime("%Y-%m-%d %H:%M:%S"), "steps": a.steps, "rows": len(rows),
                                                    "seconds": round(time.time() - t0, 1), "info": info,
                                                    "adapter_sha256": hashlib.sha256((ad / "lora.pt").read_bytes()).hexdigest()}, indent=1))
    print("adapter", ad.relative_to(LAB), "seconds", round(time.time() - t0, 1))


def cmd_sample(a):
    from src import qwen5 as Q
    od = OUT / a.name
    ad = od / f"{a.model}_s{a.seed}"
    laws = json.loads((LAB / a.laws).read_text()) if a.laws else json.loads((od / "rows_heldout.json").read_text())
    out = od / f"samples_{a.tag}.jsonl"
    done = {r["key"] for r in rj(out)}
    m = Q.load(a.model, str(ad))
    items = []
    for l in laws:                                           # both orientations: the prover tries both
        from protected.phase5.terms5 import dual, parse_law, show_law
        txt = l.get("law_as_written") or l["law"]
        L = parse_law(txt)
        for o, Lo in (("law", L), ("dual", dual(L))):
            key = f"{l['id']}|{o}"
            if key not in done and not any(it["key"] == key for it in items):
                items.append({"key": key, "id": l["id"], "law": txt, "orientation": o, "oriented": show_law(Lo)})
    t0 = time.time()
    with out.open("a") as fh:
        for s0 in range(0, len(items), 48):
            if time.time() - t0 > a.wall:
                print("wall limit; resume with the same command")
                break
            part = items[s0:s0 + 48]
            res = Q.generate(m, [prompt(it["oriented"]) for it in part], a.n, T=a.T, top_p=0.95, max_new=60, seed=a.seed * 1009 + s0,
                             alphabet=CHARS, budget=600_000)
            for it, outs in zip(part, res):
                cnt = collections.Counter(o.split("\n")[0].strip() for o in outs)
                fh.write(json.dumps({**it, "samples": cnt.most_common()}) + "\n")
            fh.flush()
    print(f"sampled {len(items)} oriented laws in {time.time() - t0:.0f} s")


def proposals(od, tag, k):
    """{(id, orientation): [maps]} : the k most frequent maps over the samples (a sample may hold several)."""
    out = {}
    for r in rj(od / f"samples_{tag}.jsonl"):
        score = collections.Counter()
        for text, mult in r["samples"]:
            for u in parse_maps(text):
                score[u] += mult
        out[(r["id"], r["orientation"])] = [u for u, _ in score.most_common(k)]
    return out


_G = {}


def _task(it):
    from p8 import fintheory as F
    from p9 import qp4
    from p9 import qprover as Q
    c0 = time.process_time()
    law = F.parse(it["law"])
    rec = {"id": it["id"], "law": it["law"], "arm": _G["arm"]}
    best = None
    for orient, L in (("law", law), ("dual", F.dual_law(law))):
        per = _G["secs"] / 2
        t0 = time.process_time()
        first = [(u, 0) for u in it.get("first", {}).get(orient, [])]
        maps, stats = qp4.discover(L, 6, budget=per * 0.5, first=first)
        p = qp4.ProverInj(L, maps, secs=max(per - (time.process_time() - t0), 0.5))
        res = p.run()
        if res["status"] == "PROVED":
            fd = p.folded(res["final"])
            res2 = {"status": "PROVED", "orientation": orient, "folded": fd}
            ck = qp4.checked(res2, it["law"])
            rec.update(status="PROVED", ok=ck["ok"], orientation=orient, maps=[Q.show(m["t"]) for m in maps],
                       used=list(fd.get("inverses", {}).values()), first_given=len(first))
            break
        best = best or res["status"]
    else:
        rec.update(status=best)
    rec["cpu"] = round(time.process_time() - c0, 2)
    return rec


def cmd_eval(a):
    from p9 import pool9
    from p9 import injx, satmod as S
    from protected.phase5.terms5 import dual, parse_law
    od = OUT / a.name
    held = json.loads((od / "rows_heldout.json").read_text())
    laws = {}
    for r in held:
        laws.setdefault(r["id"], {"id": r["id"], "law": r["law_as_written"], "cert": {}})
        laws[r["id"]]["cert"][r["orientation"]] = parse_maps(r["target"])
    if a.laws:
        extra = json.loads((LAB / a.laws).read_text())
        extra = extra["laws"] if isinstance(extra, dict) else extra
        laws = {l["id"]: {"id": l["id"], "law": l["law"], "cert": {}} for l in extra}
    prop = proposals(od, a.tag, a.k) if a.arm in ("lora", "random") else {}
    items = []
    for i, l in sorted(laws.items()):
        first = {}
        L = parse_law(l["law"])
        for o, Lo in (("law", L), ("dual", dual(L))):
            if a.arm == "lora":
                first[o] = prop.get((i, o), [])
            elif a.arm == "random":
                rng = random.Random(f"{i}|{o}|{a.seed}")
                pool = [u for u, _ in injx.menu(S.from_magma(Lo[1]), 3)]
                first[o] = rng.sample(pool, min(len(pool), len(prop.get((i, o), [])) or a.k))
            elif a.arm == "oracle":
                first[o] = l["cert"].get(o, [])
        items.append({"id": i, "law": l["law"], "first": first})
    _G.update(arm=a.arm, secs=a.secs)
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    done = {r["id"] for r in rj(out)}
    todo = [it for it in items if it["id"] not in done]
    fh = out.open("a")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "law": item["law"], "arm": a.arm, "status": "KILLED"}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.secs * 2 + 60, on_result=on_result, mem_gb=3.0)
    fh.close()
    rows = rj(out)
    print(f"arm {a.arm}: laws {len(rows)} of {len(items)} | proved, both checkers accept {sum(1 for r in rows if r.get('status') == 'PROVED' and r.get('ok'))} "
          f"| cpu of proved median {sorted([r['cpu'] for r in rows if r.get('status') == 'PROVED'] or [0])[len([r for r in rows if r.get('status') == 'PROVED']) // 2]}")


def cmd_table(a):
    od = OUT / a.name
    for f in sorted(od.glob("eval_*.jsonl")):
        rows = rj(f)
        pr = [r for r in rows if r.get("status") == "PROVED" and r.get("ok")]
        print(f"{f.name:34} laws {len(rows):4d} | proved {len(pr):4d} | total cpu {sum(r.get('cpu', 0) for r in rows):8.0f} s")


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.maplora")
    ap.add_argument("cmd", choices=["rows", "train", "sample", "eval", "table"])
    ap.add_argument("--name", default="m1")
    ap.add_argument("--from", dest="source", default="runs9/qprover/hard_v4.jsonl,runs9/qprover/dev_v4.jsonl")
    ap.add_argument("--model", default="Qwen3-8B")
    ap.add_argument("--steps", type=int, default=200)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--laws", default="")
    ap.add_argument("--tag", default="held")
    ap.add_argument("--n", type=int, default=32)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--k", type=int, default=3)
    ap.add_argument("--arm", default="fixed")
    ap.add_argument("--secs", type=float, default=4.0)
    ap.add_argument("--out", default="")
    ap.add_argument("--workers", type=int, default=10)
    ap.add_argument("--wall", type=float, default=275.0)
    a = ap.parse_args(argv)
    if a.cmd == "eval" and not a.out:
        a.out = f"runs9/maplora/{a.name}/eval_{a.arm}_s{a.secs:g}.jsonl"
    sys.setrecursionlimit(20000)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()

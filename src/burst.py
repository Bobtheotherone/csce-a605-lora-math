"""Burst runner (search split only):   python -m src.burst bursts/specs/<id>.json

Spec fields: id, track (R|F|T), family, hypothesis, parent (chain predecessor id, its adapter is the init),
  train (overrides of src.train.DEFAULTS, or null for eval-only), eval {sets: ["R:B","T","F:B",...], n: {set: cap}},
  prompt / hybrid / fde_prompt (scoring switches).
Writes bursts/results/<id>.json (metrics, per-set paired-bootstrap gains vs the incumbent of the same set,
timings, burst-bar decision) and runs/<id>/spec.json (scorer spec; gate-ready when trained on fold AB)."""
from __future__ import annotations

import hashlib
import json
import sys
import time
from pathlib import Path

import numpy as np
import torch

from protected import metric
from protected.data import load_fde, load_repair
from . import evaluate as E
from . import lm

LAB = Path(__file__).resolve().parents[1]
STATE = LAB / "state.json"


def eval_set(name: str, cap: int | None = None):
    """'R:A' / 'R:B' repair search folds, 'T' transfer search, 'F:A' / 'F:B' FDE search folds."""
    if name.startswith("R2:"):
        from protected.data2 import load_repair2
        items, kind = load_repair2("search", name[3:]), "repair"
    elif name.startswith("T2"):
        from protected.data2 import load_repair2
        items, kind = load_repair2("t-search"), "repair"            # held-out families: evaluation only
        if ":" in name:
            items = [t for t in items if t["family"] == name.split(":")[1]]
    elif name.startswith("R:"):
        items, kind = load_repair("search", name[2:]), "repair"
    elif name == "T":
        items, kind = load_repair("t-search"), "repair"
    elif name.startswith("F:"):
        items, kind = load_fde("search", name[2:]), "fde"
    else:
        raise ValueError(name)
    if cap and len(items) > cap:
        items = sorted(items, key=lambda t: hashlib.sha256(("cap|" + t["id"]).encode()).hexdigest())[:cap]
    return items, kind


def score_items(model, tok, items, kind, spec):
    if kind == "repair":
        s = E.spec_repair_scores(model, tok, items, spec)
        m, loss = E.repair_metrics(items, s)
    else:
        s = E.fde_probs(model, tok, items, spec.get("fde_prompt"))
        m, loss = E.fde_metrics(items, s)
    return m, loss


def incumbent_losses(track_state: dict, set_name: str, items, kind, cap, train_fold=None):
    """per-item losses of the incumbent on a free eval set (cached by incumbent id + set + fold + cap).
    per_fold[X] is the incumbent version for EVALUATION fold X (i.e. trained on the other fold).  For sets without a
    fold (transfer sets T, T2) the matched version is the one trained on the candidate's own training fold
    (erratum 2026-11-08 04:06: before, fold-less sets always used the fold-A-trained version)."""
    inc = track_state["incumbent"]
    explicit = ":" in set_name and set_name.split(":")[1] in ("A", "B")
    if explicit:
        fold = set_name.split(":")[1]
    else:
        fold = "A" if train_fold == "B" else "B"
    spec = inc["per_fold"].get(fold, inc["per_fold"]["B"]) if "per_fold" in inc else inc["spec"]
    tag = "" if (explicit or fold == "B") else "@A"
    cp = LAB / "cache" / "inc" / f"{inc['id']}__{set_name.replace(':', '')}{tag}__{cap}.json"
    if cp.exists():
        d = json.loads(cp.read_text())
        return np.array([d[t["id"]] for t in items]), inc["id"]
    if spec.get("type", "lm") == "lm":
        model, tok = lm.load(spec.get("model", "Qwen3-0.6B"), spec.get("adapter"), merge=spec.get("merge", True),
                             base_adapter=spec.get("base_adapter"))
        _, loss = score_items(model, tok, items, kind, spec)
        del model
        torch.cuda.empty_cache()
    else:
        s = E.score_for_gate(spec, items, kind)
        _, loss = (E.repair_metrics(items, s) if kind == "repair" else E.fde_metrics(items, s))
    cp.parent.mkdir(parents=True, exist_ok=True)
    cp.write_text(json.dumps({t["id"]: float(x) for t, x in zip(items, loss)}))
    return loss, inc["id"]


def run(spec_path: str) -> dict:
    t_start = time.time()
    spec = json.loads(Path(spec_path).read_text(encoding="utf-8-sig"))
    st = json.loads(STATE.read_text())
    bid = spec["id"]
    rdir = LAB / "runs" / bid
    rdir.mkdir(parents=True, exist_ok=True)
    res = {"id": bid, "track": spec["track"], "family": spec["family"], "hypothesis": spec.get("hypothesis"),
           "parent": spec.get("parent"), "started": time.strftime("%Y-%m-%d %H:%M:%S")}
    model = tok = None
    adapter = spec.get("adapter")
    if spec.get("train") is not None:
        from .train import train
        tc = dict(spec["train"])
        if spec.get("parent"):
            tc["init_adapter"] = str(LAB / "runs" / spec["parent"] / "adapter")
        if "prompt" not in tc and spec.get("prompt"):
            tc["prompt"] = spec["prompt"]
        out = train(tc, str(rdir))
        model, tok = out["model"], out["tok"]
        if spec.get("merge", True):
            model = model.merge_and_unload()
        model.eval()
        torch.cuda.empty_cache()
        res["train"] = out["info"]
        res["train_cfg"] = {k: v for k, v in out["cfg"].items() if k != "targets"}
        adapter = str(rdir / "adapter")
    t_eval = time.time()
    scorer_spec = {"id": bid, "type": "lm", "model": spec.get("model", "Qwen3-0.6B"), "adapter": adapter,
                   "merge": spec.get("merge", True), "dtype": (spec.get("train") or {}).get("dtype", "bf16"),
                   "base_adapter": (spec.get("train") or {}).get("base_adapter") or spec.get("base_adapter"),
                   "prompt": spec.get("prompt"), "hybrid": spec.get("hybrid"), "fde_prompt": spec.get("fde_prompt"),
                   "trained_on": (spec.get("train") or {}).get("fold", "A") if spec.get("train") is not None else None}
    if spec.get("count_mix"):
        scorer_spec["count_mix"] = spec["count_mix"]
    if spec.get("type") and spec["type"] != "lm":
        scorer_spec = {"id": bid, **{k: v for k, v in spec.items()
                                     if k in ("type", "seed", "alpha", "fit_folds", "hybrid", "key_set", "reg", "k",
                                              "memory", "fit_source")}}
    if model is None and scorer_spec.get("type", "lm") == "lm":
        model, tok = lm.load(scorer_spec["model"], adapter, merge=scorer_spec["merge"],
                             base_adapter=scorer_spec.get("base_adapter"))
    res["eval"] = {}
    track_state = st["tracks"][spec["track"]]
    for set_name in spec.get("eval", {}).get("sets", ["R:B"]):
        cap = spec.get("eval", {}).get("n", {}).get(set_name)
        items, kind = eval_set(set_name, cap)
        if scorer_spec.get("type", "lm") == "lm":
            m, loss = score_items(model, tok, items, kind, spec)
        else:
            s = E.score_for_gate(scorer_spec, items, kind)
            m, loss = (E.repair_metrics(items, s) if kind == "repair" else E.fde_metrics(items, s))
        (rdir / f"loss_{set_name.replace(':', '')}.json").write_text(
            json.dumps({t["id"]: float(x) for t, x in zip(items, loss)}))
        tr_for_set = st["tracks"]["F" if kind == "fde" else "R2" if set_name.startswith("R2") else
                                  "T2" if set_name.startswith("T2") else ("T" if set_name == "T" else "R")]
        if model is not None:
            pass
        base, inc_id = incumbent_losses(tr_for_set, set_name, items, kind, cap,
                                        train_fold=(spec.get("train") or {}).get("fold"))
        clusters = [t.get("cluster", t["id"]) for t in items]
        m["vs_incumbent"] = {"incumbent": inc_id, **metric.cluster_paired_bootstrap(base, loss, clusters, 2000, 0)}
        res["eval"][set_name] = m
    res["eval_s"] = round(time.time() - t_eval, 2)
    res["total_s"] = round(time.time() - t_start, 2)
    res["compute_s"] = round((res.get("train", {}).get("train_s") or 0) + res["eval_s"], 2)
    res["peak_mem_gb"] = round(torch.cuda.max_memory_allocated() / 1e9, 2) if torch.cuda.is_available() else None
    # burst bar on the track's primary set
    bar = track_state["burst_bar"]
    prim = spec.get("eval", {}).get("primary") or track_state["primary_set"]
    if prim in res["eval"]:
        v = res["eval"][prim]["vs_incumbent"]
        res["burst_bar"] = {"set": prim, "gain": v["gain"], "frac_pos": v["frac_pos"],
                            "pass": bool(v["gain"] >= bar["gain"] and v["frac_pos"] >= bar["frac_pos"])}
    (rdir / "spec.json").write_text(json.dumps(scorer_spec, indent=1))
    out_path = LAB / "bursts" / "results" / f"{bid}.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(res, indent=1))
    return res


def summary(res: dict) -> str:
    parts = [f"{res['id']} [{res['track']}/{res['family']}] compute {res['compute_s']}s"]
    for k, m in res.get("eval", {}).items():
        if "MLR" in m:
            parts.append(f"{k}: MLR {m['MLR']:.3f} p@1 {m['p@1']:.3f} gain {m['vs_incumbent']['gain']:+.3f} "
                         f"(P>0 {m['vs_incumbent']['frac_pos']:.2f})")
        else:
            parts.append(f"{k}: acc {m['acc']:.3f} gain {m['vs_incumbent']['gain']:+.3f} "
                         f"(P>0 {m['vs_incumbent']['frac_pos']:.2f})")
    if "burst_bar" in res:
        parts.append("BAR " + ("PASS" if res["burst_bar"]["pass"] else "fail"))
    return " | ".join(parts)


if __name__ == "__main__":
    r = run(sys.argv[1])
    print(summary(r))

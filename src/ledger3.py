"""Paraconsistent evidence ledger (paper D5.4-T5.6) over candidate laws, with promotion ONLY by certificate.

Sources of evidence: the base model and each adapter of a routed bank, asked one yes/no question per (class, law):
    "Structures: <class description>.\nClaim: in every <class>, <law>.\nIs the claim true? Answer:"
score = logit(" yes") - logit(" no") at the last prompt position (one forward pass; right padding + gather).
Per source: support if score > theta, refute if score < -theta, else no evidence.  FDE label of a law (Belnap-Dunn):
T (support only), F (refute only), B (both: contradictory evidence), N (neither).
Ledger rule: a law enters the certified set iff the frozen checker certifies it (debt discharged by a certificate);
labels only order the verification queue.  Compared with two classical aggregators on the same evidence:
  any-support   accept iff some source supports (no certificate) -> unsound under contradictory evidence;
  majority      accept iff more sources support than refute.
    python -m src.ledger3 <bank spec.json> <runs3/<id>/search-dir> [--theta 1.0]
Writes runs3/analysis/ledger_<bank id>.json."""
from __future__ import annotations

import argparse
import collections
import json
import sys
from pathlib import Path

import numpy as np
import torch

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3.algebra3 import DESCRIPTION  # noqa: E402

from src.discover3 import NAME, _load_llm  # noqa: E402


def question(cls, law):
    return f"Structures: {DESCRIPTION[cls]}.\nClaim: in every {NAME[cls]}, {law}.\nIs the claim true? Answer:"


@torch.no_grad()
def yes_no_scores(model, tok, prompts, batch=32):
    yes = tok.encode(" yes", add_special_tokens=False)[0]
    no = tok.encode(" no", add_special_tokens=False)[0]
    tok.padding_side = "right"
    out = []
    for i in range(0, len(prompts), batch):
        enc = tok(prompts[i:i + batch], return_tensors="pt", padding=True).to("cuda")
        logits = model(**enc).logits
        last = enc["attention_mask"].sum(1) - 1
        lg = logits[torch.arange(len(last)), last].float()
        out.append((lg[:, yes] - lg[:, no]).cpu().numpy())
    tok.padding_side = "left"
    return np.concatenate(out)


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("bank_spec")
    ap.add_argument("run_dir")
    ap.add_argument("--theta", type=float, default=1.0)
    ap.add_argument("--max-laws", type=int, default=1500)
    ap.add_argument("--standardize", action="store_true",
                    help="evidence relative to each source's median and spread (z-scores) instead of absolute logits")
    a = ap.parse_args(argv)
    spec = json.loads(Path(a.bank_spec).read_text(encoding="utf-8-sig"))
    recs = {}
    for f in Path(a.run_dir).glob("certified_*.json"):
        recs.update(json.loads(f.read_text()))
    # balanced sample of statuses (all certified / not novel / trivial; invalid subsampled)
    rng = np.random.default_rng(0)
    keys = sorted(recs)
    inval = [k for k in keys if recs[k]["status"] == "invalid"]
    other = [k for k in keys if recs[k]["status"] != "invalid"]
    take = other + list(rng.choice(inval, size=min(len(inval), max(0, a.max_laws - len(other))), replace=False))
    model, tok, _ = _load_llm(spec)
    prompts = [question(k.split("||")[0], k.split("||")[1]) for k in take]
    sources = {}
    with model.disable_adapter():
        sources["base"] = yes_no_scores(model, tok, prompts)
    for name in sorted(spec["bank"]["adapters"]):
        model.set_adapter(name)
        sources[name] = yes_no_scores(model, tok, prompts)
    S = np.stack([sources[n] for n in sorted(sources)], 1)
    np.savez_compressed(LAB / "runs3" / "analysis" / f"ledger_scores_{spec['id']}.npz", S=S, keys=np.array(take),
                        sources=np.array(sorted(sources)))
    if a.standardize:                                        # per-source evidence relative to the source's own scale
        S = (S - np.median(S, 0, keepdims=True)) / (S.std(0, keepdims=True) + 1e-9)
    sup, ref = S > a.theta, S < -a.theta
    label = np.where(sup.any(1) & ~ref.any(1), "T", np.where(ref.any(1) & ~sup.any(1), "F",
                     np.where(sup.any(1) & ref.any(1), "B", "N")))
    truth_valid = np.array([recs[k]["valid"]["valid"] for k in take])
    certified = np.array([recs[k]["status"] == "certified" for k in take])
    res = {"n_laws": len(take), "theta": a.theta, "sources": sorted(sources),
           "label_counts": dict(collections.Counter(label.tolist())), "by_label": {}}
    for lab in "TFBN":
        m = label == lab
        res["by_label"][lab] = {"n": int(m.sum()), "frac_valid": float(truth_valid[m].mean()) if m.any() else None,
                                "n_certified": int(certified[m].sum())}
    anysup = sup.any(1)
    major = sup.sum(1) > ref.sum(1)
    res["ledger_fde"] = {"accepted": int(certified.sum()), "accepted_invalid": 0,
                         "rule": "certified set = checker certificates only"}
    res["classical_any_support"] = {"accepted": int(anysup.sum()), "accepted_invalid": int((anysup & ~truth_valid).sum()),
                                    "accepted_with_contradictory_evidence": int((anysup & ref.any(1)).sum())}
    res["classical_majority"] = {"accepted": int(major.sum()), "accepted_invalid": int((major & ~truth_valid).sum())}
    order = np.argsort(-S.mean(1))
    res["verification_order_mean_score"] = {"valid_in_first_10pct": float(truth_valid[order[:max(1, len(order) // 10)]].mean()),
                                           "valid_overall": float(truth_valid.mean())}
    res["standardize"] = bool(a.standardize)
    out = LAB / "runs3" / "analysis" / f"ledger_{spec['id']}{'_z' if a.standardize else ''}.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(res, indent=1))
    print(json.dumps(res, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())

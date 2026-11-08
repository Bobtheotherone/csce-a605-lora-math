"""Pre-registered descriptive metric 'surprise' (PHASE3_PLAN §3; not a criterion) for every certified (i)-(iv) law
found on the search split:
  stat   -log10 of the law's frequency among N samples of the statistical generator C-stat (prompts of the law's class)
  llm    mean token log-likelihood (nats/token) and total log-likelihood of the law's text under the UNTRAINED base
         model, given the observation prompt of its first finder task (--llm; needs the GPU)
    python -m tools.surprise3 [--n 200000] [--llm]     -> runs3/analysis/surprise.json"""
from __future__ import annotations

import collections
import json
import math
import sys
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3.tasks3 import load_held3, public_view  # noqa: E402

from src.discover3 import _stat, prompt  # noqa: E402


def laws():
    recs = {}
    for f in list((LAB / "runs3").glob("*/search-*/certified_*.json")) + list((LAB / "runs3").glob("*/burst-*/certified_*.json")):
        for k, r in json.loads(f.read_text()).items():
            if r.get("status") == "certified" and not r.get("cross_domain"):
                recs.setdefault(k, r)
    return recs


def main(argv):
    n = int(argv[argv.index("--n") + 1]) if "--n" in argv else 200000
    recs = laws()
    W = {t["id"]: public_view(t) for t in load_held3("W-search")}
    by_class = collections.defaultdict(list)
    for t in W.values():
        by_class[t["class"]].append(t)
    out = {}
    freq = {}
    for c, ts in by_class.items():
        k = max(1, n // len(ts))
        props = _stat({"seed": 12345}, ts, k)
        cnt = collections.Counter(p["text"] for p in props)
        freq[c] = (cnt, len(props))
    for key, r in recs.items():
        c, s = key.split("||")
        cnt, tot = freq[c]
        f = cnt.get(s, 0)
        out[key] = {"stat_count": f, "stat_samples": tot,
                    "stat_surprise_log10": (round(-math.log10(f / tot), 2) if f else f">{round(math.log10(tot), 2)}")}
    if "--llm" in argv:
        import torch
        from transformers import AutoModelForCausalLM, AutoTokenizer
        path = Path(r"C:\Users\dimen\mdtools\models") / "Qwen3-0.6B"
        tok = AutoTokenizer.from_pretrained(path)
        model = AutoModelForCausalLM.from_pretrained(path, dtype=torch.bfloat16).cuda().eval()
        for key, r in recs.items():
            tid = r["provenance"]["task_id"]
            t = W.get(tid)
            if t is None:
                continue
            p = prompt(t, "observe")
            a = tok.encode(p, add_special_tokens=False)
            b = tok.encode(" " + key.split("||")[1] + "\n", add_special_tokens=False)
            x = torch.tensor([a + b], device="cuda")
            with torch.no_grad():
                lg = model(input_ids=x).logits[0, len(a) - 1:-1].float()
            lp = torch.log_softmax(lg, -1).gather(-1, torch.tensor(b, device="cuda")[:, None]).squeeze(-1)
            out[key]["llm_logp_total"] = round(float(lp.sum()), 2)
            out[key]["llm_logp_per_token"] = round(float(lp.mean()), 3)
    p = LAB / "runs3" / "analysis" / "surprise.json"
    p.write_text(json.dumps(out, indent=1))
    zero = sum(1 for v in out.values() if v["stat_count"] == 0)
    print(json.dumps({"laws": len(out), "never_sampled_by_stat": zero}, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

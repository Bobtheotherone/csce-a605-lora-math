"""Phase 6: clause-program LoRA (Qwen3-8B by default) trained ONLY on certified programs of non-open laws
(runs6/sft/clause_rows.json from tools.clausedata6), prompt p6clause-v1 with 3 in-context examples from the same
archive (Table 20.1 laws).  The firewall is re-asserted: no row's law is an open, calibration or Table-20.2/20.3 law.
python -m tools.train6c --model Qwen3-8B --steps 300 --out artifacts/phase6/L2c-8B
"""
import argparse
import hashlib
import json
import random
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import parse_law, class_key
from src.clausearm6 import prompt_clause
from src.qwen5 import train_lora


def shots_from(rows):
    t20 = [r for r in rows if r["src"] == "table20.1"]
    t20.sort(key=lambda r: (len(r["program"]), r["law"]))
    out, laws = [], set()
    for r in t20:
        if r["law"] not in laws:
            out.append([r["law"], r["program"]])
            laws.add(r["law"])
        if len(out) == 3:
            break
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", default="Qwen3-8B")
    ap.add_argument("--steps", type=int, default=300)
    ap.add_argument("--micro", type=int, default=2)
    ap.add_argument("--out", default="artifacts/phase6/L2c-8B")
    a = ap.parse_args()
    data = Path("runs6/sft/clause_rows.json")
    rows = json.loads(data.read_text())
    patch = Path("runs6/sft/clause_rows_patch.json")       # certified multi-clause programs (non-open laws)
    if patch.exists():
        rows += json.loads(patch.read_text())
    bad = {class_key(parse_law(s)) for k, s in record5.all_order5_listed().items() if k not in record5.KNOWN_AUSTIN_10}
    for r in rows:
        assert class_key(parse_law(r["law"])) not in bad, "open/calibration law in clause training data"
    shots = shots_from(rows)
    Path("specs6").mkdir(exist_ok=True)
    Path("specs6/clause_shots.json").write_text(json.dumps(shots, indent=1))
    shot_laws = {s[0] for s in shots}
    rng = random.Random(0)
    by_law = {}
    for r in rows:
        if r["law"] not in shot_laws:
            by_law.setdefault(r["law"], []).append(r["program"])
    ex = []
    for law, progs in by_law.items():           # at most 3 programs per law (keeps laws balanced)
        rng.shuffle(progs)
        for p in progs[:3]:
            ex.append({"prompt": prompt_clause(law, shots), "target": p})
    info = train_lora(ex, Path(a.out), a.model, r=32, steps=a.steps, lr=2e-4, batch=16, micro=a.micro, seed=0)
    info["data_sha256"] = hashlib.sha256(data.read_bytes()).hexdigest()
    if patch.exists():
        info["patch_sha256"] = hashlib.sha256(patch.read_bytes()).hexdigest()
    info["n_laws"] = len(by_law)
    info["n_rows"] = len(ex)
    Path(a.out, "train_info.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info))


if __name__ == "__main__":
    main()

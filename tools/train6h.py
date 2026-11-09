"""Phase 6: Qwen3-8B LoRA for the hint channel, trained on the SAME certified phase-5 SFT rows as the 4B L2
(runs5/sft/sft5.json: train-split laws only, no open or calibration law; re-asserted here), same prompt p5v1 + shots.
python -m tools.train6h --steps 300 --out artifacts/phase6/L2h-8B
"""
import argparse
import hashlib
import json
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import parse_law, class_key
from src.discover5 import prompt5
from src.qwen5 import train_lora


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--steps", type=int, default=300)
    ap.add_argument("--r", type=int, default=32)
    ap.add_argument("--micro", type=int, default=2)
    ap.add_argument("--out", default="artifacts/phase6/L2h-8B")
    a = ap.parse_args()
    data = Path("runs5/sft/sft5.json")
    rows = json.loads(data.read_text())
    bad = {class_key(parse_law(s)) for s in record5.all_order5_listed().values()}
    for r in rows:
        assert class_key(parse_law(r["law"])) not in bad and class_key(parse_law(r["hint"])) not in bad
    shots = [tuple(x) for x in json.loads(Path("specs5/shots.json").read_text())]
    shot_laws = {s[0] for s in shots}
    ex = [{"prompt": prompt5(r["law"], "p5v1", shots), "target": r["hint"]} for r in rows if r["law"] not in shot_laws]
    info = train_lora(ex, Path(a.out), "Qwen3-8B", r=a.r, steps=a.steps, lr=2e-4, batch=16, micro=a.micro, seed=0)
    info["data_sha256"] = hashlib.sha256(data.read_bytes()).hexdigest()
    Path(a.out, "train_info.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info))


if __name__ == "__main__":
    main()

"""Phase 5 training of the learned arms on the certified SFT rows (runs5/sft/sft5.json; train split only).

python -m tools.train5 --which L2 --steps 300      (Qwen3-4B LoRA r 32, prompt p5v1 with the frozen archive shots)
python -m tools.train5 --which L1 --steps 3000     (from-scratch character transformer)
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

DATA = Path("runs5/sft/sft5.json")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--which", required=True, choices=["L1", "L2"])
    ap.add_argument("--steps", type=int, default=300)
    ap.add_argument("--shots", default="specs5/shots.json")
    a = ap.parse_args()
    sha = hashlib.sha256(DATA.read_bytes()).hexdigest()
    rows = json.loads(DATA.read_text())
    if a.which == "L1":
        from src import tiny5
        info = tiny5.train(DATA, Path("artifacts/phase5/L1-tiny"), steps=a.steps)
    else:
        from src.qwen5 import train_lora           # pure-PyTorch (transformers/peft blocked since 02:25)
        from src.discover5 import prompt5
        shots = [tuple(x) for x in json.loads(Path(a.shots).read_text())]
        shot_laws = {s[0] for s in shots}
        ex = [{"prompt": prompt5(r["law"], "p5v1", shots), "target": r["hint"]} for r in rows
              if r["law"] not in shot_laws]
        info = train_lora(ex, Path("artifacts/phase5/L2-r32"), "Qwen3-4B", r=32, steps=a.steps, lr=2e-4, batch=16,
                          micro=4, seed=0)
    info["data_sha256"] = sha
    Path(f"runs5/sft/train_info_{a.which}.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info))


if __name__ == "__main__":
    main()

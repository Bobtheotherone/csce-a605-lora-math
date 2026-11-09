"""Download Qwen3-8B (approved by the user 2026-11-09 09:06: huggingface.co/Qwen/Qwen3-8B, ~16.4 GB, Apache-2.0).
Weights and tokenizer data only (no repository code is executed).  Target: C:/Users/dimen/mdtools/models/Qwen3-8B."""
import json
import time
from pathlib import Path

from huggingface_hub import snapshot_download

DEST = Path(r"C:\Users\dimen\mdtools\models\Qwen3-8B")
t0 = time.time()
path = snapshot_download(repo_id="Qwen/Qwen3-8B", local_dir=str(DEST),
                         allow_patterns=["*.json", "*.safetensors", "merges.txt", "vocab.json", "LICENSE", "README.md"])
files = {p.name: p.stat().st_size for p in DEST.iterdir() if p.is_file()}
print(json.dumps({"path": path, "seconds": round(time.time() - t0), "total_gb": round(sum(files.values()) / 1e9, 2),
                  "files": files}, indent=1))

"""Phase 7, Stage 0: sanitised extract of the ALPS corpus (github.com/EricX22/ALPS, MIT), standard library only.
Run with the isolated interpreter, the corpus path as an argument (downloaded files are untrusted data):
  python -I tools/alps_extract.py external/ALPS runs7s0/alps_sanitized.json
Copies ONLY: law text, class id, representative flag (proven-Austin laws) and law text + tier (evaluation pool).
The fields model_witness, witness, cert, cert_id, baseline_resolution and gold are never read into the output, so
no known-answer construction reaches the agent, a prompt or a training row (firewall)."""
import hashlib
import json
import sys
from pathlib import Path

root, out = Path(sys.argv[1]), Path(sys.argv[2])


def rows(name):
    return [json.loads(l) for l in (root / "corpus" / name).read_text(encoding="utf-8").splitlines() if l.strip()]


austin = [{"law": r["law"], "class_id": int(r["class_id"]), "rep": bool(r["class_representative"])} for r in rows("austin_laws.jsonl")]
pool = [{"law": r["law"], "tier": r["tier"]} for r in rows("evaluation_pool.jsonl")]
res = {"source": "github.com/EricX22/ALPS", "corpus_sha256": {n: hashlib.sha256((root / "corpus" / n).read_bytes()).hexdigest()
                                                              for n in ("austin_laws.jsonl", "evaluation_pool.jsonl")},
       "austin": austin, "pool": pool}
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text(json.dumps(res, indent=0))
print(len(austin), "proven-Austin laws in", len({a["class_id"] for a in austin}), "classes;", len(pool), "pool laws",
      {t: sum(1 for p in pool if p["tier"] == t) for t in sorted({p["tier"] for p in pool})})
print("law text samples:", [a["law"].encode("ascii", "backslashreplace").decode() for a in austin[:3]])

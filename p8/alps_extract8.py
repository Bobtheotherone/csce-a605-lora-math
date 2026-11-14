"""Phase 8: sanitised extract of ALPS's status table (github.com/EricX22/ALPS, MIT), standard library only.
Run with the isolated interpreter (downloaded files are untrusted data):
  python -I p8/alps_extract8.py external/ALPS runs8/alps_status.json
Copies ONLY the law text and the public status label of each screened law (TRIVIAL, HAS_FINITE_MODEL, AUSTIN_PROVEN,
NO_FINITE_MODEL, SATISFIABLE_ONLY, OPEN).  No witness, certificate, proof chain, baseline resolution or gold field is
read into the output (INVARIANTS A4)."""
import hashlib
import json
import sys
from pathlib import Path

root, out = Path(sys.argv[1]), Path(sys.argv[2])
name = "final_status.jsonl"
rows = []
for line in (root / "corpus" / name).read_text(encoding="utf-8").splitlines():
    if line.strip():
        r = json.loads(line)
        rows.append({"law": r["law"], "status": r["status"]})
res = {"source": "github.com/EricX22/ALPS", "file": name,
       "sha256": hashlib.sha256((root / "corpus" / name).read_bytes()).hexdigest(), "rows": rows}
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text(json.dumps(res, indent=0))
tally = {}
for r in rows:
    tally[r["status"]] = tally.get(r["status"], 0) + 1
print(len(rows), "screened laws;", dict(sorted(tally.items())))

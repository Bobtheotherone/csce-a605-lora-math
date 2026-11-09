"""Write the LLM / tiny arm specs.  Shots (3 in-context examples, identical for every LLM arm) come only from the
system's own archive: the first certified (law, hint) pairs of the train-split harvest by law key with pairwise
different hints (hint rows only, no rule rows)."""
from __future__ import annotations

import json
from pathlib import Path


def main():
    rows = [r for r in json.loads(Path("runs5/sft/sft5.json").read_text()) if r["src"] == "hint"]
    rows.sort(key=lambda r: (r["law"], r["hint"]))
    shots, hints = [], set()
    for r in rows:
        if r["hint"] not in hints:
            shots.append([r["law"], r["hint"]])
            hints.add(r["hint"])
        if len(shots) == 3:
            break
    Path("specs5/shots.json").write_text(json.dumps(shots, indent=1))
    base = {"type": "llm", "model": "Qwen3-4B", "precision": "fp16", "temperature": 0.9, "top_p": 0.95,
            "max_new_tokens": 48, "oversample": 2, "seed": 0, "prompt_version": "p5v1", "shots": shots,
            "grammar_mask": True, "token_budget": 40000}
    Path("specs5/L0.json").write_text(json.dumps({"id": "L0", **base, "adapter": None}, indent=1))
    Path("specs5/L2.json").write_text(json.dumps({"id": "L2", **base, "adapter": "artifacts/phase5/L2-r32"}, indent=1))
    Path("specs5/L1.json").write_text(json.dumps({"id": "L1", "type": "tiny", "path": "artifacts/phase5/L1-tiny",
                                                  "oversample": 2, "temperature": 1.0, "seed": 0}, indent=1))
    print(json.dumps(shots, indent=1))


if __name__ == "__main__":
    main()

"""Phase 6 Stage A set-up: the 42 duality-class representatives of the 84 open laws as a target pool, and arm specs.
The representative is the first-listed member of each dual pair in record5 (the record lists pairs consecutively)."""
from __future__ import annotations

import json
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import parse_law, show_law, class_key


def main():
    rows, seen = [], set()
    items = list(record5.open_96().items()) + [(k, v) for k, v in record5.UNKNOWN_FINITE_24.items()
                                               if k not in record5.TT_INFINITE_KNOWN]
    for k, s in items:
        law = parse_law(s)
        ck = class_key(law)
        if ck in seen:
            continue
        seen.add(ck)
        rows.append({"key": ck, "law": show_law(law), "etp": k, "order": 5, "split": "target", "status": "TARGET"})
    Path("runs6/pools").mkdir(parents=True, exist_ok=True)
    Path("runs6/pools/olaws42.json").write_text(json.dumps({"laws": rows}, indent=1))
    shots = json.loads(Path("specs5/shots.json").read_text())
    base = {"type": "llm", "model": "Qwen3-4B", "precision": "fp16", "temperature": 1.0, "top_p": 0.95,
            "max_new_tokens": 48, "oversample": 4, "seed": 6, "prompt_version": "p5v1", "shots": shots,
            "grammar_mask": True, "token_budget": 40000}
    Path("specs6").mkdir(exist_ok=True)
    Path("specs6/A_L2.json").write_text(json.dumps({"id": "A_L2", **base, "adapter": "artifacts/phase5/L2-r32"}, indent=1))
    Path("specs6/A_L0.json").write_text(json.dumps({"id": "A_L0", **base, "adapter": None}, indent=1))
    Path("specs6/A_S1.json").write_text(json.dumps({"id": "A_S1", "type": "enum", "max_order": 4, "max_vars": 3}, indent=1))
    Path("specs6/A_S0.json").write_text(json.dumps({"id": "A_S0", "type": "random", "max_order": 4, "salt": "S0-6A"},
                                                   indent=1))
    print(len(rows), "target classes;", sum(1 for r in rows if r["etp"] in record5.CANDIDATE_96), "from Table 20.2")


if __name__ == "__main__":
    main()

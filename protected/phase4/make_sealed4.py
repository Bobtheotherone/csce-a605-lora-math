"""PROTECTED (phase 4), FOR THE HUMAN ONLY.  The agent never runs this file and never reads its output.

    python -m protected.phase4.make_sealed4 --out <directory outside the repo> --i-am-the-human

Materialises the phase-4 sealed target pool T-sealed (LOOP 300, AFF 100 targets) from the same seeded streams as
targets4 (laws whose key is target-eligible and hashes to T-sealed, with the same validity filters), plus a manifest.
Together with the phase-3 sealed work half (protected.phase3.make_sealed3, W_sealed3.json) a sealed phase-4 run is
`run4.run_system4(spec, W_sealed, {K: T_sealed[K]}, out_dir, "T-sealed")` for each system."""
from __future__ import annotations

import argparse
import hashlib
import json
import random
import sys
from pathlib import Path

from ..phase3 import laws3 as L
from ..phase3.tasks3 import pool_keys
from .targets4 import CLASSES4, DRAWS_PER_WORKER, WORKERS, pool_of4, reserved

SEALED_QUOTA = {"LOOP": 300, "AFF": 100}


def _sealed(cls: str) -> list:
    from ..phase3.run3 import checker
    ck = checker()
    pk = pool_keys()
    out, seen = [], set()
    for w in range(WORKERS):
        rng = random.Random(f"targets4|{cls}|{w}")
        for _ in range(DRAWS_PER_WORKER[cls]):
            kind = "EQ" if rng.random() < 0.5 else "IMP"
            size = rng.randint(4, 6) if kind == "EQ" else rng.randint(3, 6)
            law = L.random_law(rng, kind, size)
            if law is None:
                continue
            key = L.show(law)
            if key in seen or key in pk or reserved(key) or pool_of4(key) != "T-sealed":
                continue
            seen.add(key)
            v = ck.valid(law, cls)
            if v["valid"] and v["nonvacuous"] and not v["reduces_to"] and ck.nontrivial(law)["nontrivial"]:
                out.append(key)
                if len(out) >= SEALED_QUOTA[cls]:
                    return out
    return out


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--i-am-the-human", action="store_true")
    a = ap.parse_args(argv)
    if not a.i_am_the_human:
        print("refusing: the sealed test is for the human only")
        return 2
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    man = {}
    for cls in CLASSES4:
        p = out / f"T_sealed4_{cls}.json"
        p.write_text(json.dumps(_sealed(cls)))
        man[p.name] = {"targets": len(json.loads(p.read_text())), "sha256": hashlib.sha256(p.read_bytes()).hexdigest()}
    (out / "MANIFEST4.json").write_text(json.dumps(man, indent=1))
    print(json.dumps(man, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())

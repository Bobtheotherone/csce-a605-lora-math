"""PROTECTED (phase 2), FOR THE HUMAN ONLY.  The agent never runs this file and never reads its output.

    python -m protected.make_sealed2 --out <directory outside the repo> --i-am-the-human

Writes the phase-2 sealed pools ('sealed' in-family, 't-sealed' held-out families) with labels plus a manifest."""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

from .data2 import _all2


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
    for name, pool in (("repair2_sealed.json", "sealed"), ("transfer2_sealed.json", "t-sealed")):
        p = out / name
        p.write_text(json.dumps([t for t in _all2() if t["pool"] == pool]))
        man[name] = {"sha256": hashlib.sha256(p.read_bytes()).hexdigest()}
    (out / "MANIFEST.json").write_text(json.dumps(man, indent=1))
    print(json.dumps(man, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())

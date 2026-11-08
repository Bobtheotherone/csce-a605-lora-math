"""PROTECTED, FOR THE HUMAN ONLY.  The agent never runs this file and never reads its output.

    python -m protected.make_sealed --out <directory outside the repo> --i-am-the-human

Writes the sealed pools (repair 'sealed', transfer 't-sealed', FDE 'sealed') with labels to <out>, plus a
SHA-256 manifest.  Evaluate a final candidate on them with the same protected metric (protected.metric).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

from . import fde
from .data import _fde_stream, _repair_all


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
    packs = {
        "repair_sealed.json": [t for t in _repair_all() if t["pool"] == "sealed"],
        "transfer_sealed.json": [t for t in _repair_all() if t["pool"] == "t-sealed"],
        "fde_sealed.json": [fde.label(dict(r)) for r in _fde_stream() if r["pool"] == "sealed"],
    }
    man = {}
    for name, items in packs.items():
        p = out / name
        p.write_text(json.dumps(items))
        man[name] = {"n": len(items), "sha256": hashlib.sha256(p.read_bytes()).hexdigest()}
    (out / "MANIFEST.json").write_text(json.dumps(man, indent=1))
    print(json.dumps(man, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())

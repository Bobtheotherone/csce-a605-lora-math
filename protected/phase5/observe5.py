"""Phase 5 observation set O and the automatic serendipity channel.

Every certified structure produced anywhere in phase 5 is checked here against every O-entry.  Hits are written to an
OBFUSCATED ledger (ledger5/o_hits.bin): the agent does not read it before the pre-registered opening point
(end of Stage 2, or the K1 stop), so no configuration is chosen by looking at O.  Opening = calling open_ledger()
with the stage token; every opening is to be logged in NOTEBOOK.md with a clock time.

O-entries (settlement predicates):
  V1a  62 open laws of ETP Table 20.2 (minus Trace-Tree's 32 and the ALPS pair): a certified NONTRIVIAL model
       (with ETP's finite triviality this makes the law Austin); a finite nontrivial model would contradict the record.
  V1b  22 laws of ETP Table 20.3 (minus E17260/E28740): certified nontrivial model (not equivalent to E2);
       a finite nontrivial model settles their open finite side.
  V1c  E17260/E28740: a finite nontrivial model (finite side open; infinite models already certified by Trace-Tree).
  V1d  E677 and not E255 in a finite magma (the last open ETP implication, finite case).
  V1e  E854 and not E10 in a finite magma with fewer than 11 elements (E10 reconstructed from the numbering).
"""
from __future__ import annotations

import base64
import hashlib
import json
import os
import zlib
from pathlib import Path

from . import record5
from .terms5 import parse_law
from .finite5 import holds
from .rewrite5 import Rewriter, ORDERS, RewriteLimit

LEDGER = Path(__file__).resolve().parent / "ledger5" / "o_hits.bin"
_STAGE_TOKEN = "phase5-open-O-ledger"


def o_laws():
    out = {}
    for k, s in record5.open_96().items():
        out[f"E{k}"] = ("V1a", parse_law(s))
    for k, s in record5.UNKNOWN_FINITE_24.items():
        tier = "V1c" if k in record5.TT_INFINITE_KNOWN else "V1b"
        out[f"E{k}"] = (tier, parse_law(s))
    return out


_O = None
_E677 = parse_law(record5.E677)
_E255 = parse_law(record5.E255)
_E854 = parse_law(record5.E854)
_E10 = parse_law(record5.E10_RECONSTRUCTED)


def _olaws():
    global _O
    if _O is None:
        _O = o_laws()
    return _O


def check_trs(rules, eqs, order: str):
    """O-entries whose law holds in the (certified, nontrivial) normal-form model of rules/eqs."""
    rw = Rewriter(rules, eqs, ORDERS[order])
    hits = []
    for name, (tier, law) in _olaws().items():
        if tier == "V1c":
            continue  # infinite models of E17260/E28740 are already known
        try:
            if rw.nf(law[0]) == rw.nf(law[1]):
                hits.append((name, tier, "nontrivial model (TRS normal forms)"))
        except (RewriteLimit, RecursionError):
            continue
    return hits


def check_table(table):
    hits = []
    n = len(table)
    if n < 2:
        return hits
    for name, (tier, law) in _olaws().items():
        if holds(law, table):
            hits.append((name, tier, f"finite nontrivial model, size {n}"))
    if holds(_E677, table) and not holds(_E255, table):
        hits.append(("E677=>E255", "V1d", f"finite counterexample, size {n}"))
    if n < 11 and holds(_E854, table) and not holds(_E10, table):
        hits.append(("E854!=>E10", "V1e", f"finite witness, size {n}"))
    return hits


def _key():
    return hashlib.sha256(_STAGE_TOKEN.encode()).digest()


def _xor(data: bytes) -> bytes:
    k = _key()
    stream = b"".join(hashlib.sha256(k + i.to_bytes(4, "big")).digest() for i in range(len(data) // 32 + 1))
    return bytes(a ^ b for a, b in zip(data, stream))


def seal(hits, provenance: dict):
    """Obfuscated ledger line for the hits (None if there are none).  Workers return sealed lines; only the parent
    process appends them (append_sealed), so lines never interleave."""
    if not hits:
        return None
    payload = json.dumps({"hits": hits, "prov": provenance}, sort_keys=True, default=str).encode()
    return (base64.b64encode(_xor(zlib.compress(payload))) + b"\n").decode()


def append_sealed(lines):
    lines = [x for x in lines if x]
    if not lines:
        return
    LEDGER.parent.mkdir(parents=True, exist_ok=True)
    with open(LEDGER, "ab") as f:
        f.write("".join(lines).encode())
        f.flush()
        os.fsync(f.fileno())


def record_hits(hits, provenance: dict):
    """Single-process convenience: seal and append at once."""
    append_sealed([seal(hits, provenance)])


def open_ledger(token: str):
    """Decode the ledger.  Only at the pre-registered opening point (log it in NOTEBOOK.md)."""
    if token != _STAGE_TOKEN:
        raise PermissionError("wrong stage token")
    if not LEDGER.exists():
        return []
    out = []
    for line in LEDGER.read_bytes().splitlines():
        if line.strip():
            try:
                out.append(json.loads(zlib.decompress(_xor(base64.b64decode(line)))))
            except Exception as e:  # a line damaged by concurrent appends (screening used worker-side appends)
                out.append({"corrupt": True, "error": repr(e)[:80]})
    return out

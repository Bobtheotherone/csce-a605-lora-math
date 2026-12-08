"""p8/fincollapse_inherit.py -- role A1 (swarm 2026-11-20): Lean certificates for the finite-side serendipity hits.

runs8/swarm/A1/l3_fincollapse.json (p8/fincollapse_l3.py) lists entries T of the frozen open list / ALPS-OPEN classes
such that a law L with a checker-accepted finite-collapse proof is a substitution instance of T (orientation 'law') or
of dual(T) (orientation 'dual').  Then every finite model of T is trivial:
  law:  L = T.s.  A finite M satisfying T satisfies every instance of T, so M satisfies L, so M is trivial.
  dual: L = dual(T).s, dual(T) = mirror(T).r (r a renaming).  If M satisfies T, the opposite magma M^op (a*'b = b*a)
        satisfies mirror(T), hence dual(T) and its instance L; M^op is trivial, and M has the same carrier.
Lean (one batch file, compiled with `lake env lean` under MDProofs): the certificate body of L (p8/fincollapse_lean.py,
namespace FC_<L>) and, per entry,
    theorem INH_<entry>.no_nontrivial_finite (M : Type) [Mul M] [Finite M] (h : <T>) : forall a b : M, a = b :=
      FC_<L>.no_nontrivial_finite M (fun <vars of L> => h <s(T vars)>)                                       (law)
      @FC_<L>.no_nontrivial_finite M (Mul.mk fun a b => b * a) inferInstance (fun <vars of L> => h <t(T vars)>)  (dual)
with t(v) = mirror(s(r(v))) (the hypothesis of L under the opposite product unfolds to T at t, definitionally).
One hit per entry (the first in the scan order); only entries that are not themselves proved directly.
    python -m p8.fincollapse_inherit [--limit N]   -> proofs/phase8/fincollapse/inherit/inherit_batch00.lean,
                                                      runs8/swarm/A1/lean_inherit.jsonl
"""
from __future__ import annotations

import argparse
import json
import re

from protected.phase5.terms5 import dual, parse_law, show_law
from p8 import fincollapse as F
from p8 import fincollapse_lean as LEAN
from p8 import fincollapse_prover as P

NAMES = LEAN.LAWVARS


def lean_term(t) -> str:
    if t.__class__ is int:
        return NAMES[t]
    return f"({lean_term(t[0])} * {lean_term(t[1])})"


def mirror(t):
    return t if t.__class__ is int else (mirror(t[1]), mirror(t[0]))


def inherit_args(T, L, orient: str):
    """argument terms (Lean text, in L's variable names) for h : T, in T's binder order, or None"""
    nT = len({0} | P.tvars(T[1]))
    if orient == "law":
        s: dict = {}
        if not (P.match(T[0], L[0], s) and P.match(T[1], L[1], s)):
            return None
        return [lean_term(s[j]) for j in range(nT)]
    D = dual(T)
    s = {}
    if not (P.match(D[0], L[0], s) and P.match(D[1], L[1], s)):
        return None
    r: dict = {}
    if not (P.match(0, D[0], r) and P.match(mirror(T[1]), D[1], r)):
        return None
    return [lean_term(mirror(P.subst(r[j], s))) for j in range(nT)]


def build(limit: int | None):
    l3 = json.loads((F.OUT / "l3_fincollapse.json").read_text(encoding="utf-8"))
    selfs = {h["entry"] for h in l3["hits"] if h["same_class"]}
    chosen = {}
    for h in l3["hits"]:
        if h["same_class"] or h["entry"] in selfs or h["entry"] in chosen:
            continue
        chosen[h["entry"]] = h
    items = list(chosen.values())
    if limit:
        items = items[:limit]
    sources = {}
    blocks = []
    rows = []
    for h in items:
        src = h["via_row"]
        if src not in sources:
            pr = json.loads((F.LAB / h["via_proof"]).read_text(encoding="utf-8"))
            sources[src] = (h["via_law"], pr["proof"], h["via_proof"])
            note = f"source law {src} ({h['via_file']}); proof file {h['via_proof']}"
            blocks.append(LEAN.certificate_body(h["via_law"], pr["proof"], src, note))
        T = parse_law(h["entry_law"])
        L = parse_law(h["via_law"])
        args = inherit_args(T, L, h["orientation"])
        if args is None:
            rows.append({"entry": h["entry"], "error": "no substitution found"})
            continue
        stmt, _ = LEAN.law_statement(show_law(T))
        nL = len({0} | P.tvars(L[1]))
        lam = f"fun {' '.join(NAMES[i] for i in range(nL))} => h {' '.join(args)}"
        src_ns = LEAN.ns_name(src)
        ns = f"INH_{h['entry']}"
        if h["orientation"] == "law":
            body = f"  {src_ns}.no_nontrivial_finite M ({lam})"
        else:
            body = f"  @{src_ns}.no_nontrivial_finite M (Mul.mk fun a b => b * a) inferInstance ({lam})"
        blocks.append(f"/-! Entry {h['entry']}: {show_law(T)}\nFinite collapse inherited from {src} ({h['via_law']}), "
                      f"orientation {h['orientation']}. -/\nnamespace {ns}\n\n"
                      f"theorem no_nontrivial_finite (M : Type) [Mul M] [Finite M]\n    (h : {stmt}) :\n"
                      f"    ∀ a b : M, a = b :=\n{body}\n\nend {ns}\n\n#print axioms {ns}.no_nontrivial_finite\n")
        rows.append({"entry": h["entry"], "entry_law": show_law(T), "via": src, "via_law": h["via_law"],
                     "orientation": h["orientation"], "ns": ns})
    out_dir = F.PROOFS / "inherit"
    out_dir.mkdir(parents=True, exist_ok=True)
    k = len(list(out_dir.glob("inherit_batch*.lean")))
    path = out_dir / f"inherit_batch{k:02d}.lean"
    text = LEAN.HEADER + "\n" + "\n".join(blocks)
    path.write_text(text, encoding="utf-8")
    res = LEAN.compile_lean(path, 1800)
    outp = res["full_out"]
    with (F.OUT / "lean_inherit.jsonl").open("a", encoding="utf-8") as fh:
        for r in rows:
            if "ns" in r:
                m = re.search(rf"'{r['ns']}\.no_nontrivial_finite' depends on axioms: \[([^\]]*)\]", outp)
                ax = sorted(a.strip() for a in m.group(1).split(",")) if m else None
                r["axioms"] = ax
                r["lean_ok"] = bool(res["ok"] and ax is not None and set(ax) <= {"propext", "Classical.choice", "Quot.sound"})
            r.update({"lean_file": str(path.relative_to(F.LAB)), "lean_sha256": res["sha256"], "file_exit": res["code"],
                      "file_ok": res["ok"], "secs": res["secs"], "at": F.now()})
            fh.write(json.dumps(r) + "\n")
    print(F.now(), "inherit batch", path.name, "entries", len(rows), "file ok", res["ok"], "exit", res["code"],
          "secs", res["secs"], flush=True)
    if not res["ok"]:
        print(res["out_tail"], flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=None)
    a = ap.parse_args()
    build(a.limit)

"""p8/fincollapse_parts.py -- role A1 (swarm 2026-11-20): A1 finite-collapse certificates as COLLAPSE PARTS for role G1's
assembler of complete Austin certificates (p8/austincert.py, form 'canonical').

A part = proofs/phase8/fincollapse/parts/<id>_collapse_a1.lean + a manifest .json beside it.  The .lean file holds the
A1 certificate (fin_inv lemma, namespace FC_<id>, as already kernel-accepted in a batch file) and a wrapper
    theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M), (∀ x y .. : M, x = <T with op>) →
        ∀ a b : M, a = b := by
      intro M _ op h
      letI : Mul M := ⟨op⟩
      exact FC_<id>.no_nontrivial_finite M h
(the hypothesis with op and the statement with the local Mul instance are definitionally equal).  Parts are written
only for laws whose A1 certificate was accepted (lean_tgt_*.jsonl, lean_ok).  `--check K` compiles the first K parts
as standalone files (the wrapper is the only new text); `--assemble ID --model <G1 model manifest>` runs G1's
assembler with output in proofs/phase8/fincollapse/austin/ and NO write to G1's registry (A1's own record:
runs8/swarm/A1/austin_full.jsonl).
    python -m p8.fincollapse_parts write
    python -m p8.fincollapse_parts check --k 2
    python -m p8.fincollapse_parts assemble --id H0165 --model proofs/phase8/austin/parts/H0165_model_clause.json
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from protected.phase5.terms5 import parse_law, show_law
from p8 import fincollapse as F
from p8 import fincollapse_lean as LEAN

PARTS = F.PROOFS / "parts"
NAMES = LEAN.LAWVARS


def op_term(t) -> str:
    if t.__class__ is int:
        return NAMES[t]
    return f"(op {op_term(t[0])} {op_term(t[1])})"


def part_text(rid: str, law_text: str, proof: dict, note: str) -> str:
    L = parse_law(law_text)
    n = len({0} | set(_vars(L[1])))
    stmt = f"∀ {' '.join(NAMES[i] for i in range(n))} : M, x = {op_term(L[1])}"
    head = LEAN.HEADER.replace("#print axioms FinCollapse.fin_inv\n", "")
    body = LEAN.certificate_body(show_law(L), proof, rid, note)
    wrap = (f"\ntheorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),\n    ({stmt}) → ∀ a b : M, a = b := by\n"
            f"  intro M _ op h\n  letI : Mul M := ⟨op⟩\n  exact {LEAN.ns_name(rid)}.no_nontrivial_finite M h\n")
    return head + "\n" + body + wrap


def _vars(t, acc=None):
    acc = [] if acc is None else acc
    if t.__class__ is int:
        if t not in acc:
            acc.append(t)
    else:
        _vars(t[0], acc)
        _vars(t[1], acc)
    return acc


def accepted() -> list:
    out = []
    for p in sorted(F.OUT.glob("lean_tgt_*.jsonl")):
        src = F.OUT / p.name.replace("lean_", "")
        rows = {json.loads(x)["id"]: json.loads(x) for x in src.read_text(encoding="utf-8").splitlines() if x.strip()}
        for x in p.read_text(encoding="utf-8").splitlines():
            if not x.strip():
                continue
            r = json.loads(x)
            if r.get("lean_ok"):
                out.append((r, rows[r["id"]]))
    return out


def write() -> int:
    PARTS.mkdir(parents=True, exist_ok=True)
    n = 0
    for lr, row in accepted():
        rid = row["id"]
        pr = json.loads((F.LAB / row["proof_file"]).read_text(encoding="utf-8"))["proof"]
        note = (f"Role A1 finite-collapse part; proof file {row['proof_file']} sha256 {row['proof_sha256']}; "
                f"kernel-accepted in {lr['lean_file']} sha256 {lr['lean_sha256']}")
        lf = PARTS / f"{rid}_collapse_a1.lean"
        lf.write_text(part_text(rid, row["law"], pr, note), encoding="utf-8", newline="\n")
        man = {"half": "collapse", "law": row["law"], "form": "canonical", "theorem": "finite_collapse",
               "file": str(lf.relative_to(F.LAB)).replace("\\", "/"),
               "producer": "role A1: p8/fincollapse.py v3p (unfailing completion + FININV), Lean by p8/fincollapse_lean.py"}
        lf.with_suffix(".json").write_text(json.dumps(man, indent=1), encoding="utf-8")
        n += 1
    return n


def check(k: int):
    files = sorted(PARTS.glob("*_collapse_a1.lean"))[:k]
    with (F.OUT / "parts_check.jsonl").open("a", encoding="utf-8") as fh:
        for lf in files:
            res = LEAN.compile_lean(lf, 900)
            row = {"part": str(lf.relative_to(F.LAB)), "ok": res["ok"], "exit": res["code"], "axioms": res["axioms"],
                   "sha256": res["sha256"], "secs": res["secs"], "at": F.now()}
            fh.write(json.dumps(row) + "\n")
            print(json.dumps(row), flush=True)
            if not res["ok"]:
                print(res["out_tail"], flush=True)


def assemble(rid: str, model: str):
    from p8 import austincert as AC
    man = json.loads((PARTS / f"{rid}_collapse_a1.json").read_text(encoding="utf-8"))
    mman = json.loads((F.LAB / model).read_text(encoding="utf-8"))
    if "file" not in mman:
        mman["file"] = str(Path(model).with_suffix(".lean"))
    out_dir = F.PROOFS / "austin"
    out_dir.mkdir(parents=True, exist_ok=True)
    tag = f"{rid}_A1"
    rec = AC.certify(man["law"], tag, mman, man, core=False,
                     meta={"target_id": rid, "note": "assembled by role A1 with G1's assembler; collapse half by A1"},
                     out_path=out_dir / f"{tag}.lean", timeout=1500, register=False)
    rec = {k: v for k, v in rec.items() if k != "output_head"} if rec.get("ok") else rec
    with (F.OUT / "austin_full.jsonl").open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
    print(json.dumps({k: rec.get(k) for k in ("tag", "law", "kind", "ok", "why", "axioms", "sha256", "file",
                                               "lean_seconds")}, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd")
    ap.add_argument("--k", type=int, default=2)
    ap.add_argument("--id")
    ap.add_argument("--model")
    a = ap.parse_args()
    if a.cmd == "write":
        print("parts written", write())
    elif a.cmd == "check":
        check(a.k)
    elif a.cmd == "assemble":
        assemble(a.id, a.model)

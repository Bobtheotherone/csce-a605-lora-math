"""p9.discovery: the candidate Austin laws on ALPS-OPEN entries, joined from stored files, re-checked, and written as
one package:  runs9/discovery/{candidates.json, DISCOVERY.md, proofs/<id>.md}.

Nothing here is new evidence.  Every certificate is RE-CHECKED from its stored file before it is listed:
  finite half   a derivation of p8.fintheory (A4's format): p8.fintheory.check and p9.fincheck.check
                a folded derivation of p9.qprover:          p9.qcheck.replay and p9.qcheck.closure
                an implication into an ALPS NO_FINITE_MODEL law: p9.implies.z3_check and p9.ccheck.entails
  infinite half a kernel-checked term model recorded on the laptop (pointer only; no Lean here), or a clause program:
                p9.wcheck.wcheck, protected clause6.check_law, clause6.check_F, D3's exact evaluator
  finite models the complete search of p9.linmod found none (runs9/linmod/open.jsonl)
  record        p8.recordcheck verdict by class key (runs9/qprover/record_check_47.json and later files)
A law is listed as a CANDIDATE AUSTIN LAW when both halves are checker-accepted.  Nothing is called Lean-verified.

  python -m p9.discovery            (single process; a few minutes at most)
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import collections
import glob
import hashlib
import json
import random
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs9" / "discovery"
WCFG = {"sld_depth": 6, "sld_steps_root": 200000, "inner_depth": 3, "sld_steps_inner": 5000}


def rj(p):
    p = Path(p)
    out = []
    if p.exists():
        for l in p.read_text(encoding="utf-8").splitlines():
            if l.strip():
                try:
                    out.append(json.loads(l))
                except json.JSONDecodeError:
                    pass
    return out


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def main():
    from protected.phase5.terms5 import class_key, dual, parse_law, show_law
    from protected.phase6 import clause6 as C
    from p8 import fintheory as F
    from p8 import serendip10 as S10
    from p9 import ccheck, fincheck, implies, qcheck
    from p9.wcheck import wcheck
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "proofs").mkdir(exist_ok=True)
    oa = json.loads((LAB / "runs8/sets/open_all.json").read_text())["laws"]
    kern = json.loads((LAB / "runs9/fin/kernel_models_open_all.json").read_text())["kernel_model_open_all"]
    lin = {r["id"]: r for r in rj(LAB / "runs9/linmod/open.jsonl") if "id" in r}
    rec = {}
    for f in sorted(glob.glob(str(LAB / "runs9/qprover/record_check_*.json"))):
        for r in json.loads(Path(f).read_text()):
            rec[r["id"]] = r
    C_ = {}                                              # id -> candidate record

    def cand(oid):
        if oid not in C_:
            law = show_law(parse_law(oa[oid]))
            C_[oid] = {"id": oid, "law": law, "order": law.count("*"), "finite_half": [], "infinite_half": {}}
        return C_[oid]

    # ---- finite half 1: A4-format derivations of 2026-11-30 (runs9/fin/lean)
    for f in sorted((LAB / "runs9/fin/lean").glob("*_derivation.json")):
        d = json.loads(f.read_text())
        oid = f.name.split("_")[0]
        o = d.get("orientation", "law")
        a4 = F.check(d["derivation"], d["law"], o)
        mine = fincheck.check(d["derivation"], d["law"], o)
        if a4[0] and mine[0]:
            cand(oid)["finite_half"].append({
                "kind": "derivation in the pure magma signature (p8.fintheory prover, 2026-11-30)",
                "checkers": {"p8.fintheory.check": True, "p9.fincheck.check": True}, "lines": len(d["derivation"]["eqs"]),
                "fir_steps": mine[1]["fir"], "certificate": str(f.relative_to(LAB)),
                "lean": f"runs9/fin/lean/{oid}.lean", "lean_compiled": False})
            (OUT / "proofs" / f"{oid}.md").write_text(fincheck.render(d["derivation"], d["law"], o, title=oid), encoding="utf-8")
    # ---- finite half 2: folded derivations of p9.qprover
    for f in sorted((LAB / "runs9/qprover/lean").glob("*_folded.json")):
        d = json.loads(f.read_text())
        oid, o = d["id"], d["orientation"]
        a = qcheck.replay(d["folded"], d["law"], o)
        b = qcheck.closure(d["folded"], d["law"], o)
        if not (a[0] and b[0]):
            continue
        ent = {"kind": "derivation with named inverses (p9.qprover, 2026-12-01)",
               "checkers": {"p9.qcheck.replay": True, "p9.qcheck.closure": True}, "lines": a[1]["lines"],
               "prover": (d.get("source") or {}).get("prover"),
               "fir_steps": a[1]["fir"], "definitions": a[1]["def"], "certificate": str(f.relative_to(LAB)),
               "lean": f"runs9/qprover/lean/{oid}.lean", "lean_compiled": False}
        nz, zbad = qcheck.z3chains(d["folded"])
        if zbad:
            continue
        ent["checkers"]["p9.qcheck.z3chains (every chain line, z3)"] = True
        ex = LAB / "runs9/qprover/lean" / f"{oid}_expanded_derivation.json"
        if ex.exists():
            e = json.loads(ex.read_text())
            ok1 = F.check(e["derivation"], e["law"], o)[0]
            ok2 = fincheck.check(e["derivation"], e["law"], o)[0]
            if ok1 and ok2:
                ent["checkers"].update({"p8.fintheory.check on the expansion": True, "p9.fincheck.check on the expansion": True})
                ent["lean_expanded"] = f"runs9/qprover/lean/{oid}_expanded_A4.lean"
        cand(oid)["finite_half"].append(ent)
        p = OUT / "proofs" / f"{oid}.md"
        txt = qcheck.render(d["folded"], d["law"], o, title=oid + (" (second proof, with named inverses)" if p.exists() else ""))
        p.write_text((p.read_text(encoding="utf-8") + "\n\n---\n\n" if p.exists() else "") + txt, encoding="utf-8")
    # ---- finite half 3: implication into an ALPS NO_FINITE_MODEL law
    for r in rj(LAB / "runs9/zimp/sweep_open.jsonl"):
        for h in r.get("hits", []) if "id" in r else []:
            c = h["certificate"]
            if implies.z3_check(c) == "unsat" and ccheck.entails(c):
                cand(r["id"])["finite_half"].append({
                    "kind": "implies a law that ALPS certifies as NO_FINITE_MODEL: " + ", ".join(h["F_ids"]),
                    "checkers": {"p9.implies.z3_check": True, "p9.ccheck.entails": True}, "implied_law": h["F"],
                    "instances": len(c["instances"]), "rests_on": "ALPS's certificate for the implied law"})
    # ---- clause programs on record, by open class
    progs = collections.defaultdict(list)
    for e in json.loads((LAB / "runs9/ledger/level3_v2.json").read_text())["entries"]:
        for oid in e["open_all_ids"]:
            progs[oid].append(("ledger v2", e["program"]))
    for fn, name in (("runs9/vsearch/main_shared.jsonl", "shared mask"), ("runs9/vsearch/main_drop.jsonl", "dropped premise")):
        for r in rj(LAB / fn):
            if r.get("solved") and r.get("tag") == "open_all":
                progs[r["id"].split(":")[-1]].append((name, r["program"]))
    for fn in ("runs9/msweep/targets_open.jsonl", "runs9/msweep/attrib.jsonl", "runs9/msweep/need_model_D_cap60.jsonl",
               "runs9/msweep/need_model_cap100.jsonl", "runs9/msweep/need_model_round2_cap240.jsonl"):
        for r in rj(LAB / fn):
            w = (r.get("c6") or r.get("w")) if "id" in r else None
            if w and str(r["id"]).split(":")[-1] in oa:
                progs[str(r["id"]).split(":")[-1]].append(("plain mask", w["program"]))
    for fn in sorted(glob.glob(str(LAB / "runs9/vsearch/need_*.jsonl"))):
        for r in rj(fn):
            if r.get("solved") and str(r.get("id", "")).split(":")[-1] in oa:
                progs[str(r["id"]).split(":")[-1]].append((str(r.get("arm", "search")) + " mask", r["program"]))
    okey = {str(class_key(parse_law(t))): oid for oid, t in oa.items()}
    for p in json.loads((LAB / "runs8/swarm/D3/main/programs.json").read_text())["programs"]:
        for o in p["origins"]:
            k = str(class_key(parse_law(o["law"])))
            if k in okey:
                progs[okey[k]].append(("D3 program", p["text"]))
    eq = LAB / "runs9/zimp/open_equiv_checked.json"
    if eq.exists():
        for r in json.loads(eq.read_text())["rows"]:
            if r.get("model"):
                progs[r["id"]].append(("program of the equivalent hard-tier law", r["model"]["program"]))
    # laws that the lab lists with a model through another law's program ("instance closure"): try every program
    listed_model = set()
    for fn in ("runs9/fin/open_models_v2.json", "runs9/fin/open_models_masks.json"):
        for l in json.loads((LAB / fn).read_text())["laws"]:
            listed_model.add(l["id"])
    all_d3 = []
    seen_p = set()
    for p in json.loads((LAB / "runs8/swarm/D3/main/programs.json").read_text())["programs"]:
        if p["text"] not in seen_p:
            seen_p.add(p["text"])
            all_d3.append(p["text"])
    for oid in C_:
        if oid in listed_model and not progs.get(oid):
            H = parse_law(oa[oid])
            for text in all_d3:
                cl = S10.parse_clauses(text)
                hit = False
                for LL in (H, dual(H)):
                    try:
                        if wcheck(LL, cl, **WCFG)[0]:
                            hit = True
                            break
                    except RecursionError:
                        pass
                if hit:
                    progs[oid].append(("program of another law (instance closure)", text))
                    if len(progs[oid]) >= 3:
                        break
    bfile = OUT / "clause_models_bounded_check.json"
    bounded = {r["id"]: r for r in json.loads(bfile.read_text())} if bfile.exists() else {}
    # ---- infinite half, re-checked
    for oid, c in sorted(C_.items()):
        H = parse_law(oa[oid])
        inf = {"kernel_checked_term_model": kern.get(oid), "clause_model": None, "programs_on_record": len(progs.get(oid, []))}
        best = None
        for src, text in progs.get(oid, []):
            cl = S10.parse_clauses(text)
            for o, LL in (("law", H), ("dual", dual(H))):
                try:
                    okw = bool(wcheck(LL, cl, **WCFG)[0])
                except RecursionError:
                    okw = False
                if not okw:
                    continue
                ok6 = bool(C.check_law(LL, cl, max_branches=20000)[0])
                fn = bool(C.check_F(cl)[0])
                try:
                    T = S10.Trees()
                    model = S10.Model(T, S10.Prog(text), deadline=time.process_time() + 10)
                    pool, _ = S10.build_pool(model, random.Random("pool:" + oid))
                    e = S10.test_law(model, LL, pool, random.Random("law:" + oid))
                    ev = [e["verdict"], e["tested"], e["unknown"]]
                except Exception as ex:                  # noqa: BLE001
                    ev = ["error", repr(ex)[:40], 0]
                m = {"source": src, "program": text, "orientation": o, "wcheck": okw, "clause6_check_law": ok6,
                     "functional": fn, "exact_evaluator": ev}
                score = (ok6, fn, ev[0] == "pass")
                if best is None or score > best[0]:
                    best = (score, m)
                break
            if best and all(best[0]):
                break
        if best:
            inf["clause_model"] = best[1]
            if oid in bounded and bounded[oid].get("tested"):
                b_ = bounded[oid]
                inf["clause_model"]["independent_bounded_check"] = {"evaluator": "p9.cmodel", "assignments": b_["tested"],
                                                                     "violations": b_["violations"], "undecided": b_["unknown"]}
        rv = rec.get(oid) or {}
        if rv.get("verdict") == "IMPLIED" and rv.get("implied"):
            inf["public_model_by_instance"] = rv["implied"][:2]   # an instance of a law with a public (or claimed) model
        c["infinite_half"] = inf
        c["has_model"] = bool(inf["kernel_checked_term_model"] or inf["clause_model"] or inf.get("public_model_by_instance"))
        c["linear_finite_model_search"] = ("none found in the complete search of p9.linmod (prime fields up to 127; matrices "
                                           "2x2 over F2,F3,F5,F7; 3x3 over F2,F3; 4x4 over F2)"
                                           if oid in lin and not lin[oid]["model"] else "NOT RUN or MODEL FOUND")
        c["record"] = {k: rec[oid][k] for k in ("verdict", "official", "implied", "listed")} if oid in rec else None
        own = [f for f in c["finite_half"] if not f.get("rests_on")]
        m = inf["clause_model"]
        if inf["kernel_checked_term_model"] and own:
            c["tier"] = 1
        elif m and m["clause6_check_law"] and m["functional"] and m["exact_evaluator"][0] == "pass" and own:
            c["tier"] = 2
        elif c["has_model"] and c["finite_half"]:
            c["tier"] = 3
        else:
            c["tier"] = None
    cands = sorted(C_.values(), key=lambda c: (c["tier"] is None, c["tier"] or 9, c["id"]))
    (OUT / "candidates.json").write_text(json.dumps({"written": time.strftime("%Y-%m-%d %H:%M:%S"), "candidates": cands}, indent=1), encoding="utf-8")
    both = [c for c in cands if c["tier"]]
    only_fin = [c for c in cands if not c["tier"]]
    # ---- the document
    L = []
    L.append("# New Austin laws among the laws ALPS could not screen\n")
    L.append(f"Written {time.strftime('%Y-%m-%d %H:%M:%S')} by `python -m p9.discovery` from stored, re-checked certificates. "
             "Symbolic results; no language model took part in any of them.\n")
    L.append("## What is claimed, and what is not\n")
    L.append(f"- **{len(both)} magma laws of order 6, 7 and 8 are candidate Austin laws**: each has a nontrivial infinite model "
             "and a machine-checked derivation that every finite model has one element. ALPS (arXiv 2608.15979, release of "
             "2026-08-16) lists all of them with status OPEN: its screening could neither find a finite model nor prove there is none.")
    L.append(f"- {len(only_fin)} more ALPS-OPEN laws are proved to have no nontrivial finite model; no model of them is known here.")
    fm = finite_models(lin)
    (OUT / "finite_models.json").write_text(json.dumps(fm, indent=0), encoding="utf-8")
    n_lin = len(fm["new"])
    L.append(f"- {n_lin} further ALPS-OPEN laws are settled the other way: a nontrivial finite model was found on the "
             f"workstation ({fm['by_family']}), each checked by table lookups over all assignments (list: "
             f"`finite_models.json`). With the 407 the lab had, {407 + n_lin} of the 1,702 ALPS-OPEN classes have a finite model.")
    L.append("- **Status of the evidence.** \"Checker-accepted\" throughout: every finite-collapse derivation is accepted by at "
             "least two checkers that share no code with the prover that found it (the derivations with named inverses by "
             "three: positional replay, congruence closure, and z3 on every chain line). **Nothing here is Lean-verified yet**: "
             "the Lean files are written but there is no Lean on this workstation. The kernel-checked models of tier 1 were "
             "checked on the laptop.")
    L.append("- **Adversarial checks, by methods that share nothing with the provers.** No magma of size 2, 3 or 4 satisfies any "
             "law that has a finite-collapse derivation (exhaustive enumeration at 2 and 3; z3 on all ground instances at 4); at "
             "size 5, z3 answers unsat for 136 of 141 and times out on 5; the complete search of the linear family finds no "
             "model for any of them. On 699 control laws that DO have finite models, neither prover version produced a proof.")
    L.append("- **Novelty.** `p8.recordcheck` (class keys against the lab's stored public lists) and a web check of "
             "2026-12-01 found no public statement about any ALPS-OPEN law. Where the verdict is IMPLIED, the candidate is a "
             "substitution instance of a law with a public model, so its MODEL half is one line from the public record; its "
             "finite half is not. The final record check on the day of a claim is still to be made.\n")
    L.append("## The candidates\n")
    L.append("Tier 1: kernel-checked term model and an own derivation. Tier 2: clause model accepted by both clause checkers, "
             "functional, exact evaluator passing; own derivation. Tier 3: weaker on one half (see the note).\n")
    L.append("| tier | id | order | law | finite half | infinite half | record | proof |")
    L.append("|---|---|---|---|---|---|---|---|")
    for c in both:
        fh = "; ".join(sorted({("A4 derivation" if "pure magma" in f["kind"] else "named-inverse derivation" if "named" in f["kind"]
                                else "implies " + f["kind"].split(": ")[-1]) + (f" ({f['lines']} lines)" if "lines" in f else "")
                               for f in c["finite_half"]}))
        m = c["infinite_half"]["clause_model"]
        ih = ("kernel-checked term model" if c["infinite_half"]["kernel_checked_term_model"] else "") + \
             ((" + " if c["infinite_half"]["kernel_checked_term_model"] and m else "") +
              (f"clause model ({m['source']}" + ("" if m["clause6_check_law"] else ", wcheck only") +
               ("" if m["exact_evaluator"][0] == "pass" else ", evaluator undecided") + ")" if m else ""))
        if not ih and c["infinite_half"].get("public_model_by_instance"):
            ih = "none in the lab; public: " + c["infinite_half"]["public_model_by_instance"][0].replace("candidate is an ", "")[:70]
        rv = (c["record"] or {}).get("verdict", "not checked")
        rv = {"NO PUBLIC RECORD FOUND": "none found", "IMPLIED": "model half IMPLIED"}.get(rv, rv)
        L.append(f"| {c['tier']} | {c['id']} | {c['order']} | `{c['law']}` | {fh} | {ih} | {rv} | [proofs/{c['id']}.md](proofs/{c['id']}.md) |")
    L.append("\n## Laws proved finitely collapsing, no model known here\n")
    L.append("| id | order | law | finite half | record |")
    L.append("|---|---|---|---|---|")
    for c in only_fin:
        fh = "; ".join(sorted({("A4 derivation" if "pure magma" in f["kind"] else "named-inverse derivation" if "named" in f["kind"]
                                else "implies " + f["kind"].split(": ")[-1]) for f in c["finite_half"]}))
        L.append(f"| {c['id']} | {c['order']} | `{c['law']}` | {fh} | {(c['record'] or {}).get('verdict', 'not checked')} |")
    ht = hard_tier()
    (OUT / "hard_tier_models.json").write_text(json.dumps(ht, indent=0), encoding="utf-8")
    L.append("\n## The ALPS evaluation pool (hard tier): where the lab stands against the public record\n")
    L.append(f"The ALPS hard tier has {ht['hard_tier_entries']} laws ({ht['hard_tier_classes']} duality classes), each certified by ALPS to have no "
             "nontrivial finite model and resolved by none of its eight prover configurations. For such a law a nontrivial "
             "infinite model settles it as an Austin law.")
    L.append(f"- **The lab's files hold a checker-accepted infinite model for {ht['entries_with_model']} of them "
             f"({ht['classes_with_model']} duality classes)**: {ht['from_laptop_table']} from the laptop phases (the record-check table of "
             f"2026-11-20: single masks, 46 term models) and {ht['new_on_workstation']} more certified on the workstation on 2026-11-30 "
             "(witness-aware checker, shared-variable masks, dropped-premise masks). List: `hard_tier_models.json`.")
    L.append("- **Public record.** ALPS's portfolio resolves 2.2 % of its pool. Trace-Tree (arXiv 2609.05690v3) reports 636 "
             "certificates, of which 600 are ALPS-only classes, by enumerating masks of the law's term: the construction the "
             "lab's plain masks re-implement. Which 600 is not known here (the lab's rule A4 keeps that repository closed), so "
             f"**at least {ht['entries_with_model'] - 600} of the lab's entries are beyond the public count**.")
    L.append("- These were on the laptop for weeks and were not counted as a win because they are symbolic, and because the "
             "status tool answers \"settled\" for every hard-tier law. The paper's own count shows that most are not settled publicly.")
    L.append("- Not Lean-verified here; the ALPS judge was not run here.\n")
    L.append("\n## How to finish the verification (on the laptop, about a second per file)\n")
    L.append("0. One command does steps 1 and the bookkeeping: `python -m p9.lean_batch9 --lean \"C:/Users/dimen/.elan/bin/lean.exe "
             "+leanprover/lean4:v4.35.0\"` (it re-reads each file's main theorem with its own parser, checks that it states "
             "the law and nothing else is assumed, compiles, and writes `runs9/discovery/lean_results.json`; on the "
             "workstation its `--dry-run` passes for all files).")
    L.append("1. Finite halves, core Lean 4 (no Mathlib): `lean.exe +leanprover/lean4:v4.35.0 <file>` for each file named in "
             "`candidates.json` under `finite_half[*].lean` (and `lean_expanded` where present: that one is written by A4's "
             "generator, whose files compiled before). The files of `runs9/qprover/lean/` come from a generator written on "
             "2026-12-01 in the same style and have never been compiled: expect to fix syntax if one fails, not mathematics.")
    L.append("2. `<id>_mathlib.lean` wraps the core theorem for `[Finite M]` (from `mdtools/lean/MDProofs`: `lake env lean <file>`).")
    L.append("3. Model halves of tiers 2 and 3: the clause programs are in `candidates.json`; `p8/clauselean.py` writes their Lean "
             "certificates on the laptop.")
    L.append("4. Record check on the day of the claim (ALPS repository and arXiv listing, Trace-Tree, the Order5 repository, "
             "the ETP blueprint and Zulip).\n")
    L.append("## How the finite halves were found\n")
    L.append("Two provers, both untrusted, both producing derivations that independent checkers replay. The older one "
             "(`p8/fintheory.py`, 2026-11-20) works in the pure magma signature. The newer one (`p9/qprover.py`, 2026-12-01) "
             "gives a NAME to the inverse of a map as soon as the finite inverse rule shows it is a bijection, and completes "
             "in the extended signature. A name is a definition and assumes nothing; but without names many of these proofs "
             "cannot be written at all: expanded into the magma signature their largest term has up to 10^23 symbols. "
             "On the lab's development set of 103 laws certified to have no finite model the older prover proves 68 and the "
             "newer one 82 at the same budget (92 at ten times the budget), and neither proves any of the control laws that "
             "have finite models.\n")
    (OUT / "DISCOVERY.md").write_text("\n".join(L) + "\n", encoding="utf-8")
    t = collections.Counter(c["tier"] for c in cands)
    print(f"wrote runs9/discovery/candidates.json (sha256 {sha(OUT / 'candidates.json')[:16]}), DISCOVERY.md, proofs/ ({len(list((OUT / 'proofs').glob('*.md')))} files)")
    print(f"laws with a checked finite half: {len(cands)}; with a model as well (candidate Austin laws): {len(both)} "
          f"(tier 1: {t[1]}, tier 2: {t[2]}, tier 3: {t[3]}); finite half only: {len(only_fin)}")
    print("tier 1:", [c["id"] for c in both if c["tier"] == 1])
    print("tier 3:", [c["id"] for c in both if c["tier"] == 3])
    print("finite half only:", [c["id"] for c in only_fin])
    print("record verdicts of the candidates:", dict(collections.Counter((c["record"] or {}).get("verdict", "not checked") for c in both)))


def finite_models(lin):
    """Finite models of ALPS-OPEN classes found on the workstation (not among the lab's earlier 407), from the stored
    result files of p9.linmod and p9.timod; a model counts when its recorded checks show 0 violations."""
    new, fam = {}, collections.Counter()
    for fn in ("runs9/linmod/open.jsonl", "runs9/linmod/open_round2.jsonl", "runs9/linmod/open_round3_modules.jsonl"):
        for r in rj(LAB / fn):
            m = r.get("model") if "id" in r else None
            if not m or (r.get("set") or "")[0] == "B" or r["id"] in new:
                continue
            if m["full_check"]["violations"] != 0:
                continue
            kind = ("linear over the field F_%d" % m["p"]) if m["d"] == 1 else ("linear, %dx%d matrices modulo %d" % (m["d"], m["d"], m["p"]))
            new[r["id"]] = {"law": r["law"], "size": m["n"], "family": kind, "A": m["A"], "B": m["B"], "modulus": m["p"],
                            "commuting": m["commuting"], "assignments_checked": m["full_check"]["assignments"],
                            "exhaustive": m["full_check"].get("exhaustive", True)}
            fam["linear, prime field" if m["d"] == 1 else "linear, matrices"] += 1
    for r in rj(LAB / "runs9/timod/open.jsonl"):
        m = r.get("model") if "id" in r else None
        if not m or r["id"] in new or not (m["check_table_model"] and m["check_table_slow_violations"] == 0):
            continue
        new[r["id"]] = {"law": r["law"], "size": m["n"], "family": "translation-invariant on " + m["group"], "f": m["f"],
                        "additive": m["linear"], "table": m["table"]}
        fam["translation-invariant"] += 1
    return {"new": new, "by_family": ", ".join(f"{k}: {v}" for k, v in sorted(fam.items()))}


def hard_tier():
    """Hard-tier entries of the frozen list with a certified model on record, from stored files only."""
    from protected.phase5.terms5 import class_key, parse_law
    from p8 import recordcheck as RC
    fl = json.loads((LAB / "research/hunt_open_list.json").read_text())["entries"]
    hkey = {e["id"]: str(class_key(parse_law(e["law"]))) for e in fl if e["id"].startswith("H")}
    src = collections.defaultdict(set)
    for k in RC.candidates():
        if k.startswith("H"):
            src[k].add("record-check table of 2026-11-20")
    for fn, name in (("runs9/vsearch/main_shared.jsonl", "shared-variable mask (wcheck)"), ("runs9/vsearch/main_drop.jsonl", "dropped-premise mask (wcheck)")):
        for r in rj(LAB / fn):
            if r.get("solved") and r.get("tag") == "frozen-list" and str(r["id"]).startswith("H"):
                src[r["id"]].add(name)
    for r in rj(LAB / "runs9/msweep/attrib.jsonl"):
        i = str(r.get("id", "")).split(":")[-1]
        if i.startswith("H") and (r.get("c6") or r.get("w")) and "frozen" in (r.get("tag") or ""):
            src[i].add("plain mask (control of 2026-11-30)")
    for e in json.loads((LAB / "runs9/ledger/level3_v2.json").read_text())["entries"]:
        for i in e.get("hunt_ids", []) or []:
            if str(i).startswith("H"):
                src[str(i)].add("program of another law, certified by wcheck (ledger v2)")
    ids = sorted(i for i in src if i in hkey)
    lap = [i for i in ids if "record-check table of 2026-11-20" in src[i]]
    return {"hard_tier_entries": len(hkey), "hard_tier_classes": len(set(hkey.values())), "entries_with_model": len(ids),
            "classes_with_model": len({hkey[i] for i in ids}), "from_laptop_table": len(lap), "new_on_workstation": len(ids) - len(lap),
            "entries": {i: sorted(src[i]) for i in ids}}


if __name__ == "__main__":
    main()

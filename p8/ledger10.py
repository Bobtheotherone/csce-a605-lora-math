"""Swarm role B4 (2026-11-20): the single candidate ledger of the lab, and its independent re-verification.

  python -m p8.ledger10 build      collect every candidate result on record, dedupe by duality class, attach open-list
                                   ids, ALPS frozen status, orientation, method, proposer, source file + sha256
                                   -> runs8/swarm/B4/{evidence.jsonl, ledger.jsonl, sources.json, summary.json,
                                      summary.md, austin_candidates.json, austin_candidates.md, verify/tasks.json}
  python -m p8.ledger10 calib [--n 40]
                                   the re-verification pipeline on NON-TARGET certified programs
                                   (runs8/clause/rows_clause.json, firewall applied) -> runs8/swarm/B4/calib.jsonl
  python -m p8.ledger10 verify --budget-cpu S [--session LABEL --session-cap S] [--workers 1]
                                   re-check every clause program on record with clause6.check_law (the lab's sound
                                   checker) and p8.clausever.run (independent evaluator, no shared code); one
                                   supervisor + worker processes, per-task timeouts, CPU budget, append-only
                                   checkpoint runs8/swarm/B4/verify/reverify.jsonl (resumable: done tasks are skipped)
  python -m p8.ledger10 status     progress of the re-verification and CPU used per session label
  python -m p8.ledger10 table      print the summary tables (rebuilds the ledger from the stored files first)

Sources (all read-only):
  clause programs  runs8/sweep/clause.jsonl, runs8/sweep/budget_probe.jsonl, runs8/clause/open_probe.jsonl,
                   runs8/clause/r10_s0_vet.jsonl, runs7h/L2_alps_00000_01000_k32_s0.checks.jsonl (phase-7 hunt,
                   programs written by the clause LoRA L2c-8B, checked at branch limit 3,000)
  term models      runs8/cone/ledger_confirmed.json, runs8/tm/open_ledger.json, runs8/tm/open_ledger_confirmed.json,
                   runs8/obgram/hits_confirmed.json, runs8/tmopen/harvest.json, runs8/cone/ledger_lean_settled.json,
                   runs8/repair/l3.json, runs8/repair/open_lean.json, runs8/repair/open_lean_l3.json
  lists            research/hunt_open_list.json (H, E ids; sha256 asserted), runs8/sets/open_all.json (O ids),
                   runs8/alps_status.json (ALPS law text + status label only), runs8/fin/open_all.jsonl (lab finite-
                   model sweep of the O laws: found / not found only)
Classes: protected.phase5.terms5.class_key(parse_law(text)) (renaming, side swap, duality).
Mask format: '<o>:<bits>', o = L (the law as written) or D (its dual), bits over clause6.internal_nodes(rhs)[:-1] of
the oriented law in post-order, '1' = active.  Held-out rule: sha256(str(class_key)).hexdigest()[0] in '0123'.
This module writes no construction: it reads results on record and re-runs the two checkers on them (A1, A2).
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "swarm" / "B4"
VER = OUT / "verify"
OPEN_LIST_SHA = "f58e653d00253ea2bc47ffd4333aeed68c8fba31ce8c559357ddcf379542fa63"
ALPS_STATUSES = ("TRIVIAL", "NO_FINITE_MODEL", "OPEN", "HAS_FINITE_MODEL", "AUSTIN_PROVEN", "SATISFIABLE_ONLY")

# re-verification settings, fixed before any target is checked (written to verify/tasks.json with the task list)
C6_MAX_BRANCHES = 20000          # the sweep's acceptance setting (runs8/sweep/clause_prov.json)
C6_DEPTH = 2
CV_TRIALS = 300                  # "modest trials": random and targeted assignments each
CV_SEED = 0
CV_MAX_ASSIGN = 12000            # exhaustive part: largest max_nodes in (2, 1, 0) with ntrees^nvars <= this
NTREES = {0: 2, 1: 6, 2: 22}     # trees over atoms a, b with at most m internal nodes
TIMEOUT = {"c6": 120.0, "cv": 20.0}   # CPU seconds of the worker process (GetProcessTimes), not wall seconds: under
                                       # the swarm's load a below-normal worker gets about a quarter of a core (12:51:
                                       # 2.7 CPU s took 11.7 s wall), and the first run (12:51-12:56, wall limits)
                                       # killed O1593's 25-CPU-s clause6 check at 120 s wall.  cv: calibration
                                       # 12:39-12:44 on 40 non-target programs, every finished check took <= 1.6 CPU s
                                       # and 3 of 34 ran past 90 s (exponential SLD search for existential premise
                                       # variables); a check past 20 CPU s is recorded as a timeout
WALL_FACTOR = 15.0                     # a task is also stopped after max(600 s, 15 x its CPU limit) of wall time
DEFAULT_SESSION = "session-2026-11-20"  # records written before session labels existed belong to this session


def now() -> str:
    return time.strftime("%Y-%m-%d %H:%M:%S")


def sha_file(p: Path) -> str:
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def rel(p: Path) -> str:
    return Path(p).resolve().relative_to(LAB).as_posix()


def jl(p: Path) -> list:
    out = []
    for i, line in enumerate(Path(p).read_text(encoding="utf-8").splitlines(), 1):
        if line.strip():
            out.append((i, json.loads(line)))
    return out


def jload(p: Path):
    return json.loads(Path(p).read_text(encoding="utf-8"))


def heldout(ck: str) -> bool:
    return hashlib.sha256(str(ck).encode()).hexdigest()[0] in "0123"


# ---------------------------------------------------------------- laws, classes, lists
def _terms():
    from protected.phase5 import terms5
    return terms5


def canon_text(text: str) -> str:
    T = _terms()
    return T.show_law(T.parse_law(text))


def ckey(text: str) -> str:
    T = _terms()
    return str(T.class_key(T.parse_law(text)))


class Lists:
    """frozen open list (H, E), ALPS-OPEN set (O), ALPS frozen statuses, lab finite-model sweep of the O laws"""

    def __init__(self):
        ol = LAB / "research" / "hunt_open_list.json"
        assert sha_file(ol) == OPEN_LIST_SHA, "the frozen open list changed"
        self.hunt = {e["id"]: e for e in jload(ol)["entries"]}
        self.oall = jload(LAB / "runs8" / "sets" / "open_all.json")["laws"]
        self.by_class = defaultdict(lambda: {"H": set(), "E": set(), "O": set()})
        self.key_of = {}
        for i, e in self.hunt.items():
            k = ckey(e["law"])
            self.key_of[i] = k
            self.by_class[k][i[0]].add(i)
        for i, t in self.oall.items():
            k = ckey(t)
            self.key_of[i] = k
            self.by_class[k]["O"].add(i)
        self.alps = defaultdict(Counter)
        for r in jload(LAB / "runs8" / "alps_status.json")["rows"]:     # law text + status label only (A4)
            self.alps[ckey(r["law"])][r["status"]] += 1
        self.fin = {}
        f = LAB / "runs8" / "fin" / "open_all.jsonl"
        if f.exists():
            for _, r in jl(f):
                self.fin[r["id"]] = {"found": bool(r.get("found")), "n": r.get("n"), "method": r.get("method")}

    def law_of(self, i: str) -> str:
        return self.hunt[i]["law"] if i in self.hunt else self.oall[i]

    def resolve(self, ref: str) -> str:
        """'hunt:H0455', 'open_all:O0798', 'hard_all:H2641', 'H0004', 'O0122' -> the bare open id"""
        i = ref.split(":")[-1]
        if i not in self.hunt and i not in self.oall:
            raise KeyError(ref)
        return i


# ---------------------------------------------------------------- clause programs: parse, mask detection
def _clause_mods():
    from protected.phase6 import clause6 as C
    from protected.phase6 import clausedsl6 as D
    return C, D


def oriented(law_text: str, orientation: str):
    T = _terms()
    L = T.parse_law(law_text)
    return L if orientation == "law" else T.dual(L)


def _canon_clause(prem, head) -> str:
    m = {}

    def r(t):
        if isinstance(t, int):
            if t not in m:
                m[t] = len(m)
            return f"v{m[t]}"
        return f"<{r(t[0])},{r(t[1])}>"
    h = "C(" + ",".join(r(u) for u in head) + ")"
    ps = ["S(" + ",".join(r(u) for u in p) + ")" for p in prem]
    return h + "<=" + "&".join(ps)


def mask_bits(L, prog_clauses):
    """the mask m (as a bit string) with show(mask_clause(L, m)) equal to the program up to renaming of variables and
    order of premises, or None"""
    C, _ = _clause_mods()
    if len(prog_clauses) != 1:
        return None
    c = prog_clauses[0]
    k = len(c.prem)
    n = len(C.internal_nodes(L[1])) - 1
    if k > n:
        return None
    perms = itertools.permutations(c.prem) if k <= 6 else [c.prem]
    want = {_canon_clause(list(p), c.head) for p in perms}
    for m in itertools.combinations(range(n), k):
        mc = C.mask_clause(L, set(m))
        if _canon_clause(mc.prem, mc.head) in want:
            return "".join("1" if i in m else "0" for i in range(n))
    return None


def classify_program(law_text: str, orientation, program: str) -> dict:
    """method label, mask string, clause count; orientation None = try the law, then its dual"""
    _, D = _clause_mods()
    out = {"n_clauses": None, "method": None, "mask": None, "mask_orientation_note": None, "parse_error": None}
    tries = [orientation] if orientation in ("law", "dual") else ["law", "dual"]
    for o in tries + [x for x in ("law", "dual") if x not in tries]:
        L = oriented(law_text, o)
        try:
            P = D.parse_program(program, D.nvars(L))
        except Exception as e:                                  # noqa: BLE001 - recorded, not hidden
            out["parse_error"] = repr(e)[:200]
            return out
        out["n_clauses"] = len(P)
        if len(P) > 1:
            out["method"] = "multi-clause"
            return out
        b = mask_bits(L, P)
        if b is not None:
            out["method"] = "mask"
            out["mask"] = ("L:" if o == "law" else "D:") + b
            if orientation in ("law", "dual") and o != orientation:
                out["mask_orientation_note"] = f"stored orientation {orientation}, mask found for {o}"
            return out
    out["method"] = "single-clause (not a mask)"
    return out


# ---------------------------------------------------------------- collection
class Collector:
    def __init__(self, lists: Lists):
        self.L = lists
        self.ev = []
        self.sources = {}
        self.problems = []

    def source(self, p: Path, tag: str, note: str):
        if not p.exists():
            self.sources[tag] = {"path": rel(p), "exists": False, "note": note}
            return False
        st = p.stat()
        self.sources[tag] = {"path": rel(p), "exists": True, "sha256": sha_file(p), "bytes": st.st_size,
                             "mtime": time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(st.st_mtime)),
                             "note": note, "rows_read": 0, "evidence": 0}
        return True

    def add(self, tag: str, key, ref: str, law_text_source, typ: str, **kw):
        L = self.L
        try:
            oid = L.resolve(ref)
        except KeyError:
            self.problems.append({"source": tag, "key": key, "problem": f"unknown open id {ref}"})
            return None
        listed = L.law_of(oid)
        k = L.key_of[oid]
        if law_text_source is not None and ckey(law_text_source) != k:
            self.problems.append({"source": tag, "key": key, "problem": f"stored law of {ref} is not in its class",
                                  "stored": law_text_source, "listed": listed})
        e = {"ev": f"{tag}:{key}", "source": self.sources[tag]["path"], "source_sha256": self.sources[tag]["sha256"],
             "source_key": key, "ref": ref, "open_id": oid, "law_listed": listed, "law": canon_text(listed),
             "law_source": law_text_source, "class_key": k, "type": typ}
        e.update(kw)
        self.ev.append(e)
        self.sources[tag]["evidence"] += 1
        return e

    # ---- clause sources
    def clause(self, tag, key, ref, law_source, orientation, program, proposer, record, lora=False):
        L = self.L
        try:
            oid = L.resolve(ref)
        except KeyError:
            self.problems.append({"source": tag, "key": key, "problem": f"unknown open id {ref}"})
            return
        law_for_program = law_source if law_source is not None else L.law_of(oid)
        cl = classify_program(law_for_program, orientation, program)
        self.add(tag, key, ref, law_source, "clause", orientation=orientation, program=program,
                 program_law=canon_text(law_for_program), method=cl["method"], mask=cl["mask"],
                 n_clauses=cl["n_clauses"], parse_error=cl["parse_error"], note=cl["mask_orientation_note"],
                 proposer=proposer, lora_component=lora, state_on_record="checker-accepted", record=record)

    def collect_clauses(self):
        p = LAB / "runs8/sweep/clause.jsonl"
        if self.source(p, "sweep", "symbolic clause sweep of the frozen list, 2026-11-16 (control; masks + greedy "
                                   "repairs, 48 calls, branch limit 20,000, 6 s wall)"):
            for i, r in jl(p):
                self.sources["sweep"]["rows_read"] += 1
                if r.get("accepted") is True:
                    self.clause("sweep", i, r["id"], r["law"], r.get("orientation"), r["program"],
                                "symbolic:" + str(r.get("kind")), {k: r.get(k) for k in ("kind", "calls", "secs", "clauses",
                                                                                         "concrete")})
        p = LAB / "runs8/sweep/budget_probe.jsonl"
        if self.source(p, "budget", "budget probe of time-capped hard-tier laws, 400 calls / 40 s (control)"):
            for i, r in jl(p):
                self.sources["budget"]["rows_read"] += 1
                if r.get("accepted") is True:
                    self.clause("budget", i, r["id"], r["law"], r.get("orientation"), r["program"],
                                "symbolic:" + str(r.get("kind")), {k: r.get(k) for k in ("kind", "calls", "secs", "clauses",
                                                                                         "concrete")})
        p = LAB / "runs8/clause/open_probe.jsonl"
        if self.source(p, "openprobe", "never-swept ALPS-OPEN laws without a finite model, 30 s each (control; "
                                       "no LoRA program parsed)"):
            for i, r in jl(p):
                self.sources["openprobe"]["rows_read"] += 1
                if r.get("accepted") is True:
                    self.clause("openprobe", i, r["id"], r["law"], r.get("orientation"), r["program"],
                                str(r.get("by")), {k: r.get(k) for k in ("by", "sym_calls", "secs", "clauses", "concrete",
                                                                         "lora_programs", "lora_checked")},
                                lora=str(r.get("by", "")).startswith("lora"))
        p = LAB / "runs8/clause/r10_s0_vet.jsonl"
        if self.source(p, "r10", "box run 10 slice 0 programs, vetted on the laptop 2026-11-20 (tools/vet_clause_r10)"):
            for i, r in jl(p):
                self.sources["r10"]["rows_read"] += 1
                if r.get("check_law", [False])[0] is True:
                    ind = r.get("independent", {})
                    by = str(r.get("by"))
                    self.clause("r10", i, r["id"], r["law"], "law", r["program"],
                                "lora:r10 Qwen3.5-27B clause adapter" if by == "lora" else by,
                                {"by": by, "check_secs": r.get("check_secs"), "independent_verdict": ind.get("verdict"),
                                 "independent_trials": ind.get("random_adversarial", {}).get("ok")},
                                lora=(by == "lora"))
        p = LAB / "runs7h/L2_alps_00000_01000_k32_s0.checks.jsonl"
        if self.source(p, "hunt7", "phase-7 hunt checks cache: programs written by the clause LoRA L2c-8B (Qwen3-8B), "
                                   "checked at branch limit 3,000 (2026-11-12)"):
            seen = set()
            for i, r in jl(p):
                self.sources["hunt7"]["rows_read"] += 1
                if r.get("ok") is True:
                    kk = (r["law"], r["program"])
                    if kk in seen:
                        continue
                    seen.add(kk)
                    self.clause("hunt7", i, r["law"], None, None, r["program"], "lora:L2c-8B (phase-7 hunt)",
                                {"mb": r.get("mb")}, lora=True)

    # ---- term-model sources
    def collect_terms(self):
        p = LAB / "runs8/cone/ledger_confirmed.json"
        if self.source(p, "cone", "open entries that are instances of a certified artifact of the generalisation "
                                  "grammar on non-target laws; ALPS judge reproduced (Vampire), 2026-11-17 02:30"):
            for j, r in enumerate(jload(p)["rows"]):
                self.sources["cone"]["rows_read"] += 1
                if r.get("certified") is True:
                    self.add("cone", j, r["open_id"], None, "term-model",
                             orientation="dual" if str(r.get("how", "")).startswith("dual") else "law",
                             method="term-model: instance of a saturated artifact", system=r.get("E"),
                             proposer="symbolic:generalisation grammar (non-target lattice) + ledger",
                             lora_component=False, state_on_record="solver-accepted",
                             record={k: r.get(k) for k in ("how", "artifact_from", "cand", "a_status", "b_status")})
        p = LAB / "runs8/tm/open_ledger.json"
        if self.source(p, "tmled", "open entries whose right side has normal form x in an exactly completed system "
                                   "(p8.kb9), all 1,657 systems on record, 2026-11-17 06:26"):
            for j, r in enumerate(jload(p)["rows"]):
                self.sources["tmled"]["rows_read"] += 1
                origins = sorted({o for s in r.get("systems", []) for o in s.get("origins", [])})
                classes = r.get("classes", [])
                hows = sorted({s.get("how") for s in r.get("systems", [])})
                self.add("tmled", j, r["open_id"], r.get("law"), "term-model",
                         orientation="law" if any(h == "nf" for h in hows) else "dual",
                         method="term-model: completed rewrite system (normal form)",
                         system=[s["G"] for s in r.get("systems", [])][:6],
                         proposer="term-model systems on record: " + ",".join(classes),
                         lora_component=any(c == "lora" for c in classes), lora_only=r.get("lora_only"),
                         state_on_record="exact-checked",
                         record={"classes": classes, "earlier_50": r.get("earlier_50"), "n_systems": len(r.get("systems", [])),
                                 "hows": hows, "origins": origins[:12]})
        p = LAB / "runs8/tm/open_ledger_confirmed.json"
        if self.source(p, "tmconf", "ALPS judge (queries A and B, 10 s) on the 22 exact entries outside the first 50"):
            for j, r in enumerate(jload(p)["rows"]):
                self.sources["tmconf"]["rows_read"] += 1
                if r.get("certified") is True:
                    self.add("tmconf", j, r["open_id"], r.get("law"), "term-model",
                             orientation="dual" if str(r.get("how", "")).startswith("dual") else "law",
                             method="term-model: completed rewrite system (normal form)", system=[r.get("G")],
                             proposer="origins: " + ",".join(r.get("origins", [])),
                             lora_component=any(str(o).startswith("lora") for o in r.get("origins", [])),
                             state_on_record="solver-accepted",
                             record={k: r.get(k) for k in ("how", "origins", "a_status", "b_status", "t")})
        p = LAB / "runs8/obgram/hits_confirmed.json"
        if self.source(p, "obgram", "one-step generalisation grammar applied to the open laws (control), exact "
                                    "completion + ALPS judge, 2026-11-17 06:23"):
            for j, r in enumerate(jload(p)["rows"]):
                self.sources["obgram"]["rows_read"] += 1
                if r.get("judge") is True:
                    self.add("obgram", j, r["id"], r.get("law"), "term-model", orientation="law",
                             method="term-model: completed rewrite system (normal form)", system=r.get("rules"),
                             proposer=f"symbolic:obstruction/one-step grammar ({r.get('run')}, {r.get('kind')})",
                             lora_component=False, state_on_record="exact-checked",
                             record={k: r.get(k) for k in ("run", "kind", "g", "a_status", "b_status")})
        p = LAB / "runs8/tmopen/harvest.json"
        if self.source(p, "tmopen", "open-law stage, adapter arm act (Qwen3-0.6B lean adapter), accepted systems "
                                    "matched against the whole open list, 2026-11-17 08:59"):
            for j, r in enumerate(jload(p)["rows"]):
                self.sources["tmopen"]["rows_read"] += 1
                if r.get("judge") is not True:
                    continue
                for s, oid, how in r.get("entries", []):
                    self.add("tmopen", f"{j}:{oid}", oid, None, "term-model",
                             orientation="dual" if str(how).startswith("dual") else "law",
                             method="term-model: completed rewrite system (normal form)", system=r.get("rules", [])[:6],
                             proposer=f"lora:tmopen {r.get('run')} arm {r.get('arm')} (winner for {r.get('target')})",
                             lora_component=True, state_on_record="exact-checked",
                             record={"target": r.get("target"), "winner": r.get("winner"), "how": how})
        p = LAB / "runs8/cone/ledger_lean_settled.json"
        if self.source(p, "leanset", "kernel replay of the term-model ledger: proofs/phase8/LedgerSettled.lean "
                                     "(core Lean 4.35.0, compiled by the lab 2026-11-17 06:50)"):
            d = jload(p)
            lf = LAB / d["file"]
            now_sha = sha_file(lf) if lf.exists() else None
            art_of = defaultdict(list)
            for a, ids in d.get("by_artifact", {}).items():
                for i in ids:
                    art_of[i].append(a)
            for i in d["entries"]:
                self.sources["leanset"]["rows_read"] += 1
                self.add("leanset", i, i, None, "term-model", orientation=None,
                         method="term-model: Lean term model of an artifact (instance)", system=art_of.get(i, [])[:4],
                         proposer="replay of systems on record (grammar, generators, random edits)",
                         lora_component=False, state_on_record="kernel-checked",
                         lean={"file": d["file"], "sha256_recorded": d["sha256"], "sha256_now": now_sha,
                               "match": now_sha == d["sha256"], "axioms": d.get("axioms"), "exit_code": d.get("exit_code"),
                               "errors": len(d.get("errors", []))})
        p = LAB / "runs8/repair/l3.json"
        if self.source(p, "l3", "open entries holding (normal forms) in a repair system (anti-unification control "
                                "and development-law systems), 2026-11-19 01:33"):
            for j, r in enumerate(jload(p)["rows"]):
                self.sources["l3"]["rows_read"] += 1
                by = r.get("by") or []
                self.add("l3", j, r["open_id"], None, "term-model", orientation=None,
                         method="term-model: completed repair system (anti-unification)", system=r.get("smallest"),
                         proposer="repair: " + ",".join(by), lora_component=any("adapter" in b or "lora" in b for b in by),
                         state_on_record="exact-checked",
                         record={k: r.get(k) for k in ("before", "by", "systems", "own_target", "made_for")})
        for tag, fn, note in (("leanrep", "runs8/repair/open_lean.json", "kernel replay of own-target repairs "
                                                                          "(p8.repair_lean run)"),
                              ("leanl3", "runs8/repair/open_lean_l3.json", "kernel replay of Level-3 repair entries "
                                                                            "(p8.repair_lean l3)")):
            p = LAB / fn
            if not self.source(p, tag, note):
                continue
            for key, r in jload(p).items():
                self.sources[tag]["rows_read"] += 1
                if r.get("ok") is not True:
                    continue
                lf = LAB / "proofs" / "phase8" / "auto" / str(r.get("file"))
                now_sha = sha_file(lf) if lf.exists() else None
                ori = {"entry": "law", "mirror": "dual"}.get(r.get("side"), "law" if tag == "leanrep" else None)
                self.add(tag, key, r["id"], r.get("law") if tag == "leanrep" else None, "term-model", orientation=ori,
                         method="term-model: Lean term model of a repair system", system=[r.get("g")] if tag == "leanrep"
                         else r.get("system"), proposer="repair: " + ",".join(r.get("by") or [r.get("cls", "")]),
                         lora_component=False, state_on_record="kernel-checked",
                         lean={"file": "proofs/phase8/auto/" + str(r.get("file")), "sha256_recorded": r.get("sha256"),
                               "sha256_now": now_sha, "match": now_sha == r.get("sha256"), "axioms": r.get("axioms")})


# ---------------------------------------------------------------- re-verification results on disk
def load_reverify() -> dict:
    """task_id -> {'c6': last result, 'cv': last result} (later lines win)"""
    out = defaultdict(dict)
    f = VER / "reverify.jsonl"
    if f.exists():
        for _, r in jl(f):
            out[r["task"]][r["kind"]] = r
    return out


def task_id(law_or: str, program: str) -> str:
    return hashlib.sha256((law_or + "|" + program.strip()).encode()).hexdigest()[:16]


def cv_max_nodes(nv: int) -> int:
    for m in (2, 1, 0):
        if NTREES[m] ** nv <= CV_MAX_ASSIGN:
            return m
    return 0


# ---------------------------------------------------------------- ledger
STATE_RANK = ["ALARM", "kernel-checked (lab Lean file on record, hash matches)", "clause: two checkers today",
              "clause: clause6 re-accepted today", "clause: checker-accepted on record", "term model: exact-checked on record",
              "term model: kernel file hash mismatch", "term model: solver-accepted on record"]


def build(verbose=True) -> dict:
    t0 = time.time()
    OUT.mkdir(parents=True, exist_ok=True)
    VER.mkdir(parents=True, exist_ok=True)
    lists = Lists()
    col = Collector(lists)
    col.collect_clauses()
    col.collect_terms()
    rv = load_reverify()
    T = _terms()
    # verification tasks (clause evidence), fixed priority: 0 ALPS-OPEN programs, 1 run-10 + budget probe, 2 programs
    # beyond a single mask and classes whose only evidence on record is LoRA-written, 3 sweep, 4 other phase-7 hunt
    tasks = {}
    group_of = {"openprobe": 0, "r10": 1, "budget": 1, "sweep": 3, "hunt7": 4}
    by_cls = defaultdict(list)
    for e in col.ev:
        by_cls[e["class_key"]].append(e)
    special = set()
    for k, evs in by_cls.items():
        lora_only_cls = all(x.get("lora_component") and x["type"] == "clause" for x in evs)
        for x in evs:
            if x["type"] == "clause" and (lora_only_cls or x.get("method") != "mask"):
                special.add(x["ev"])
    for e in col.ev:
        if e["type"] != "clause" or e.get("parse_error"):
            continue
        ori = e["orientation"]
        if ori not in ("law", "dual"):
            ori = "law" if (e.get("mask") or "L:").startswith("L:") else "dual"
        law_or = T.show_law(oriented(e["program_law"], ori))
        tid = task_id(law_or, e["program"])
        e["task"] = tid
        e["orientation_checked"] = ori
        g = group_of.get(e["ev"].split(":")[0], 9)
        if e["ev"] in special:
            g = min(g, 2)
        if tid not in tasks:
            nv = 1 + max(T.variables(T.parse_law(law_or)[1]) | {0})
            tasks[tid] = {"task": tid, "law_or": law_or, "program": e["program"], "nvars": nv, "group": g,
                          "order": hashlib.sha256(e["class_key"].encode()).hexdigest(), "evidence": [e["ev"]],
                          "open_ids": [e["open_id"]], "cv_max_nodes": cv_max_nodes(nv)}
        else:
            tasks[tid]["group"] = min(tasks[tid]["group"], g)
            tasks[tid]["evidence"].append(e["ev"])
            if e["open_id"] not in tasks[tid]["open_ids"]:
                tasks[tid]["open_ids"].append(e["open_id"])
    order = sorted(tasks.values(), key=lambda t: (t["group"], t["order"]))
    for r, t in enumerate(order):
        t["rank"] = r
    # attach re-verification results to evidence
    for e in col.ev:
        if e.get("task"):
            res = rv.get(e["task"], {})
            e["reverify"] = {"c6": _c6_label(res.get("c6")), "cv": _cv_label(res.get("cv"))}
    # classes
    by = defaultdict(list)
    for e in col.ev:
        by[e["class_key"]].append(e)
    rows = []
    for k, evs in by.items():
        ids = lists.by_class[k]
        statuses = dict(lists.alps.get(k, {}))
        hl = [{"id": i, "target": lists.hunt[i].get("target"), "status": lists.hunt[i].get("status")}
              for i in sorted(ids["H"] | ids["E"])]
        alarms, notes = [], []
        if "TRIVIAL" in statuses:
            alarms.append("ALARM: ALPS lists a law of this class as TRIVIAL, but a nontrivial model is on record")
        if any("trivial (forces x = y)" in (h["status"] or "") for h in hl):
            alarms.append("ALARM: the frozen list records this class as trivial, but a nontrivial model is on record")
        if len(statuses) > 1:
            notes.append("ALPS statuses differ inside the class: " + ",".join(sorted(statuses)))
        if not statuses:
            notes.append("no law of this class in the ALPS status extract")
        clause_states, term_states = [], []
        cv_verdicts = Counter()
        for e in evs:
            if e["type"] == "clause":
                rvv = e.get("reverify", {})
                if e.get("parse_error"):
                    alarms.append(f"ALARM {e['ev']}: program does not parse: {e['parse_error']}")
                    clause_states.append("ALARM")
                    continue
                c6, cv = rvv.get("c6", "not run"), rvv.get("cv", "not run")
                if c6.startswith("REJECT"):
                    alarms.append(f"ALARM {e['ev']}: clause6.check_law rejects today: {c6}")
                if cv.startswith("FAIL"):
                    alarms.append(f"ALARM {e['ev']}: independent evaluator FAIL: {cv}")
                cv_verdicts[cv] += 1
                if c6.startswith("REJECT") or cv.startswith("FAIL"):
                    clause_states.append("ALARM")
                elif c6 == "ACCEPT" and cv == "PASS":        # the weaker "PASS (inner firings not exercised)" stays below
                    clause_states.append("clause: two checkers today")
                elif c6 == "ACCEPT":
                    clause_states.append("clause: clause6 re-accepted today")
                else:
                    clause_states.append("clause: checker-accepted on record")
            else:
                if e["state_on_record"] == "kernel-checked":
                    term_states.append("kernel-checked (lab Lean file on record, hash matches)" if e["lean"]["match"]
                                       else "term model: kernel file hash mismatch")
                    if not e["lean"]["match"]:
                        notes.append(f"{e['ev']}: Lean file hash differs from the record or file missing")
                elif e["state_on_record"] == "exact-checked":
                    term_states.append("term model: exact-checked on record")
                else:
                    term_states.append("term model: solver-accepted on record")
            if e.get("note"):
                notes.append(f"{e['ev']}: {e['note']}")
        states = clause_states + term_states
        best = min(states, key=STATE_RANK.index) if states else None
        has_alarm = bool(alarms)
        exact_model = any(s in ("kernel-checked (lab Lean file on record, hash matches)", "clause: two checkers today",
                                "clause: clause6 re-accepted today", "clause: checker-accepted on record",
                                "term model: exact-checked on record", "term model: kernel file hash mismatch")
                          for s in states)
        admissible = "NO_FINITE_MODEL" in statuses
        methods = sorted({e["method"] for e in evs if e.get("method")})
        mask_only = all(m == "mask" for m in methods)
        fin = {i: lists.fin[i] for i in sorted(ids["O"]) if i in lists.fin}
        sets = "".join(s for s in "HEO" if ids[s])
        law = canon_text(lists.law_of(sorted(ids["H"] | ids["E"] | ids["O"])[0]))
        if has_alarm:
            aus = "ALARM: not classified until the alarm is resolved"
        elif "AUSTIN_PROVEN" in statuses:
            aus = "already Austin in ALPS (AUSTIN_PROVEN in the class)"
        elif admissible and exact_model:
            aus = "CANDIDATE: nontrivial model (exact checker) + ALPS NO_FINITE_MODEL (admissible) in the class"
        elif admissible:
            aus = "model solver-accepted only; ALPS admissible"
        elif any(f["found"] for f in fin.values()):
            aus = "NOT Austin: the lab's finite-model sweep found a nontrivial finite model"
        elif "HAS_FINITE_MODEL" in statuses:
            aus = "NOT Austin: ALPS lists a finite model in the class"
        else:
            aus = "not classified: no proof on record that every finite model is trivial (needs a finite-collapse proof)"
        rows.append({
            "class_key": k, "law": law, "sets": sets, "heldout": heldout(k),
            "ids": {s: sorted(ids[s]) for s in "HEO"}, "frozen_list": hl,
            "alps_status": statuses, "alps_admissible": admissible, "fin_open": fin,
            "austin": aus, "austin_candidate": aus.startswith("CANDIDATE"),
            "best_state": best, "clause_states": dict(Counter(clause_states)), "term_states": dict(Counter(term_states)),
            "clausever_verdicts": dict(cv_verdicts),
            "methods": methods, "beyond_single_mask": not mask_only,
            "masks": sorted({e["mask"] for e in evs if e.get("mask")}),
            "proposers": sorted({e["proposer"] for e in evs}), "lora_component": any(e.get("lora_component") for e in evs),
            "evidence": [e["ev"] for e in evs], "sources": sorted({e["source"] for e in evs}),
            "alarms": alarms, "notes": notes})
    rows.sort(key=lambda r: (r["sets"], min(r["ids"]["H"] + r["ids"]["E"] + r["ids"]["O"])))
    # write
    with (OUT / "evidence.jsonl").open("w", encoding="utf-8") as f:
        for e in col.ev:
            f.write(json.dumps(e, ensure_ascii=False) + "\n")
    with (OUT / "ledger.jsonl").open("w", encoding="utf-8") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
    tf = VER / "tasks.json"
    prov = {"written": now(), "settings": settings(), "code_sha256": code_hashes(),
            "priority": "group 0 ALPS-OPEN programs, 1 run-10 vetted + budget probe, 2 programs beyond a single mask and "
                        "classes whose only evidence is LoRA-written, 3 sweep, 4 other phase-7 hunt programs; inside a "
                        "group by sha256(class_key) (a reproducible random order); every clause6 task before every "
                        "clausever task",
            "tasks": order}
    old = jload(tf) if tf.exists() else None
    fresh = not (VER / "reverify.jsonl").exists()          # no target check has run yet: the list may still be rewritten
    if old is None or [t["task"] for t in old["tasks"]] != [t["task"] for t in order] or old["settings"] != settings() \
            or (fresh and old.get("code_sha256") != prov["code_sha256"]):
        tf.write_text(json.dumps(prov, indent=1, ensure_ascii=False), encoding="utf-8")
    (OUT / "sources.json").write_text(json.dumps({"written": now(), "sources": col.sources, "problems": col.problems},
                                                 indent=1, ensure_ascii=False), encoding="utf-8")
    summ = summarize(rows, col, order, rv)
    summ["build_secs"] = round(time.time() - t0, 1)
    (OUT / "summary.json").write_text(json.dumps(summ, indent=1, ensure_ascii=False), encoding="utf-8")
    write_md(summ, rows)
    if verbose:
        print(f"{now()}  evidence {len(col.ev)}  classes {len(rows)}  tasks {len(order)}  problems {len(col.problems)}  "
              f"({summ['build_secs']} s)")
    return summ


def settings() -> dict:
    """as it reads back from JSON (string keys), so that stored and current settings compare equal"""
    return json.loads(json.dumps(
        {"c6": {"max_branches": C6_MAX_BRANCHES, "depth": C6_DEPTH, "timeout_s": TIMEOUT["c6"]},
         "cv": {"trials": CV_TRIALS, "seed": CV_SEED, "max_assign": CV_MAX_ASSIGN, "ntrees": NTREES,
                "timeout_s": TIMEOUT["cv"]},
         "timeout_clock": "worker CPU seconds (GetProcessTimes); wall stop at max(600, %g x limit)" % WALL_FACTOR}))


def code_hashes() -> dict:
    fs = ["protected/phase6/clause6.py", "protected/phase6/clausedsl6.py", "protected/phase5/terms5.py",
          "protected/phase5/rewrite5.py", "p8/clausever.py", "p8/ledger10.py"]
    return {f: sha_file(LAB / f) for f in fs if (LAB / f).exists()}


def _c6_label(r) -> str:
    if not r:
        return "not run"
    if r.get("status") == "timeout":
        return "timeout"
    if r.get("status") == "error":
        return "error: " + str(r.get("error"))[:80]
    return "ACCEPT" if r.get("ok") else "REJECT: " + str(r.get("info"))[:120]


def _cv_label(r) -> str:
    if not r:
        return "not run"
    if r.get("status") == "timeout":
        return "timeout"
    if r.get("status") == "error":
        return "error: " + str(r.get("error"))[:80]
    return str(r.get("verdict"))


# ---------------------------------------------------------------- summary
def summarize(rows, col, order, rv) -> dict:
    s = {"written": now()}
    s["sources"] = {t: {k: v for k, v in d.items() if k in ("path", "sha256", "rows_read", "evidence", "exists")}
                    for t, d in col.sources.items()}
    s["problems"] = len(col.problems)
    s["evidence"] = len(col.ev)
    s["evidence_by_type"] = dict(Counter(e["type"] for e in col.ev))
    s["classes"] = len(rows)
    s["classes_by_set"] = dict(Counter(r["sets"] for r in rows))
    s["open_ids_with_evidence"] = {x: len({i for r in rows for i in r["ids"][x]}) for x in "HEO"}
    s["set_x_state"] = _xt(rows, lambda r: r["sets"], lambda r: r["best_state"])
    s["set_x_alps"] = _xt(rows, lambda r: r["sets"], lambda r: ",".join(sorted(r["alps_status"])) or "not in ALPS")
    fam = {}
    for r in rows:
        ms = set(r["methods"])
        cl = ms & {"mask", "multi-clause", "single-clause (not a mask)"}
        tm = {m for m in ms if m.startswith("term-model")}
        if cl and tm:
            f = "clause + term model"
        elif ms == {"mask"}:
            f = "mask only"
        elif cl:
            f = "clause beyond a single mask"
        else:
            f = "term model only"
        fam[r["class_key"]] = f
    s["set_x_family"] = _xt(rows, lambda r: r["sets"], lambda r: fam[r["class_key"]])
    s["evidence_x_method"] = dict(Counter(e.get("method") for e in col.ev))
    s["evidence_x_source_state"] = _xt(col.ev, lambda e: e["ev"].split(":")[0], lambda e: e["state_on_record"])
    s["set_x_austin"] = _xt(rows, lambda r: r["sets"], lambda r: r["austin"].split(":")[0])
    s["lora_component_classes"] = {x: sum(1 for r in rows if r["lora_component"] and x in r["sets"]) for x in "HEO"}
    s["austin_candidates"] = {"classes": sum(1 for r in rows if r["austin_candidate"]),
                              "H_ids": len({i for r in rows if r["austin_candidate"] for i in r["ids"]["H"]}),
                              "E_ids": len({i for r in rows if r["austin_candidate"] for i in r["ids"]["E"]})}
    s["alarms"] = [{"class_key": r["class_key"], "ids": r["ids"], "alarms": r["alarms"]} for r in rows if r["alarms"]]
    s["notes"] = [{"class_key": r["class_key"], "ids": r["ids"], "notes": r["notes"]} for r in rows if r["notes"]]
    c6 = Counter(_c6_label(rv.get(t["task"], {}).get("c6")).split(":")[0] for t in order)
    cv = Counter(_cv_label(rv.get(t["task"], {}).get("cv")).split(":")[0] for t in order)
    s["reverify"] = {"tasks": len(order), "c6": dict(c6), "cv": dict(cv),
                     "tasks_by_group": dict(Counter(t["group"] for t in order))}
    s["mask_label_checks"] = {
        "stored kind mask, detected mask": sum(1 for e in col.ev if e["type"] == "clause" and
                                               "mask" in str(e.get("record", {}).get("kind", e.get("record", {}).get("by", "")))
                                               and e.get("method") == "mask"),
        "stored kind mask, NOT detected": [e["ev"] for e in col.ev if e["type"] == "clause" and
                                           "mask" in str(e.get("record", {}).get("kind", e.get("record", {}).get("by", "")))
                                           and e.get("method") != "mask"],
        "orientation notes": [e["ev"] for e in col.ev if e.get("note")]}
    return s


def _xt(items, fr, fc) -> dict:
    t = defaultdict(Counter)
    for it in items:
        t[str(fr(it))][str(fc(it))] += 1
    return {k: dict(v) for k, v in sorted(t.items())}


def _md_table(xt: dict, rowname: str) -> str:
    cols = sorted({c for v in xt.values() for c in v})
    out = [f"| {rowname} | " + " | ".join(cols) + " | total |", "|---|" + "---|" * (len(cols) + 1)]
    for r, v in xt.items():
        out.append(f"| {r} | " + " | ".join(str(v.get(c, 0)) for c in cols) + f" | {sum(v.values())} |")
    tot = Counter()
    for v in xt.values():
        tot.update(v)
    out.append("| total | " + " | ".join(str(tot.get(c, 0)) for c in cols) + f" | {sum(tot.values())} |")
    return "\n".join(out)


def write_md(s, rows):
    L = [f"# B4 ledger summary (generated {s['written']} by `python -m p8.ledger10 build`)", ""]
    L.append(f"Evidence items {s['evidence']} ({s['evidence_by_type']}); duality classes {s['classes']}; "
             f"open ids with evidence {s['open_ids_with_evidence']}; source problems {s['problems']}.")
    L += ["", "## Sources", "", "| tag | path | rows read | evidence | sha256 |", "|---|---|---|---|---|"]
    for t, d in s["sources"].items():
        L.append(f"| {t} | {d['path']} | {d.get('rows_read')} | {d.get('evidence')} | {str(d.get('sha256'))[:16]} |")
    L += ["", "## Classes by set and best verification state", "", _md_table(s["set_x_state"], "set")]
    L += ["", "## Classes by set and ALPS frozen status of the class", "", _md_table(s["set_x_alps"], "set")]
    L += ["", "## Classes by set and method family", "", _md_table(s["set_x_family"], "set")]
    L += ["", "## Classes by set and Austin reading", "", _md_table(s["set_x_austin"], "set")]
    L += ["", "## Evidence by source and state on record", "", _md_table(s["evidence_x_source_state"], "source")]
    L += ["", f"Re-verification: {s['reverify']}", "", f"Austin candidates: {s['austin_candidates']}",
          "", f"Classes with a LoRA component: {s['lora_component_classes']}", "",
          f"Mask label checks: stored mask and detected {s['mask_label_checks']['stored kind mask, detected mask']}; "
          f"stored mask NOT detected {len(s['mask_label_checks']['stored kind mask, NOT detected'])}; orientation notes "
          f"{len(s['mask_label_checks']['orientation notes'])}", "", f"Alarms: {len(s['alarms'])}"]
    for a in s["alarms"]:
        L.append(f"- {a['ids']}: {'; '.join(a['alarms'])}")
    L += ["", f"Notes (not alarms): {len(s['notes'])}"]
    for a in s["notes"]:
        L.append(f"- {a['ids']}: {'; '.join(a['notes'])}")
    (OUT / "summary.md").write_text("\n".join(L) + "\n", encoding="utf-8")
    cand = [r for r in rows if r["austin_candidate"]]
    (OUT / "austin_candidates.json").write_text(json.dumps(
        {"written": s["written"], "rule": "class has an H (or E) id of the frozen list, ALPS lists a law of the class as "
                                          "NO_FINITE_MODEL (admissible: machine-checked proof that every finite model is "
                                          "trivial, per the ALPS paper), and a nontrivial model of the class is accepted "
                                          "by an exact checker (clause6, p8.kb9 completion, or a Lean file on record); "
                                          "no alarm",
         "rows": [{"ids": r["ids"], "law": r["law"], "alps_status": r["alps_status"], "best_state": r["best_state"],
                   "methods": r["methods"], "masks": r["masks"], "proposers": r["proposers"],
                   "lora_component": r["lora_component"], "heldout": r["heldout"], "evidence": r["evidence"]}
                  for r in cand]}, indent=1, ensure_ascii=False), encoding="utf-8")
    M = [f"# Austin classification candidates (H entries; generated {s['written']})", "",
         "Rule: an H id of the frozen list; ALPS NO_FINITE_MODEL in the class; a nontrivial model accepted by an exact "
         "checker; no alarm. 'Candidate' is not a claim: novelty (A7) and kernel status are separate columns.", "",
         "| H ids | law | best state | methods | proposers | LoRA component |", "|---|---|---|---|---|---|"]
    for r in cand:
        M.append(f"| {' '.join(r['ids']['H'] + r['ids']['E'])} | `{r['law']}` | {r['best_state']} | {', '.join(r['methods'])} | "
                 f"{'; '.join(r['proposers'])} | {r['lora_component']} |")
    (OUT / "austin_candidates.md").write_text("\n".join(M) + "\n", encoding="utf-8")


# ---------------------------------------------------------------- re-verification: worker
def _run_task(t: dict) -> dict:
    """one check, in a worker process; returns the result record (without timing)"""
    from protected.phase5.terms5 import parse_law
    C, D = _clause_mods()
    if t["kind"] == "c6":
        L = parse_law(t["law_or"])
        P = D.parse_program(t["program"], D.nvars(L))
        ok, info = C.check_law(L, P, max_branches=t["max_branches"], depth=t["depth"])
        return {"status": "done", "ok": bool(ok), "info": str(info)[:300]}
    from p8 import clausever as CV
    rep = CV.run(t["law_or"], t["program"], t["trials"], t["seed"], max_nodes=t["max_nodes"])
    keep = {"verdict": rep["verdict"], "output_determined_by_inputs": rep.get("output_determined_by_inputs"),
            "cycles": rep.get("cycles"), "model_pairs_evaluated": rep.get("model_pairs_evaluated"),
            "model_pairs_fired": rep.get("model_pairs_fired"), "cv_secs": rep.get("secs")}
    for part in ("exhaustive_small", "random_adversarial", "targeted_inner"):
        keep[part] = rep.get(part)
    return {"status": "done", **keep}


PRIORITY = {"low": True}               # below-normal worker (default); --priority normal keeps the default class


def _worker_main(conn, low=True):
    if low:
        try:
            from p8.common import low_priority
            low_priority()
        except Exception:                                         # noqa: BLE001
            pass
    sys.setrecursionlimit(20000)
    while True:
        try:
            t = conn.recv()
        except EOFError:
            return
        if t is None:
            return
        c0, w0 = time.process_time(), time.time()
        try:
            r = _run_task(t)
        except Exception as e:                                    # noqa: BLE001 - an error is a result, recorded
            r = {"status": "error", "error": repr(e)[:300]}
        r.update({"task": t["task"], "kind": t["kind"], "cpu": round(time.process_time() - c0, 3),
                  "wall": round(time.time() - w0, 3), "settings": t["settings_key"], "pid": os.getpid()})
        conn.send(r)


def proc_cpu(handle):
    """user + kernel CPU seconds of a process (Windows handle), or None"""
    if not hasattr(__import__("ctypes"), "windll") or handle is None:
        return None
    import ctypes
    from ctypes import wintypes

    class FT(ctypes.Structure):
        _fields_ = [("lo", wintypes.DWORD), ("hi", wintypes.DWORD)]
    k = ctypes.windll.kernel32
    k.GetProcessTimes.argtypes = [wintypes.HANDLE] + [ctypes.POINTER(FT)] * 4
    k.GetProcessTimes.restype = wintypes.BOOL
    c, e, kt, ut = FT(), FT(), FT(), FT()
    if not k.GetProcessTimes(wintypes.HANDLE(handle), ctypes.byref(c), ctypes.byref(e), ctypes.byref(kt), ctypes.byref(ut)):
        return None
    return (((kt.hi << 32) | kt.lo) + ((ut.hi << 32) | ut.lo)) / 1e7


class Slot:
    def __init__(self, ctx):
        self.ctx = ctx
        self.proc = None
        self.conn = None
        self.task = None
        self.t0 = None
        self.cpu0 = None

    def ensure(self):
        if self.proc is None or not self.proc.is_alive():
            a, b = self.ctx.Pipe()
            self.proc = self.ctx.Process(target=_worker_main, args=(b, PRIORITY["low"]), daemon=True)
            self.proc.start()
            b.close()                      # the child's end lives in the child only: a dead worker gives EOF at once
            self.conn = a

    def cpu(self):
        return proc_cpu(getattr(self.proc, "sentinel", None)) if self.proc is not None else None

    def used(self):
        """(CPU seconds, wall seconds) of the current task so far; CPU falls back to wall when unavailable"""
        w = time.time() - self.t0
        c = self.cpu()
        return (w if c is None or self.cpu0 is None else c - self.cpu0), w

    def send(self, t):
        self.ensure()
        self.task = t
        self.t0 = time.time()
        self.cpu0 = self.cpu()
        self.conn.send(t)

    def kill(self):
        try:
            self.proc.terminate()
            self.proc.join(5)
        except Exception:                                         # noqa: BLE001
            pass
        self.proc = None
        self.conn = None
        self.task = None

    def stop(self):
        if self.proc is not None and self.proc.is_alive():
            try:
                self.conn.send(None)
                self.proc.join(5)
            except Exception:                                     # noqa: BLE001
                pass
            if self.proc.is_alive():
                self.kill()


def make_queue(tasks: list, done: set, kinds=("c6", "cv")) -> list:
    q = []
    skey = json.dumps(settings(), sort_keys=True)
    for kind in kinds:
        for t in tasks:
            if (t["task"], kind) in done:
                continue
            m = {"task": t["task"], "kind": kind, "law_or": t["law_or"], "program": t["program"],
                 "settings_key": hashlib.sha256(skey.encode()).hexdigest()[:12]}
            if kind == "c6":
                m.update(max_branches=C6_MAX_BRANCHES, depth=C6_DEPTH)
            else:
                m.update(trials=CV_TRIALS, seed=CV_SEED, max_nodes=t["cv_max_nodes"])
            q.append(m)
    return q


def run_queue(queue: list, out: Path, workers: int, budget_cpu: float, label: str, session_cap: float,
              ledger: Path, max_tasks: int = 0, max_wall: float = 3600.0) -> dict:
    import multiprocessing as mp
    from multiprocessing.connection import wait
    from p8.common import on_ac, low_priority
    if PRIORITY["low"]:
        low_priority()
    ctx = mp.get_context("spawn")
    slots = [Slot(ctx) for _ in range(max(1, workers))]
    used_before = session_used(label, out)
    used = 0.0
    n_done = 0
    stop_reason = None
    started = now()
    w0 = time.time()
    counts = Counter()
    try:
        while True:
            if not on_ac():
                stop_reason = "on battery"
                break
            for s in slots:
                if s.task is None and queue and stop_reason is None:
                    if time.time() - w0 > max_wall:
                        stop_reason = "wall limit reached"
                    elif used >= budget_cpu:
                        stop_reason = "budget reached"
                    elif used_before + used >= session_cap:
                        stop_reason = "session cap reached"
                    elif max_tasks and n_done + sum(1 for x in slots if x.task) >= max_tasks:
                        stop_reason = "max tasks"
                    else:
                        s.send(queue.pop(0))
            busy = [s for s in slots if s.task is not None]
            if not busy:
                if not queue and stop_reason is None:
                    stop_reason = "queue empty"
                break
            ready = wait([s.conn for s in busy], timeout=1.0)
            for s in busy:
                if s.conn in ready:
                    try:
                        r = s.conn.recv()
                    except EOFError:
                        r = {"task": s.task["task"], "kind": s.task["kind"], "status": "error", "error": "worker died",
                             "cpu": round(time.time() - s.t0, 3), "wall": round(time.time() - s.t0, 3),
                             "settings": s.task["settings_key"]}
                        s.kill()
                    r["written"] = now()
                    r["session"] = label
                    _append(out, r)
                    used += float(r.get("cpu") or 0)
                    n_done += 1
                    counts[(r["kind"], _c6_label(r) if r["kind"] == "c6" else _cv_label(r))] += 1
                    if s.proc is not None:
                        s.task = None
                else:
                    cu, wa = s.used()
                    lim = TIMEOUT[s.task["kind"]]
                    if cu > lim or wa > max(600.0, WALL_FACTOR * lim):
                        r = {"task": s.task["task"], "kind": s.task["kind"], "status": "timeout", "cpu": round(cu, 3),
                             "wall": round(wa, 3), "limit_cpu": lim, "settings": s.task["settings_key"],
                             "written": now(), "session": label}
                        s.kill()
                        _append(out, r)
                        used += cu
                        n_done += 1
                        counts[(r["kind"], "timeout")] += 1
    finally:
        for s in slots:
            s.stop()
    rec = {"label": label, "started": started, "ended": now(), "wall": round(time.time() - w0, 1), "workers": len(slots),
           "cpu_tasks": round(used, 1), "tasks_done": n_done, "stop": stop_reason, "left_in_queue": len(queue),
           "results": {f"{k[0]} {k[1]}": v for k, v in sorted(counts.items())}, "settings": settings(),
           "code_sha256": code_hashes()}
    _append(ledger, rec)
    return rec


def _append(p: Path, r: dict):
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open("a", encoding="utf-8") as f:
        f.write(json.dumps(r, ensure_ascii=False) + "\n")


def session_used(label: str, results: Path) -> float:
    """CPU seconds of every check recorded under this session label (per-task records, so a stopped run still counts;
    records without a label belong to DEFAULT_SESSION; a wall-limited timeout counts its wall seconds)"""
    if not results.exists():
        return 0.0
    return sum(float(r.get("cpu") or 0) for _, r in jl(results) if r.get("session", DEFAULT_SESSION) == label)


# ---------------------------------------------------------------- commands
def cmd_build(a):
    build()
    return 0


def cmd_verify(a):
    from p8.common import on_ac
    if not on_ac():
        print("on battery: not starting")
        return 2
    build(verbose=False)
    prov = jload(VER / "tasks.json")
    assert prov["settings"] == settings(), "settings changed since the task list was written"
    out = VER / "reverify.jsonl"
    done = set()
    if out.exists():
        for _, r in jl(out):
            if r.get("status") in ("done", "error") or (r.get("status") == "timeout" and not a.retry_timeouts):
                done.add((r["task"], r["kind"]))
    tasks = prov["tasks"]
    if a.only_group is not None:
        tasks = [t for t in tasks if t["group"] in a.only_group]
    kinds = tuple(a.kinds.split(","))
    queue = make_queue(tasks, done, kinds)
    print(f"{now()}  verify: {len(queue)} checks queued ({kinds}); budget {a.budget_cpu} CPU s; session '{a.session}' "
          f"used {session_used(a.session, out):.1f} of cap {a.session_cap}", flush=True)
    rec = run_queue(queue, out, a.workers, a.budget_cpu, a.session, a.session_cap, VER / "cpu_ledger.jsonl", a.max_tasks,
                    a.max_wall)
    print(json.dumps(rec), flush=True)
    build(verbose=True)
    return 0


def cmd_calib(a):
    """the same pipeline on NON-TARGET certified programs (firewall applied)"""
    from p8.common import firewall_keys, on_ac
    if not on_ac():
        print("on battery: not starting")
        return 2
    T = _terms()
    bad = firewall_keys()
    lists = Lists()
    rows = jload(LAB / "runs8" / "clause" / "rows_clause.json")
    pick, seen = [], set()
    for r in sorted(rows, key=lambda r: hashlib.sha256((r["law"] + r["target"]).encode()).hexdigest()):
        k = ckey(r["law"])
        if k in bad or k in lists.by_class or k in seen:
            continue
        seen.add(k)
        law_or = T.show_law(T.parse_law(r["law"]))
        nv = 1 + max(T.variables(T.parse_law(law_or)[1]) | {0})
        pick.append({"task": task_id(law_or, r["target"]), "law_or": law_or, "program": r["target"], "nvars": nv,
                     "cv_max_nodes": cv_max_nodes(nv), "class_key": k,
                     "method": classify_program(r["law"], "law", r["target"])})
        if len(pick) >= a.n:
            break
    out = OUT / "calib.jsonl"
    done = set()
    if out.exists():
        for _, r in jl(out):
            done.add((r["task"], r["kind"]))
    with (OUT / "calib_tasks.json").open("w", encoding="utf-8") as f:
        json.dump({"written": now(), "settings": settings(), "tasks": pick}, f, indent=1, ensure_ascii=False)
    queue = make_queue(pick, done)
    print(f"{now()}  calib: {len(pick)} non-target programs, {len(queue)} checks queued", flush=True)
    rec = run_queue(queue, out, a.workers, a.budget_cpu, "calib", 1e9, OUT / "calib_cpu.jsonl")
    print(json.dumps(rec), flush=True)
    return cmd_calib_table(a)


def cmd_calib_table(a):
    out = OUT / "calib.jsonl"
    if not out.exists():
        return 0
    tasks = {t["task"]: t for t in jload(OUT / "calib_tasks.json")["tasks"]}
    res = defaultdict(dict)
    for _, r in jl(out):
        res[r["task"]][r["kind"]] = r
    print("| nvars | method | programs | clause6 accept | c6 CPU s mean / max | clausever verdicts | cv CPU s mean / max |")
    print("|---|---|---|---|---|---|---|")
    grp = defaultdict(list)
    for tid, t in tasks.items():
        grp[(t["nvars"], t["method"]["method"])].append(res.get(tid, {}))
    for (nv, m), rs in sorted(grp.items(), key=lambda x: (x[0][0], str(x[0][1]))):
        c6 = [r["c6"] for r in rs if "c6" in r]
        cv = [r["cv"] for r in rs if "cv" in r]
        acc = sum(1 for r in c6 if r.get("ok"))
        c6c = [float(r["cpu"]) for r in c6]
        cvc = [float(r["cpu"]) for r in cv]
        verd = Counter(_cv_label(r) for r in cv)
        print(f"| {nv} | {m} | {len(rs)} | {acc}/{len(c6)} | {_mm(c6c)} | {dict(verd)} | {_mm(cvc)} |")
    allc6 = [float(r["c6"]["cpu"]) for r in res.values() if "c6" in r]
    allcv = [float(r["cv"]["cpu"]) for r in res.values() if "cv" in r]
    print(f"total: c6 {len(allc6)} checks {sum(allc6):.1f} CPU s; cv {len(allcv)} checks {sum(allcv):.1f} CPU s")
    return 0


def _mm(xs):
    return f"{sum(xs) / len(xs):.2f} / {max(xs):.2f}" if xs else "-"


def cmd_status(a):
    prov = jload(VER / "tasks.json") if (VER / "tasks.json").exists() else {"tasks": []}
    rv = load_reverify()
    tasks = prov["tasks"]
    for kind in ("c6", "cv"):
        lab = _c6_label if kind == "c6" else _cv_label
        c = Counter(lab(rv.get(t["task"], {}).get(kind)).split(":")[0] for t in tasks)
        g = defaultdict(Counter)
        for t in tasks:
            g[t["group"]][lab(rv.get(t["task"], {}).get(kind)).split(":")[0]] += 1
        print(f"{kind}: {dict(c)}   by group: { {k: dict(v) for k, v in sorted(g.items())} }")
    led = VER / "cpu_ledger.jsonl"
    if led.exists():
        per = defaultdict(float)
        for _, r in jl(led):
            per[r["label"]] += float(r.get("cpu_tasks") or 0)
            print(f"  run {r['started']} .. {r['ended']}  label {r['label']}  workers {r['workers']}  cpu {r['cpu_tasks']}  "
                  f"tasks {r['tasks_done']}  stop {r['stop']}  left {r['left_in_queue']}")
        print("CPU seconds per session label (run records):", dict(per))
    f = VER / "reverify.jsonl"
    if f.exists():
        per2 = defaultdict(float)
        for _, r in jl(f):
            per2[r.get("session", DEFAULT_SESSION)] += float(r.get("cpu") or 0)
        print("CPU seconds per session label (per-task records, used for the cap):", {k: round(v, 1) for k, v in per2.items()})
    # CPU of the done tasks, by kind and nvars
    tv = {t["task"]: t for t in tasks}
    agg = defaultdict(list)
    f = VER / "reverify.jsonl"
    if f.exists():
        for _, r in jl(f):
            t = tv.get(r["task"])
            if t:
                agg[(r["kind"], t["nvars"])].append(float(r.get("cpu") or 0))
    for k, xs in sorted(agg.items()):
        print(f"  {k[0]} nvars {k[1]}: {len(xs)} checks, CPU s mean {sum(xs) / len(xs):.3f}, max {max(xs):.2f}, "
              f"sum {sum(xs):.1f}")
    return 0


def cmd_table(a):
    s = build(verbose=False)
    print((OUT / "summary.md").read_text(encoding="utf-8"))
    print(json.dumps({k: s[k] for k in ("reverify", "austin_candidates", "lora_component_classes")}, indent=1))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["build", "verify", "calib", "calib_table", "status", "table"])
    ap.add_argument("--budget-cpu", type=float, default=300.0, help="CPU seconds of checks in this invocation")
    ap.add_argument("--session", default="session-2026-11-20", help="label for the session CPU cap")
    ap.add_argument("--session-cap", type=float, default=1500.0, help="CPU seconds per session label (25 min)")
    ap.add_argument("--workers", type=int, default=1, help="worker processes besides the supervisor")
    ap.add_argument("--kinds", default="c6,cv")
    ap.add_argument("--only-group", type=int, nargs="*", default=None)
    ap.add_argument("--retry-timeouts", action="store_true")
    ap.add_argument("--max-tasks", type=int, default=0)
    ap.add_argument("--max-wall", type=float, default=3600.0, help="stop dispatching after this many wall seconds")
    ap.add_argument("--n", type=int, default=40, help="calib: number of non-target programs")
    ap.add_argument("--priority", choices=["below", "normal"], default="below",
                    help="priority class of the supervisor and its workers (own processes only)")
    a = ap.parse_args(argv)
    PRIORITY["low"] = a.priority == "below"
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)

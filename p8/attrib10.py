"""Controls and attribution for the clause channel: the measurement that decides credit (swarm role E2, 2026-11-20).

Rules served (handoff/phase8/INVARIANTS.md): A7 -- credit goes to the LoRA arm only if (1) it produced the result,
(2) no matched control at the same budget produces an equal or better result, COUNTING THE LORA'S TRAINING COST
(controls: the untrained base model, the best symbolic search, retrieval of the training programs), (3) symbolic
search at 10 times the budget does not produce it; David's I6 -- one budget, one cost ledger, amortised learning is
charged once; I8 -- every reported advantage is a lower confidence bound from a frozen, pre-registered collection
evaluated on untouched data.

THE EXPERIMENT (paired; `freeze` writes eval_sets.json and prereg.json with their sha256 before any arm runs)
  units   duality classes of NON-target laws held out by the swarm's HELD-OUT RULE
          (sha256(str(class_key(parse_law(law)))).hexdigest()[0] in '0123'); no role trains on them.
  sets    D  dev HARD laws of the phase-5 pools (no finite model found, not proved trivial).  PRIMARY: its selection
             uses no arm's outcome.  Ids follow sha256 order, so every id-prefix is a simple random sample of D.
          K  held-out laws of the clause training rows (runs8/clause/rows_clause.json): answers known, but the laws were
             selected by the phase-6 symbolic arm's success, so K is biased toward that arm: SECONDARY.
          T  ALPS TRIVIAL laws: no nontrivial model exists, so every arm's yield must be exactly 0 (checker sanity).
          F  ALPS HAS_FINITE_MODEL laws: negative control for the Austin label (a model never makes them Austin).
          Excluded everywhere: the frozen open list, p8.common.firewall_keys(), runs8/sets/open_all.json and
          hard_all.json, and every ALPS class labelled OPEN, NO_FINITE_MODEL, AUSTIN_PROVEN or SATISFIABLE_ONLY.
  arms    sym    p8.clausebox.solve's symbolic part without LoRA programs: masks, then greedy repairs
                 (p8.variants.greedy, max_branches 20000, depth 2) at the default budget of 400 checker calls (and
                 35 CPU-s, run 10's --cap); when greedy exhausts its space below the budget, the lab's unguided
                 variant search (p8.variants.uniform, seed 0) spends the rest (the best symbolic search at that budget).
          sym10  the same procedure at 10x the budget (4000 calls, 350 CPU-s); sym is its truncation.
          retr   retrieval of the training programs: masks and programs of the most similar training laws (Zhang-Shasha
                 tree edit distance between right-hand sides, both orientations), exact checks in that order.
          base   the untrained base model (box): the LoRA runner with a zero-update adapter, same prompt and decoding.
          lora   the LoRA, trained only on non-held-out, non-excluded classes (runs8/swarm/E2/box/rows_clause_e2train.json).
  outcome Y = 1 iff the exact clause checker (protected.phase6.clause6.check_law) accepts a program of the law or of
          its dual within the arm's budget.  Records are ANYTIME (calls and CPU seconds at the first acceptance): one
          run gives the yield at every smaller budget.  A record stopped by a kill below the budget is CENSORED; every
          analysis imputes the outcome that is worst for the claim tested (Manski bounds) and reports both bounds.
  ledger  unit = core-second (cs).  Checker work: CPU seconds measured in the worker.  One GPU-second = kappa cs
          (machine-time model: the cores that GPU second could have kept busy; prereg kappa 28 on the box, 16 on the
          laptop; sensitivity 7, 14, 56).  Setup cost (training, model load, certification of the training rows) is
          amortised over the laws the adapter serves (I6).  The matched budget of a control on law i is the LoRA's
          charged cost on law i; the 10x arm gets ten times that.
  stats   arm X against control c on n paired laws: b = #(X ok, c not), c' = #(c ok, X not); delta = pi10 - pi01;
          LCB = CPlow(b, n) - CPup(c', n), UCB = CPup(b, n) - CPlow(c', n): exact Clopper-Pearson bounds joined by a
          union bound (finite-sample valid, conservative).  Every CP bound at alpha/(4|K|), |K| = number of controls
          in the decision (spec section 9: Bonferroni over every bound the decision reads).  SUPPORT iff every LCB >=
          margin; FALSIFY iff some UCB < margin; else INCONCLUSIVE.  Secondary: paired percentile bootstrap.

Commands (run from lab/ with PYTHONPATH = lab/compat;lab):
  python -m p8.attrib10 freeze                    frozen sets, exclusion keys and prereg (refuses to overwrite)
  python -m p8.attrib10 run --arm sym --set D [--max-minutes M] [--max-laws N]     resumable; 1 worker, hard kill
  python -m p8.attrib10 run --arm sym10 --set D --only-failures-of sym
  python -m p8.attrib10 run --arm retr --set D
  python -m p8.attrib10 check-model --arm lora --set D --proposals P.jsonl --summary S.json   exact check of raw proposals
  python -m p8.attrib10 stats                     tables and bounds -> runs8/swarm/E2/stats.json
  python -m p8.attrib10 label --result R.json [--evidence F.jsonl ...]   the A7 decision for one result
  python -m p8.attrib10 demo-r10                  the A7 decision for run 10's LoRA acceptance (H1066), from stored files
  python -m p8.attrib10 boxcmd                    law files, filtered training rows and exact box commands (model arms)
  python -m p8.attrib10 audit-train --rows F.json a training rows file against the held-out rule and the exclusions
  python -m p8.attrib10 selftest                  tests of the statistics, the tree edit distance and the label procedure

Human-written machinery used here (credit, A1): the clause DSL and checker (protected/phase6, phase 6), the variant
space and its greedy/uniform searches (p8/variants.py, phase 8), the symbolic default (p8/clausebox.py), the runner of
the model arms (p8/strix_q35.py).  This module adds the sets, the anytime driver, the retrieval control, the ledger,
the statistics and the A7 label.  It contains no construction, program or hint for any law.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import multiprocessing as mp
import os
import random
import re
import socket
import sys
import time
from pathlib import Path

from protected.phase5.terms5 import class_key, parse_law, show_law
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D
from p8 import common as K
from p8 import variants as V

OUT = Path(os.environ.get("E2_OUT") or (K.LAB / "runs8" / "swarm" / "E2"))     # E2_OUT: a scratch copy for dry runs
SETS = OUT / "eval_sets.json"
EXCL = OUT / "exclusion_keys.json"
PREREG = OUT / "prereg.json"
ARMS = OUT / "arms"
LABELS = OUT / "labels"
BOX = OUT / "box"
ROWS_DEFAULT = K.LAB / "runs8" / "clause" / "rows_clause.json"
TARGET_CPU = OUT / "target_cpu.json"
MB, DEPTH = 20000, 2
ALPS_BAD = ("OPEN", "NO_FINITE_MODEL", "AUSTIN_PROVEN", "SATISFIABLE_ONLY")
CODE_FILES = ["p8/attrib10.py", "p8/variants.py", "p8/clausebox.py", "p8/probe_depth.py", "protected/phase6/clause6.py",
              "protected/phase6/clausedsl6.py", "protected/phase5/terms5.py"]

# ---------------------------------------------------------------- the pre-registration (written once by `freeze`)
PREREG_SPEC = {
    "version": "attrib10 v1",
    "held_out_rule": "sha256(str(class_key(parse_law(law)))).hexdigest()[0] in '0123'",
    "primary_set": "D",
    "sets": {
        "D": "dev HARD laws (runs5/pools/dev_o6.json, dev_o7.json, every split), one law per duality class, held out, "
             "not excluded, clause-channel shape (x = T, at most 6 variables); ids D### in sha256(class key) order",
        "K": "classes of runs8/clause/rows_clause.json that are held out and not excluded (known answers; selected by "
             "the phase-6 symbolic arm's success: secondary, biased toward the symbolic arm)",
        "T": "ALPS TRIVIAL classes, held out, x = T shape, at most 7 operations: the first 30 in sha256 order (sanity: "
             "the yield of every arm must be exactly 0)",
        "F": "ALPS HAS_FINITE_MODEL classes, held out, x = T shape, at most 7 operations: the first 30 in sha256 order "
             "(negative control for the Austin label; clause yield descriptive)",
    },
    "exclusions": "frozen open list (research/hunt_open_list.json), p8.common.firewall_keys(), runs8/sets/open_all.json, "
                  "runs8/sets/hard_all.json, ALPS classes with status OPEN, NO_FINITE_MODEL, AUSTIN_PROVEN, SATISFIABLE_ONLY",
    "arms": {
        "sym": {"procedure": "p8.variants.greedy (masks, then greedy repairs with all/no premises, 2 extra clauses), "
                             "then p8.variants.uniform(seed 0) on the rest of the budget if greedy exhausts first",
                "max_branches": MB, "depth": DEPTH, "calls": 400, "cpu_cap_s": 35.0, "seed": 0,
                "kill": "the worker is killed when its CPU time for the law exceeds cap + max(2, cap/10) s (psutil), "
                        "or its wall time exceeds wall_kill_s; a killed record is censored at the CPU it used",
                "wall_kill_s": 600.0},
        "sym10": {"procedure": "as sym", "max_branches": MB, "depth": DEPTH, "calls": 4000, "cpu_cap_s": 350.0,
                  "wall_kill_s": 3000.0, "seed": 0},
        "retr": {"procedure": "training rows (not held out, not excluded) ranked by Zhang-Shasha tree edit distance "
                              "between right-hand sides (labels '*' and canonical variable index), both orientations "
                              "jointly, ties by sha256(law|program); per row: the row's mask transferred by post-order "
                              "position when the inner-node counts agree, then the row's program text verbatim",
                 "rows": "runs8/clause/rows_clause.json", "max_branches": MB, "depth": DEPTH, "calls": 400,
                 "cpu_cap_s": 35.0, "wall_kill_s": 600.0},
        "retr10": {"procedure": "as retr", "rows": "runs8/clause/rows_clause.json", "max_branches": MB, "depth": DEPTH,
                   "calls": 4000, "cpu_cap_s": 350.0, "wall_kill_s": 3000.0},
        "base": {"procedure": "p8.strix_q35 --task clause, adapter after one step at learning rate 0 (LoRA B = 0: the "
                              "base model exactly), prompt p8.clausebox.prompt, alphabet mask, T 1.0, top_p 0.95, "
                              "max_new 80, k = 4 + the training-cost-equivalent extra samples (see ledger)",
                 "check": "attrib10 check-model: every sample in order, law then dual, max_branches 20000, depth 2, "
                          "cpu_cap_s 35, wall_kill_s 150"},
        "lora": {"procedure": "p8.strix_q35 --task clause --adapter <trained on box/rows_clause_e2train.json>, same "
                              "prompt and decoding as base, k = 4",
                 "check": "as base"},
    },
    "outcome": "1 iff protected.phase6.clause6.check_law accepts a program of the law or of its dual within the budget",
    "ledger": {
        "unit": "core-second (cs)",
        "checker": "CPU seconds measured in the worker process (time.process_time)",
        "kappa_box_cs_per_gpu_s": 28, "kappa_laptop_cs_per_gpu_s": 16, "kappa_sensitivity": [7, 14, 28, 56],
        "setup": "training GPU-s, model load GPU-s (per run) and the certification cost of the training rows "
                 "(estimate: number of training classes x mean sym CPU-s to first acceptance on set K)",
        "amortisation_N": "the number of laws the trained adapter is run on in the campaign (primary: the laws of the "
                          "evaluation runs of that adapter); sensitivity: plus the 4,097 frozen open entries",
        "matched_budget": "control budget on law i = the LoRA's charged cost on law i (inference + checks + amortised "
                          "setup); the 10x arm gets 10 times that",
    },
    "statistics": {
        "alpha": 0.05, "margin_delta": 0.05,
        "comparison": "paired by law; b = #(X ok, c not), c' = #(c ok, X not)",
        "lcb": "CPlow(b, n; a) - CPup(c', n; a), a = alpha / (4 |K|), |K| = number of controls in the decision",
        "ucb": "CPup(b, n; a) - CPlow(c', n; a)",
        "decision": "SUPPORT iff min over controls of LCB >= margin; FALSIFY iff min over controls of UCB < margin; "
                    "else INCONCLUSIVE",
        "controls_in_Q1": ["sym@match", "retr@match", "base@match", "sym10@10x match"],
        "censoring": "worst case for the claim tested: a censored control counts as a success of the control, a "
                     "censored LoRA record as a failure of the LoRA; the other imputation is reported too",
        "bootstrap": "secondary: paired percentile bootstrap, 10,000 resamples, seed 0, one-sided level alpha",
        "analysis_set": "the longest id-prefix of the set on which every compared arm has a record (ids are in "
                        "sha256 order, so the prefix is a simple random sample)",
    },
    "a7_label": "result produced by the LoRA with verified provenance; LoRA-made iff no matched control (sym, retr, base "
                "at the LoRA's charged cost on that law) and not sym10 at 10x that cost settles the same duality class; "
                "shared if one does; control if the LoRA did not produce it; undetermined if a needed control record "
                "is missing or censored below its budget",
}


# ---------------------------------------------------------------- helpers
def now() -> str:
    return time.strftime("%Y-%m-%d %H:%M:%S")


def log(*a):
    print(time.strftime("%H:%M:%S"), *a, flush=True)


def ckey(law_text: str) -> str:
    return str(class_key(parse_law(law_text)))


def held_out_key(k: str) -> bool:
    return hashlib.sha256(k.encode()).hexdigest()[0] in "0123"


def held_out(law_text: str) -> bool:
    return held_out_key(ckey(law_text))


def shah(s: str) -> str:
    return hashlib.sha256(s.encode()).hexdigest()


def sha_file(p) -> str:
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def ops(L) -> int:
    return len(C.internal_nodes(L[1]))


def code_hashes() -> dict:
    return {f: sha_file(K.LAB / f)[:16] for f in CODE_FILES if (K.LAB / f).exists()}


def write_frozen(path: Path, obj) -> str:
    """write once; the sha256 goes next to the file"""
    if path.exists():
        raise SystemExit(f"{path} exists: frozen files are never overwritten")
    path.parent.mkdir(parents=True, exist_ok=True)
    txt = json.dumps(obj, indent=1)
    path.write_text(txt, encoding="utf-8")
    h = sha_file(path)
    path.with_suffix(".sha256").write_text(h + "  " + path.name + "\n", encoding="utf-8")
    return h


def read_frozen(path: Path) -> dict:
    h = path.with_suffix(".sha256").read_text().split()[0]
    assert sha_file(path) == h, f"{path} changed after it was frozen"
    return json.loads(path.read_text(encoding="utf-8"))


def alps_rows() -> list:
    return json.loads((K.LAB / "runs8" / "alps_status.json").read_text())["rows"]


def exclusion_reasons() -> dict:
    """class key -> first reason it is excluded from every evaluation set and from the filtered training rows"""
    out = {}
    for k in K.firewall_keys():
        out.setdefault(k, "firewall")
    for e in K.open_list()["entries"]:
        out.setdefault(ckey(e["law"]), "open_list")
    for f, tag in (("runs8/sets/open_all.json", "alps_open_set"), ("runs8/sets/hard_all.json", "hard_tier_set")):
        for s in json.loads((K.LAB / f).read_text())["laws"].values():
            out.setdefault(ckey(s), tag)
    for r in alps_rows():
        if r["status"] in ALPS_BAD:
            out.setdefault(ckey(r["law"]), "alps_" + r["status"])
    return out


def load_excl() -> dict:
    return read_frozen(EXCL)["keys"]


# ---------------------------------------------------------------- freeze
def cmd_freeze(a):
    if SETS.exists() or PREREG.exists():
        log(f"already frozen: {SETS.name} sha256 {sha_file(SETS)}; {PREREG.name} sha256 {sha_file(PREREG)}")
        read_frozen(SETS)
        read_frozen(PREREG)
        log("both files match their recorded sha256")
        return 0
    t0 = time.time()
    excl = exclusion_reasons()
    alps = {}
    for r in alps_rows():
        alps.setdefault(ckey(r["law"]), set()).add(r["status"])
    rows = json.loads(ROWS_DEFAULT.read_text())
    rows_by = {}
    for r in rows:
        rows_by.setdefault(ckey(r["law"]), []).append(r)

    def item(k, law_text, **extra):
        L = parse_law(law_text)
        return dict({"key": k, "law": show_law(L), "ops": ops(L), "nvars": D.nvars(L), "alps": sorted(alps.get(k, [])),
                     "in_train_rows": k in rows_by}, **extra)

    sets = {}
    first = {}
    for p in ("runs5/pools/dev_o6.json", "runs5/pools/dev_o7.json"):
        for r in json.loads((K.LAB / p).read_text())["laws"]:
            if r["status"] != "HARD":
                continue
            k = ckey(r["law"])
            first.setdefault(k, (Path(p).stem, r))
    Dset = []
    for k, (pool, r) in first.items():
        if held_out_key(k) and k not in excl and D.x_ok(parse_law(r["law"])):
            Dset.append(item(k, r["law"], pool=pool, split=r["split"], dev_status=r["status"]))
    Kset = []
    for k, rs in rows_by.items():
        if held_out_key(k) and k not in excl:
            law = sorted(r["law"] for r in rs)[0]
            if D.x_ok(parse_law(law)):
                Kset.append(item(k, law, known_programs=len({r["target"] for r in rs}),
                                 known_multi_clause=any(r["target"].count("=>") > 1 for r in rs)))

    def alps_set(status, n):
        cand = {}
        for r in alps_rows():
            if r["status"] != status:
                continue
            k = ckey(r["law"])
            L = parse_law(r["law"])
            if k in cand or not held_out_key(k) or (k in excl) or not D.x_ok(L) or ops(L) > 7:
                continue
            cand[k] = r["law"]
        ks = sorted(cand, key=shah)[:n]
        return [item(k, cand[k]) for k in ks]
    Tset = alps_set("TRIVIAL", 30)
    Fset = alps_set("HAS_FINITE_MODEL", 30)
    for name, lst in (("D", Dset), ("K", Kset), ("T", Tset), ("F", Fset)):
        lst.sort(key=lambda x: shah(x["key"]))
        for i, x in enumerate(lst):
            x["id"] = f"{name}{i:03d}"
        sets[name] = lst
    inputs = {f: sha_file(K.LAB / f) for f in ("runs8/alps_status.json", "research/hunt_open_list.json",
                                               "runs8/sets/open_all.json", "runs8/sets/hard_all.json",
                                               "runs8/clause/rows_clause.json", "runs5/pools/dev_o6.json",
                                               "runs5/pools/dev_o7.json")}
    hx = write_frozen(EXCL, {"written": now(), "n": len(excl), "keys": excl, "inputs": inputs})
    obj = {"written": now(), "rule": PREREG_SPEC["held_out_rule"], "inputs": inputs, "exclusion_keys_sha256": hx,
           "counts": {n: len(v) for n, v in sets.items()}, "sets": sets}
    hs = write_frozen(SETS, obj)
    pre = dict(PREREG_SPEC, written=now(), eval_sets_sha256=hs, exclusion_keys_sha256=hx, code=code_hashes())
    hp = write_frozen(PREREG, pre)
    log(f"frozen in {time.time() - t0:.0f} s: sets {obj['counts']}; exclusions {len(excl)} classes")
    log(f"eval_sets.json sha256 {hs}")
    log(f"prereg.json sha256 {hp}")
    return 0


def load_sets() -> dict:
    return read_frozen(SETS)


def load_prereg() -> dict:
    return read_frozen(PREREG)


# ---------------------------------------------------------------- the anytime search (runs in the worker process)
class _Cap(Exception):
    pass


class Anytime(V.Search):
    """p8.variants.Search with a CPU-time cap, per-call CPU accounting and progress shared with the driver"""

    def __init__(self, law, cpu_cap: float, progress=None):
        super().__init__(law, MB, DEPTH)
        self.cpu0 = time.process_time()
        self.cpu_cap = cpu_cap
        self.max_call = 0.0
        self.progress = progress

    def cpu(self) -> float:
        return time.process_time() - self.cpu0

    def check(self, o, prog):
        if self.cpu() > self.cpu_cap:
            raise _Cap()
        n0 = self.calls
        t = time.process_time()
        r = super().check(o, prog)
        if self.calls > n0:
            self.max_call = max(self.max_call, time.process_time() - t)
            if self.progress is not None:
                self.progress[0] = self.calls
                self.progress[1] = self.cpu()
        return r


def _success(s: Anytime, r, rec: dict, t0: float, extra=None):
    o, prog, kind = r[0], r[1], r[2]
    LL = s.orient[o]
    rec.update(accepted=True, kind=kind, orientation=o, program=V.text(LL, prog), clauses=len(prog),
               calls_at_success=s.calls, cpu_at_success=round(s.cpu(), 4), wall_at_success=round(time.time() - t0, 3))
    if extra:
        rec.update(extra)
    try:
        rec["concrete"] = list(C.semantic_test(LL, prog, trials=100)[:2])      # bounded sanity test, not a proof
    except Exception as e:                                                      # noqa: BLE001
        rec["concrete"] = ["error", repr(e)[:80]]


def job_sym(law_text, calls, cpu_cap, seed, progress=None):
    L = parse_law(law_text)
    t0 = time.time()
    s = Anytime(L, cpu_cap, progress)
    rec = {"accepted": False, "capped": False}
    r, phase = None, "greedy"
    try:
        r = V.greedy(s, calls)
        rec["greedy_calls"] = s.calls
        rec["greedy_exhausted"] = r is None and s.calls < calls
        if r is None and s.calls < calls:
            phase = "uniform"
            r = V.uniform(s, calls, random.Random(seed))
    except _Cap:
        rec["capped"] = True
        rec.setdefault("greedy_calls", s.calls)
    rec["phase"] = phase
    if r is not None:
        _success(s, r, rec, t0)
    rec.update(calls_total=s.calls, cpu_total=round(s.cpu(), 4), wall_total=round(time.time() - t0, 3),
               max_call_cpu=round(s.max_call, 4),
               exhausted=(r is None and not rec["capped"] and s.calls < calls))
    return rec


# ---------------------------------------------------------------- retrieval control
def _postorder(t):
    labels, lml = [], []

    def go(u):
        if isinstance(u, int):
            i = len(labels)
            labels.append(("v", u))
            lml.append(i)
            return i
        a = go(u[0])
        go(u[1])
        i = len(labels)
        labels.append(("*",))
        lml.append(lml[a])
        return i
    go(t)
    return labels, lml


def ted(t1, t2) -> int:
    """Zhang-Shasha tree edit distance (unit costs) between two binary terms; leaves labelled by variable index"""
    l1, m1 = _postorder(t1)
    l2, m2 = _postorder(t2)

    def keyroots(m):
        kr = {}
        for i, x in enumerate(m):
            kr[x] = i
        return sorted(kr.values())
    TD = [[0] * len(l2) for _ in l1]
    for i in keyroots(m1):
        for j in keyroots(m2):
            li, lj = m1[i], m2[j]
            FD = {(li - 1, lj - 1): 0}
            for x in range(li, i + 1):
                FD[(x, lj - 1)] = FD[(x - 1, lj - 1)] + 1
            for y in range(lj, j + 1):
                FD[(li - 1, y)] = FD[(li - 1, y - 1)] + 1
            for x in range(li, i + 1):
                for y in range(lj, j + 1):
                    if m1[x] == li and m2[y] == lj:
                        FD[(x, y)] = min(FD[(x - 1, y)] + 1, FD[(x, y - 1)] + 1,
                                         FD[(x - 1, y - 1)] + (0 if l1[x] == l2[y] else 1))
                        TD[x][y] = FD[(x, y)]
                    else:
                        FD[(x, y)] = min(FD[(x - 1, y)] + 1, FD[(x, y - 1)] + 1,
                                         FD[(m1[x] - 1, m2[y] - 1)] + TD[x][y])
    return TD[-1][-1]


_RETR: dict = {}


def retrieval_index(rows_path: str) -> list:
    """training rows usable by the retrieval control: not held out, not excluded; each with its mask if its program
    is a single mask clause of its law (law as written)"""
    if rows_path in _RETR:
        return _RETR[rows_path]
    excl = load_excl()
    idx = []
    for r in json.loads(Path(rows_path).read_text()):
        k = ckey(r["law"])
        if held_out_key(k) or k in excl:
            continue
        T = parse_law(r["law"])
        nv = D.nvars(T)
        try:
            prog = D.parse_program(r["target"], nv)
        except Exception:                                                         # noqa: BLE001
            continue
        mask = None
        if len(prog) == 1:
            txt = D.show_program(prog, nv)
            for m in V.all_masks(T):
                if D.show_program([C.mask_clause(T, set(m))], nv) == txt:
                    mask = tuple(m)
                    break
        idx.append({"law": r["law"], "rhs": T[1], "n_inner": V.n_inner(T), "prog": r["target"], "mask": mask,
                    "tie": shah(r["law"] + "|" + r["target"])})
    _RETR[rows_path] = idx
    return idx


def retrieval_stream(s: V.Search, idx: list):
    order = []
    for o, L in s.orient.items():
        if not D.x_ok(L):
            continue
        for e in idx:
            order.append((ted(L[1], e["rhs"]), e["tie"], o, e))
    order.sort(key=lambda z: (z[0], z[1], z[2]))
    for d, _, o, e in order:
        L = s.orient[o]
        if e["mask"] is not None and V.n_inner(L) == e["n_inner"]:
            yield o, [C.mask_clause(L, set(e["mask"]))], "retr-mask", d, e["law"]
        try:
            prog = D.parse_program(e["prog"], D.nvars(L))
        except Exception:                                                         # noqa: BLE001
            continue
        yield o, prog, "retr-program", d, e["law"]


def job_retr(law_text, calls, cpu_cap, rows_path, progress=None):
    idx = retrieval_index(rows_path)                    # setup (once per worker): not charged to the law
    L = parse_law(law_text)
    t0 = time.time()
    s = Anytime(L, cpu_cap, progress)                   # the ranking (matching) is charged to the law
    rec = {"accepted": False, "capped": False, "train_rows_used": len(idx)}
    r = None
    tried = 0
    try:
        for o, prog, kind, d, src in retrieval_stream(s, idx):
            if s.calls >= calls:
                break
            tried += 1
            ok, _ = s.check(o, prog)
            if ok:
                r = (o, prog, kind)
                _success(s, r, rec, t0, {"ted": d, "source_law": src})
                break
    except _Cap:
        rec["capped"] = True
    rec.update(candidates_tried=tried, calls_total=s.calls, cpu_total=round(s.cpu(), 4),
               wall_total=round(time.time() - t0, 3), max_call_cpu=round(s.max_call, 4),
               exhausted=(r is None and not rec["capped"] and s.calls < calls))
    return rec


# ---------------------------------------------------------------- model arms: exact check of raw proposals
MASK_RE = re.compile(r"^\s*([LD]):([01]+)\s*$")


def _sample_programs(s: V.Search, tx: str):
    """a sample is either a program text (tried in the law and in its dual) or, in the swarm's MASK FORMAT
    '<o>:<bits>', a mask of the law (o = L) or of its dual (o = D) over clause6.internal_nodes(rhs)[:-1] in post-order"""
    m = MASK_RE.match(str(tx))
    if m:
        o = "law" if m.group(1) == "L" else "dual"
        LL = s.orient[o]
        bits = m.group(2)
        if len(bits) == V.n_inner(LL):
            yield o, [C.mask_clause(LL, {i for i, b in enumerate(bits) if b == "1"})]
        return
    for o in ("law", "dual"):
        LL = s.orient[o]
        try:
            yield o, D.parse_program(tx, D.nvars(LL))
        except Exception:                                                         # noqa: BLE001
            continue


def job_model(law_text, samples, cpu_cap, progress=None):
    L = parse_law(law_text)
    t0 = time.time()
    s = Anytime(L, cpu_cap, progress)
    rec = {"accepted": False, "capped": False, "samples": len(samples), "parsed": 0}
    r = None
    try:
        for i, tx in enumerate(samples):
            first = True
            for o, prog in _sample_programs(s, tx):
                rec["parsed"] += first
                first = False
                ok, _ = s.check(o, prog)
                if ok:
                    r = (o, prog, "model")
                    _success(s, r, rec, t0, {"sample": i})
                    break
            if r is not None:
                break
    except _Cap:
        rec["capped"] = True
    rec.update(calls_total=s.calls, cpu_total=round(s.cpu(), 4), wall_total=round(time.time() - t0, 3),
               max_call_cpu=round(s.max_call, 4), exhausted=(r is None and not rec["capped"]))
    return rec


def job_warm_retr(rows_path, progress=None):
    t = time.process_time()
    idx = retrieval_index(rows_path)
    return {"rows": len(idx), "with_mask": sum(e["mask"] is not None for e in idx), "cpu": round(time.process_time() - t, 3)}


JOBS = {"sym": job_sym, "retr": job_retr, "model": job_model, "warm_retr": job_warm_retr}


def cpu_kill_of(cap: float) -> float:
    return cap + max(2.0, cap / 10.0)


# ---------------------------------------------------------------- driver: one worker process, hard wall-clock kill
def _worker(conn, progress):
    # E2_PRIORITY=normal: the swarm's 20 agents run at normal priority, where a below-normal worker starves (13:05:
    # 0.22 CPU-s in 10 s at 100 % load); default below normal, the lab's convention for long jobs
    if os.environ.get("E2_PRIORITY", "below") == "below":
        K.low_priority()
    sys.setrecursionlimit(20000)
    while True:
        msg = conn.recv()
        if msg is None:
            break
        kind, args = msg
        try:
            rec = JOBS[kind](*args, progress=progress)
        except Exception as e:                                                    # noqa: BLE001
            rec = {"accepted": False, "error": repr(e)[:300]}
        conn.send(rec)


class Worker:
    def __init__(self):
        self.ctx = mp.get_context("spawn")
        self._start()

    def _start(self):
        self.progress = self.ctx.RawArray("d", 2)
        self.conn, child = self.ctx.Pipe()
        self.proc = self.ctx.Process(target=_worker, args=(child, self.progress), daemon=True)
        self.proc.start()

    def _cpu(self) -> float:
        try:
            import psutil
            t = psutil.Process(self.proc.pid).cpu_times()
            return float(t.user + t.system)
        except Exception:                                                         # noqa: BLE001
            return float("nan")

    def run(self, kind, args, wall, cpu_kill=None):
        """send one job; kill the worker when its CPU time for this job exceeds cpu_kill (load-independent) or its
        wall time exceeds wall.  A killed job is reported censored at the CPU time it used."""
        self.progress[0] = 0
        self.progress[1] = 0
        t0 = time.time()
        c0 = self._cpu()
        self.conn.send((kind, args))
        why = None
        while True:
            if self.conn.poll(0.5):
                return self.conn.recv()
            used = self._cpu() - c0
            if cpu_kill is not None and used == used and used > cpu_kill:
                why = "cpu"
                break
            if time.time() - t0 > wall:
                why = "wall"
                break
        calls = int(self.progress[0])
        used = self._cpu() - c0
        self.proc.terminate()
        self.proc.join(10)
        self._start()
        return {"accepted": False, "killed": why, "capped": True, "exhausted": False, "calls_total": calls,
                "cpu_total": round(used if used == used else float(self.progress[1]), 4),
                "wall_total": round(time.time() - t0, 3)}

    def close(self):
        try:
            self.conn.send(None)
            self.proc.join(10)
        except Exception:                                                         # noqa: BLE001
            pass
        if self.proc.is_alive():
            self.proc.terminate()


def _done_ids(path: Path) -> dict:
    if not path.exists():
        return {}
    out = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            r = json.loads(line)
            out[r["id"]] = r
    return out


def _target_guard(items, allow: bool):
    """target laws (any excluded class) are refused unless --targets-ok; then a 25 CPU-minute session cap applies"""
    excl = load_excl()
    tgt = [x for x in items if x["key"] in excl]
    if tgt and not allow:
        raise SystemExit(f"{len(tgt)} laws are in excluded (target) classes: refused (use --targets-ok with fixed settings)")
    return len(tgt)


def _target_cpu_spent() -> float:
    return json.loads(TARGET_CPU.read_text())["cpu_s"] if TARGET_CPU.exists() else 0.0


def _add_target_cpu(x: float):
    TARGET_CPU.parent.mkdir(parents=True, exist_ok=True)
    TARGET_CPU.write_text(json.dumps({"cpu_s": round(_target_cpu_spent() + x, 3), "updated": now()}))


def _items(a) -> tuple:
    if a.laws_file:
        raw = json.loads(Path(a.laws_file).read_text())
        items = [{"id": x["id"], "law": show_law(parse_law(x["law"])), "key": ckey(x["law"])} for x in raw]
        return items, Path(a.laws_file).stem
    return load_sets()["sets"][a.set], a.set


def _priority():
    if os.environ.get("E2_PRIORITY", "below") == "below":
        K.low_priority()


def cmd_run(a):
    if not K.on_ac():
        log("on battery: not starting")
        return 2
    _priority()
    pre = load_prereg()
    items, tag = _items(a)
    n_tgt = _target_guard(items, a.targets_ok)
    excl = load_excl()
    if a.arm == "symx":
        # the symbolic procedure at a budget given by the registered matched-budget rule (b_i or 10 b_i of the ledger),
        # for the laws a label or a decision needs; same procedure and seed as sym/sym10, so the same search path
        if not getattr(a, "cpu_cap", 0):
            raise SystemExit("--arm symx needs --cpu-cap (the matched budget in cs from the ledger)")
        spec = dict(pre["arms"]["sym10"], calls=int(getattr(a, "calls", 0) or 10 ** 9), cpu_cap_s=float(a.cpu_cap),
                    wall_kill_s=max(3000.0, 4.0 * float(a.cpu_cap)), rule="matched-budget rule of prereg.ledger")
    else:
        spec = pre["arms"][a.arm]
    out = ARMS / f"{a.arm}_{tag}.jsonl"
    out.parent.mkdir(parents=True, exist_ok=True)
    done = _done_ids(out)
    base_recs = _done_ids(ARMS / f"{a.only_failures_of}_{tag}.jsonl") if a.only_failures_of else {}
    prov = {"started": now(), "arm": a.arm, "set": tag, "spec": spec, "prereg_sha256": sha_file(PREREG),
            "eval_sets_sha256": sha_file(SETS), "code": code_hashes(), "host": socket.gethostname(), "pid": os.getpid(),
            "argv": sys.argv[1:], "target_laws": n_tgt}
    with (ARMS / f"{a.arm}_{tag}.prov.jsonl").open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(prov) + "\n")
    todo = [x for x in items if x["id"] not in done]
    if a.max_laws:
        todo = todo[:a.max_laws]
    log(f"{a.arm} on {tag}: {len(done)} done, {len(todo)} to run this call (spec {spec.get('calls')} calls, "
        f"{spec.get('cpu_cap_s')} CPU-s, kill at {spec.get('wall_kill_s')} s wall)")
    t_end = time.time() + a.max_minutes * 60
    w = None
    n_ok = n = 0
    try:
        with out.open("a", encoding="utf-8") as fh:
            for x in todo:
                if time.time() > t_end:
                    log("time box reached: stopping (resumable)")
                    break
                if not K.on_ac():
                    log("on battery: stopping (resumable)")
                    break
                if n_tgt and _target_cpu_spent() > 25 * 60:
                    log("25 CPU-minute cap on target laws reached: stopping")
                    break
                b = base_recs.get(x["id"])
                if b is not None and (b.get("accepted") or b.get("exhausted")):
                    # anytime: the larger budget follows the same deterministic search path (same seed), so a success
                    # or an exhaustion under the smaller budget is the result under the larger one
                    rec = {k: v for k, v in b.items() if k not in ("arm", "started", "id", "key", "law")}
                    rec["derived_from"] = a.only_failures_of
                else:
                    if w is None:
                        w = Worker()
                        if a.arm in ("retr", "retr10"):
                            log("retrieval index:", w.run("warm_retr", (str(K.LAB / spec["rows"]),), 900))
                    if a.arm in ("sym", "sym10", "symx"):
                        args = (x["law"], spec["calls"], spec["cpu_cap_s"], spec["seed"])
                        kind = "sym"
                    elif a.arm in ("retr", "retr10"):
                        args = (x["law"], spec["calls"], spec["cpu_cap_s"], str(K.LAB / spec["rows"]))
                        kind = "retr"
                    else:
                        raise SystemExit(f"arm {a.arm} is not a CPU arm (use check-model)")
                    rec = w.run(kind, args, spec["wall_kill_s"], cpu_kill_of(spec["cpu_cap_s"]))
                    if x["key"] in excl:
                        _add_target_cpu(rec.get("cpu_total", 0.0))
                rec.update(id=x["id"], key=x["key"], law=x["law"], arm=a.arm, started=now())
                fh.write(json.dumps(rec) + "\n")
                fh.flush()
                n += 1
                n_ok += bool(rec.get("accepted"))
                log(f"{x['id']} {'OK ' + str(rec.get('kind')) if rec.get('accepted') else 'no'} calls {rec.get('calls_total')} "
                    f"cpu {rec.get('cpu_total')} {'KILLED' if rec.get('killed') else ''}{'capped' if rec.get('capped') and not rec.get('killed') else ''}"
                    f"{' derived' if rec.get('derived_from') else ''} | {n_ok}/{n} this call")
    finally:
        if w is not None:
            w.close()
    return 0


def cmd_run_chain(a):
    """several CPU-arm runs one after the other in THIS process (driver + one worker: two processes in all);
    --chain 'sym:K:20,retr:K:20,sym:D:150' = arm:set:max_minutes"""
    for step in a.chain.split(","):
        arm, tag, mins = step.split(":")
        if not K.on_ac():
            log("on battery: chain stops (resumable)")
            return 2
        log(f"chain step {arm} on {tag} ({mins} min)")
        ns = argparse.Namespace(arm=arm, set=tag, laws_file="", targets_ok=False, only_failures_of=a.only_failures_of,
                                max_minutes=float(mins), max_laws=0)
        cmd_run(ns)
    log("chain done")
    return 0


def _read_proposals(path: Path) -> dict:
    """id -> list of sample texts; accepts strix_q35's proposals.jsonl ({"id", "proposals"}) and proposals.json
    ({id: [...]}) and the generic format ({"id", "samples"})"""
    txt = path.read_text(encoding="utf-8")
    if path.suffix == ".json":
        return {k: list(v) for k, v in json.loads(txt).items()}
    out = {}
    for line in txt.splitlines():
        if line.strip():
            r = json.loads(line)
            out.setdefault(r["id"], []).extend(r.get("proposals") or r.get("samples") or [])
    return out


def cmd_check_model(a):
    """exact check of a model arm's raw proposals (written to disk by the runner before any check: A5)"""
    if not K.on_ac():
        log("on battery: not starting")
        return 2
    _priority()
    pre = load_prereg()
    items, tag = _items(a)
    n_tgt = _target_guard(items, a.targets_ok)
    props_path = Path(a.proposals)
    props = _read_proposals(props_path)
    summ = json.loads(Path(a.summary).read_text()) if a.summary else {}
    name = a.name or a.arm
    out = ARMS / f"{name}_{tag}.jsonl"
    out.parent.mkdir(parents=True, exist_ok=True)
    done = _done_ids(out)
    cap, wall = 35.0, 600.0
    prov = {"started": now(), "arm": a.arm, "name": name, "set": tag, "proposals": str(props_path),
            "proposals_sha256": sha_file(props_path), "summary": a.summary,
            "summary_sha256": sha_file(a.summary) if a.summary else None, "runner_args": summ.get("args"),
            "prereg_sha256": sha_file(PREREG), "eval_sets_sha256": sha_file(SETS), "code": code_hashes(),
            "host": socket.gethostname(), "target_laws": n_tgt, "k_first": a.k_first}
    with (ARMS / f"{name}_{tag}.prov.jsonl").open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(prov) + "\n")
    w = None
    n = n_ok = 0
    try:
        with out.open("a", encoding="utf-8") as fh:
            for x in items:
                if x["id"] in done or x["id"] not in props:
                    continue
                if not K.on_ac():
                    log("on battery: stopping (resumable)")
                    break
                xs = props[x["id"]][:a.k_first] if a.k_first else props[x["id"]]
                if a.inline:                                  # tests only: no worker process, no hard kill
                    rec = job_model(x["law"], xs, cap)
                else:
                    if w is None:
                        w = Worker()
                    rec = w.run("model", (x["law"], xs, cap), wall, cpu_kill_of(cap))
                rec.update(id=x["id"], key=x["key"], law=x["law"], arm=a.arm, name=name, started=now(),
                           proposals_sha256=prov["proposals_sha256"])
                fh.write(json.dumps(rec) + "\n")
                fh.flush()
                n += 1
                n_ok += bool(rec.get("accepted"))
                log(f"{x['id']} {'OK sample ' + str(rec.get('sample')) if rec.get('accepted') else 'no'} parsed {rec.get('parsed')}/{len(xs)} "
                    f"cpu {rec.get('cpu_total')} | {n_ok}/{n}")
    finally:
        if w is not None:
            w.close()
    missing = sum(1 for x in items if x["id"] not in props)
    log(f"checked {n} laws; {missing} laws of the set have no proposals in the file")
    return 0


# ---------------------------------------------------------------- exact statistics
def _logpmf(i, n, p):
    return math.lgamma(n + 1) - math.lgamma(i + 1) - math.lgamma(n - i + 1) + i * math.log(p) + (n - i) * math.log1p(-p)


def _logsum(xs):
    m = max(xs)
    return m + math.log(sum(math.exp(x - m) for x in xs))


def binom_cdf(k, n, p):
    """P(X <= k), X ~ Bin(n, p), summed exactly in log space"""
    if k < 0:
        return 0.0
    if k >= n:
        return 1.0
    if p <= 0:
        return 1.0
    if p >= 1:
        return 0.0
    return min(1.0, math.exp(_logsum([_logpmf(i, n, p) for i in range(0, k + 1)])))


def binom_sf(k, n, p):
    """P(X >= k)"""
    if k <= 0:
        return 1.0
    if k > n:
        return 0.0
    if p <= 0:
        return 0.0
    if p >= 1:
        return 1.0
    return min(1.0, math.exp(_logsum([_logpmf(i, n, p) for i in range(k, n + 1)])))


def cp_lower(x, n, alpha):
    """one-sided exact (Clopper-Pearson) lower bound: the p with P(X >= x; p) = alpha"""
    if n == 0 or x <= 0:
        return 0.0
    if x >= n:
        return alpha ** (1.0 / n)
    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if binom_sf(x, n, mid) > alpha:
            hi = mid
        else:
            lo = mid
    return lo


def cp_upper(x, n, alpha):
    """one-sided exact upper bound: the p with P(X <= x; p) = alpha"""
    if n == 0 or x >= n:
        return 1.0
    if x <= 0:
        return 1.0 - alpha ** (1.0 / n)
    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if binom_cdf(x, n, mid) > alpha:
            lo = mid
        else:
            hi = mid
    return hi


def paired_bounds(pairs, alpha_each):
    """pairs: list of (y_X, y_c) in {0,1}.  Returns counts, delta-hat and the union-bound LCB/UCB of
    delta = P(X ok, c not) - P(c ok, X not)"""
    n = len(pairs)
    b = sum(1 for x, y in pairs if x and not y)
    c = sum(1 for x, y in pairs if y and not x)
    both = sum(1 for x, y in pairs if x and y)
    if n == 0:
        return {"n": 0}
    return {"n": n, "both": both, "x_only": b, "c_only": c, "neither": n - b - c - both,
            "yield_x": round((b + both) / n, 4), "yield_c": round((c + both) / n, 4), "delta_hat": round((b - c) / n, 4),
            "lcb": round(cp_lower(b, n, alpha_each) - cp_upper(c, n, alpha_each), 4),
            "ucb": round(cp_upper(b, n, alpha_each) - cp_lower(c, n, alpha_each), 4), "alpha_each_bound": alpha_each}


def boot_lcb(pairs, alpha, B=10000, seed=0):
    n = len(pairs)
    if n == 0:
        return None
    d = [int(x) - int(y) for x, y in pairs]
    try:
        import numpy as np
        rng = np.random.default_rng(seed)
        arr = np.array(d)
        means = arr[rng.integers(0, n, size=(B, n))].mean(axis=1)
        means.sort()
        return round(float(means[int(math.floor(alpha * B))]), 4)
    except ImportError:
        rng = random.Random(seed)
        means = sorted(sum(d[rng.randrange(n)] for _ in range(n)) / n for _ in range(B))
        return round(means[int(math.floor(alpha * B))], 4)


# ---------------------------------------------------------------- outcome of a record at a budget
def status_at(r, calls=None, cpu=None) -> str:
    """'ok' | 'fail' | 'cens' | 'missing' for an anytime record at a budget (calls and/or CPU seconds)"""
    if r is None:
        return "missing"
    if r.get("accepted"):
        c_ok = calls is None or (r.get("calls_at_success") is not None and r["calls_at_success"] <= calls)
        t_ok = cpu is None or (r.get("cpu_at_success") is not None and r["cpu_at_success"] <= cpu)
        return "ok" if (c_ok and t_ok) else "fail"
    if r.get("exhausted"):
        return "fail"
    reached = (calls is not None and r.get("calls_total", 0) >= calls) or (cpu is not None and r.get("cpu_total", 0) >= cpu)
    return "fail" if reached else "cens"


def outcome(st: str, worst_for: str) -> int:
    """imputation of a censored/missing outcome: worst for the claim.  worst_for='x' (the arm under test): 0;
    worst_for='c' (a control): 1"""
    if st == "ok":
        return 1
    if st == "fail":
        return 0
    return 0 if worst_for == "x" else 1


# ---------------------------------------------------------------- cost ledger (I6)
def ledger_model(summary: dict, train_summary: dict | None, n_laws_run: int, n_amort: int, kappa: float,
                 data_cert_cs: float = 0.0) -> dict:
    """per-law charged cost (cs) of a model arm from the runner's summary.json files"""
    p = summary.get("propose", {})
    laws = max(1, int(p.get("laws", n_laws_run) or n_laws_run))
    gen = float(p.get("gen_secs", 0.0))
    load = float(summary.get("load_secs", 0.0))
    tr = 0.0
    tr_load = 0.0
    if train_summary is not None:
        tr = float(train_summary.get("train", {}).get("secs", 0.0))
        tr_load = float(train_summary.get("load_secs", 0.0))
    elif isinstance(summary.get("train"), dict) and "secs" in summary["train"]:
        tr = float(summary["train"]["secs"])
    per = {"gen_gpu_s_per_law": gen / laws, "load_gpu_s_per_law": load / laws,
           "train_gpu_s": tr + tr_load, "n_amort": n_amort, "kappa": kappa, "data_cert_cs": data_cert_cs}
    per["inference_cs_per_law"] = kappa * (per["gen_gpu_s_per_law"] + per["load_gpu_s_per_law"])
    per["setup_cs_per_law"] = (kappa * per["train_gpu_s"] + data_cert_cs) / max(1, n_amort)
    per["charged_cs_per_law_excl_checks"] = per["inference_cs_per_law"] + per["setup_cs_per_law"]
    return {k: (round(v, 4) if isinstance(v, float) else v) for k, v in per.items()}


def cmd_ledger(a):
    """I6: the per-law charged cost (cs) of the LoRA arm on a set, from the runner's summary.json files of its runs on
    that set (--run-summary, repeatable), the training run's summary.json (--train-summary) and the exact checks of
    its proposals (arms/<name>_<set>.jsonl).  Also the base arm's extra samples (the training-cost equivalent).
    Writes runs8/swarm/E2/ledger_<set>.json (read by `stats`)."""
    pre = load_prereg()
    kappa = a.kappa or pre["ledger"]["kappa_box_cs_per_gpu_s"]
    items = load_sets()["sets"][a.set]
    name = a.name or "lora"
    lora = _arm_recs(name, a.set)
    summ = [json.loads(Path(s).read_text()) for s in (a.run_summary or [])]
    if not summ:
        raise SystemExit("--run-summary (the runner's summary.json of each LoRA run on this set) is required")
    train = json.loads(Path(a.train_summary).read_text()) if a.train_summary else None

    def gen_of(s):
        """GPU seconds and law count of one proposing run: strix_q35's propose.{gen_secs, laws}; other runners may
        write infer.{secs, laws} or top-level gen_secs/infer_secs and n_laws"""
        for blk, sk, lk in (("propose", "gen_secs", "laws"), ("infer", "secs", "laws"), ("infer", "gen_secs", "laws")):
            if isinstance(s.get(blk), dict) and sk in s[blk]:
                return float(s[blk][sk]), int(s[blk].get(lk, 0) or 0)
        for sk in ("gen_secs", "infer_secs"):
            if sk in s:
                return float(s[sk]), int(s.get("n_laws", s.get("laws", 0)) or 0)
        raise SystemExit("run summary lacks the generation GPU seconds: need propose.gen_secs and propose.laws "
                         "(or infer.secs and infer.laws, or gen_secs and n_laws)")
    gl = [gen_of(s) for s in summ]
    n_run = sum(n for _, n in gl)
    if n_run <= 0:
        raise SystemExit("run summaries give no law count")
    k = int(summ[0].get("args", {}).get("k", 4))
    agg = {"propose": {"laws": n_run, "gen_secs": sum(g for g, _ in gl)},
           "load_secs": sum(float(s.get("load_secs", 0.0)) for s in summ)}
    data_cert = 0.0
    krec = _arm_recs("sym", "K")
    man = BOX / "MANIFEST.json"
    if krec and man.exists():
        acc = [r["cpu_at_success"] for r in krec.values() if r.get("accepted")]
        n_cls = json.loads(man.read_text())["train_rows"]["classes"]
        data_cert = (sum(acc) / len(acc)) * n_cls if acc else 0.0
    n_amort = a.n_amort or n_run
    led = ledger_model(agg, train, n_run, n_amort, kappa, data_cert)
    per = {x["id"]: round(led["charged_cs_per_law_excl_checks"] + float(lora[x["id"]].get("cpu_total", 0.0)), 4)
           for x in items if x["id"] in lora}
    per_sample = kappa * agg["propose"]["gen_secs"] / max(1, n_run * k)
    k_extra = math.ceil(led["setup_cs_per_law"] / per_sample) if per_sample > 0 else 0
    out = {"written": now(), "set": a.set, "arm": name, "kappa": kappa, "ledger": led, "k": k,
           "per_law_cs": per, "mean_cs": round(sum(per.values()) / max(1, len(per)), 4),
           "base_k_extra": k_extra, "base_k_total": k + k_extra, "data_cert_cs": round(data_cert, 3),
           "run_summaries": {s: sha_file(s) for s in a.run_summary}, "train_summary": a.train_summary,
           "train_summary_sha256": sha_file(a.train_summary) if a.train_summary else None,
           "sensitivity": {str(kp): ledger_model(agg, train, n_run, n_amort, kp, data_cert)["charged_cs_per_law_excl_checks"]
                           for kp in pre["ledger"]["kappa_sensitivity"]}}
    (OUT / f"ledger_{a.set}.json").write_text(json.dumps(out, indent=1))
    log(f"ledger {a.set}: mean charged cost {out['mean_cs']} cs per law (kappa {kappa}); base arm gets {k + k_extra} samples")
    return 0


# ---------------------------------------------------------------- stats
def _arm_recs(name: str, tag: str) -> dict:
    return _done_ids(ARMS / f"{name}_{tag}.jsonl")


def _symbolic_longest(tag: str) -> dict:
    """per law, the most informative record of the symbolic procedure (sym, sym10 and symx are one deterministic search
    at different budgets): an acceptance with the least CPU, else an exhaustion, else the record that ran longest"""
    def rank(x):
        if x.get("accepted"):
            return (0, float(x.get("cpu_at_success", 0.0)))
        if x.get("exhausted"):
            return (1, 0.0)
        return (2, -float(x.get("cpu_total", 0.0)))
    best = {}
    for arm in ("sym", "sym10", "symx"):
        for i, r in _arm_recs(arm, tag).items():
            if i not in best or rank(r) < rank(best[i]):
                best[i] = r
    return best


def _prefix(items, arms_recs) -> list:
    """the longest id-prefix on which every arm has a record"""
    out = []
    for x in items:
        if all(x["id"] in r for r in arms_recs):
            out.append(x)
        else:
            break
    return out


def cmd_stats(a):
    pre = load_prereg()
    sets = load_sets()["sets"]
    alpha, margin = pre["statistics"]["alpha"], pre["statistics"]["margin_delta"]
    res = {"written": now(), "prereg_sha256": sha_file(PREREG), "eval_sets_sha256": sha_file(SETS), "sets": {}}
    grid_cpu = [0.01, 0.1, 1.0, 10.0, 35.0, 100.0, 350.0]
    grid_calls = [2, 8, 32, 100, 400, 1000, 4000]
    for tag in ("D", "K", "T", "F"):
        items = sets[tag]
        recs = {arm: _arm_recs(arm, tag) for arm in ("sym", "sym10", "retr", "retr10", "base", "lora")}
        symb = _symbolic_longest(tag)
        if symb:
            recs["symbolic"] = symb                 # longest symbolic record per law (sym, sym10, symx): anytime
        have = {arm: r for arm, r in recs.items() if r}
        if not have:
            continue
        S = {"n_set": len(items), "arms_present": {arm: len(r) for arm, r in have.items()}}
        # yields per arm at its own default budget, with censoring bounds
        for arm, r in have.items():
            if arm == "symbolic":
                continue
            spec = pre["arms"].get(arm, {})
            sts = [status_at(r.get(x["id"]), spec.get("calls"), spec.get("cpu_cap_s")) for x in items if x["id"] in r]
            S[f"yield_{arm}"] = {"n": len(sts), "ok": sts.count("ok"), "fail": sts.count("fail"), "cens": sts.count("cens"),
                                 "lower": round(sts.count("ok") / max(1, len(sts)), 4),
                                 "upper": round((sts.count("ok") + sts.count("cens")) / max(1, len(sts)), 4),
                                 "killed": sum(1 for x in items if r.get(x["id"], {}).get("killed")),
                                 "kinds": _kinds(r)}
        # anytime yield curves of the symbolic procedure and of retrieval (CPU and call budgets)
        for arm in ("sym10", "sym", "retr"):
            if arm in have:
                r = have[arm]
                ids = [x["id"] for x in items if x["id"] in r]
                S[f"curve_cpu_{arm}"] = {str(b): _curve(r, ids, cpu=b) for b in grid_cpu}
                S[f"curve_calls_{arm}"] = {str(b): _curve(r, ids, calls=b) for b in grid_calls}
        # paired comparison retrieval vs symbolic at the default budget (both CPU arms)
        if "retr" in have and "sym" in have:
            pref = _prefix(items, [have["retr"], have["sym"]])
            sp, rp = pre["arms"]["sym"], pre["arms"]["retr"]
            for worst in ("x", "c"):
                pairs = [(outcome(status_at(have["retr"][x["id"]], rp["calls"], rp["cpu_cap_s"]), worst),
                          outcome(status_at(have["sym"][x["id"]], sp["calls"], sp["cpu_cap_s"]), "c" if worst == "x" else "x"))
                         for x in pref]
                S[f"retr_vs_sym_default_worst_for_{'retr' if worst == 'x' else 'sym'}"] = dict(
                    paired_bounds(pairs, alpha / 4), boot_lcb=boot_lcb(pairs, alpha))
            # EXPLORATORY (not registered): equal numbers of checker calls, the budget a model arm with k = 4 samples
            # spends on checks (2 orientations each); generation cost ignored
            for nc in (2, 8, 32):
                pairs = [(outcome(status_at(have["retr"][x["id"]], nc, None), "x"),
                          outcome(status_at(have["sym"][x["id"]], nc, None), "c")) for x in pref]
                S[f"EXPLORATORY_retr_vs_sym_at_{nc}_calls"] = dict(paired_bounds(pairs, alpha / 4))
        # embedded sanity: an acceptance on a law that ALPS labels TRIVIAL is a checker alarm (any set)
        S["ALARM_alps_trivial_accepted"] = sorted({f"{arm}:{x['id']}" for arm, r in have.items() for x in items
                                                   if "TRIVIAL" in x.get("alps", []) and r.get(x["id"], {}).get("accepted")})
        # sanity: any acceptance on T is a checker alarm
        if tag == "T":
            S["ALARM_trivial_accepted"] = sorted({x["id"] for arm, r in have.items() for x in items
                                                  if r.get(x["id"], {}).get("accepted")})
            n_tr = sum(len(r) for k2, r in have.items() if k2 != "symbolic")
            S["trivial_acceptance_ucb_95"] = round(cp_upper(len(S["ALARM_trivial_accepted"]), max(1, n_tr), 0.05), 4)
        # model arms: matched-budget comparisons when the ledger is present
        if "lora" in have:
            S["lora_decision"] = _model_decision(tag, items, have, pre, alpha, margin, a)
        res["sets"][tag] = S
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "stats.json").write_text(json.dumps(res, indent=1))
    _print_stats(res)
    return 0


def _kinds(r: dict) -> dict:
    out = {}
    for x in r.values():
        if x.get("accepted"):
            out[x.get("kind")] = out.get(x.get("kind"), 0) + 1
    return out


def _curve(r, ids, calls=None, cpu=None) -> dict:
    sts = [status_at(r[i], calls, cpu) for i in ids]
    return {"ok": sts.count("ok"), "cens": sts.count("cens"), "n": len(sts)}


def _model_decision(tag, items, have, pre, alpha, margin, a) -> dict:
    """matched-budget comparisons of the LoRA arm with every control, from the ledger file runs8/swarm/E2/ledger_<tag>.json
    (written by `ledger`); without it, only raw yields are reported"""
    lp = OUT / f"ledger_{tag}.json"
    if not lp.exists():
        return {"note": f"no {lp.name}: matched budgets unknown; raw yields only"}
    led = json.loads(lp.read_text())
    out = {"ledger": led}
    s_src = "symbolic"          # the longest record of the one symbolic procedure per law (sym, sym10, symx): anytime
    controls = [("sym", 1.0, s_src), ("retr", 1.0, "retr10" if "retr10" in have else "retr"), ("base", 1.0, "base"),
                ("sym10", 10.0, s_src)]
    Kn = len(controls)
    aeach = alpha / (4 * Kn)
    lora = have["lora"]
    for cname, mult, src in controls:
        cr = have.get(src)
        if cr is None:
            out[f"{cname}@{mult:g}x"] = {"missing": True}
            continue
        pref = _prefix(items, [lora, cr])
        pairs, pairs_alt = [], []
        for x in pref:
            b = led["per_law_cs"].get(x["id"], led["mean_cs"])
            if cname == "base":
                stc = status_at(cr[x["id"]])            # base: its own k + extra samples set by the ledger, no CPU budget
            else:
                stc = status_at(cr[x["id"]], None, mult * b)
            stx = status_at(lora[x["id"]])
            pairs.append((outcome(stx, "x"), outcome(stc, "c")))
            pairs_alt.append((outcome(stx, "c"), outcome(stc, "x")))
        out[f"{cname}@{mult:g}x"] = dict(paired_bounds(pairs, aeach), boot_lcb=boot_lcb(pairs, alpha),
                                         other_imputation=paired_bounds(pairs_alt, aeach))
    lcbs = [v["lcb"] for k, v in out.items() if "@" in k and "lcb" in v]
    ucbs = [v["ucb"] for k, v in out.items() if "@" in k and "ucb" in v]
    if len(lcbs) == Kn:
        out["decision"] = "SUPPORT" if min(lcbs) >= margin else ("FALSIFY" if min(ucbs) < margin else "INCONCLUSIVE")
    else:
        out["decision"] = "INCOMPLETE (missing controls)"
    out["margin"] = margin
    # the system with the LoRA (its programs first, then the symbolic default) against the system without it at the
    # same total budget (the symbolic search gets the LoRA's charged cost on top): the professor's criterion
    symr = have.get("symbolic")
    if symr is not None:
        cap = pre["arms"]["sym"]["cpu_cap_s"]
        pairs = []
        for x in _prefix(items, [lora, symr]):
            b = led["per_law_cs"].get(x["id"], led["mean_cs"])
            with_l = max(outcome(status_at(lora[x["id"]]), "x"), outcome(status_at(symr[x["id"]], None, cap), "x"))
            without = outcome(status_at(symr[x["id"]], None, b + cap), "c")
            pairs.append((with_l, without))
        out["system_with_vs_without_lora"] = dict(paired_bounds(pairs, alpha / 4), boot_lcb=boot_lcb(pairs, alpha))
    return out


def _print_stats(res):
    for tag, S in res["sets"].items():
        print(f"\n=== set {tag}: {S['n_set']} laws; records per arm {S['arms_present']}")
        for k, v in S.items():
            if k.startswith("yield_"):
                print(f"  {k[6:]:6s} default budget: ok {v['ok']}/{v['n']} (censored {v['cens']}, killed {v['killed']}): "
                      f"yield in [{v['lower']}, {v['upper']}]; kinds {v['kinds']}")
        for k, v in S.items():
            if k.startswith("curve_cpu_"):
                print(f"  {k}: " + "  ".join(f"<= {b}s: {c['ok']}/{c['n']}" + (f" (+{c['cens']} cens)" if c["cens"] else "")
                                            for b, c in v.items()))
            if k.startswith("curve_calls_"):
                print(f"  {k}: " + "  ".join(f"<= {b}: {c['ok']}/{c['n']}" + (f" (+{c['cens']} cens)" if c["cens"] else "")
                                            for b, c in v.items()))
        for k, v in S.items():
            if k.startswith("retr_vs_sym") or k.startswith("EXPLORATORY_retr_vs_sym"):
                print(f"  {k}: n {v.get('n')} both {v.get('both')} retr-only {v.get('x_only')} sym-only {v.get('c_only')} "
                      f"neither {v.get('neither')} | delta {v.get('delta_hat')} LCB {v.get('lcb')} UCB {v.get('ucb')} "
                      f"(each bound at {v.get('alpha_each_bound')}) bootstrap LCB {v.get('boot_lcb')}")
        print(f"  embedded sanity (ALPS TRIVIAL laws accepted by any arm): {S.get('ALARM_alps_trivial_accepted') or 'none'}")
        if "ALARM_trivial_accepted" in S:
            print(f"  sanity T: accepted on TRIVIAL laws: {S['ALARM_trivial_accepted'] or 'none'}; "
                  f"95% upper bound on the false-acceptance rate per record {S['trivial_acceptance_ucb_95']}")
        if "lora_decision" in S:
            print("  LoRA decision:", json.dumps(S["lora_decision"].get("decision", S["lora_decision"].get("note"))))


# ---------------------------------------------------------------- the A7 label
def _as_record(row: dict) -> dict:
    """normalise an evidence row: attrib10's anytime format, or the sweep/budget-probe format of runs8/sweep
    (accepted, calls, secs = wall seconds; wall seconds >= CPU seconds, so a success read from them is a success
    within any CPU budget >= secs)"""
    if any(f in row for f in ("cpu_total", "cpu_at_success", "exhausted", "calls_total")):
        return row
    r = {"accepted": bool(row.get("accepted")), "exhausted": False}
    secs = float(row.get("secs", 0.0) or 0.0)
    calls = row.get("calls")
    calls = None if calls in (None, -1) else int(calls)
    if r["accepted"]:
        r.update(cpu_at_success=secs, calls_at_success=calls if calls is not None else 0, program=row.get("program"))
    else:
        r.update(cpu_total=secs, calls_total=calls or 0)
    return r


A7_CHECKS = (("symbolic", 1.0, "best symbolic search at the matched budget"),
             ("retr", 1.0, "retrieval of the training programs at the matched budget"),
             ("base", 1.0, "untrained base model with the training-cost-equivalent extra samples"),
             ("symbolic", 10.0, "symbolic search at 10 times the budget"))


def a7_label(result: dict, controls: dict) -> dict:
    """result: {law, by, program?, cost_cs, provenance: {level: verified|claimed|none, ...}}
    controls: {'symbolic': [...], 'retr': [...], 'base': [...]}: records of THIS law's duality class.  'symbolic'
    pools every symbolic search on record (sym, sym10, the lab's sweeps): any of them succeeding within the budget is
    a symbolic search that produces the result.  Returns {label, reasons, needed}."""
    k = ckey(result["law"])
    by = str(result.get("by", ""))
    prov = (result.get("provenance") or {}).get("level", "none")
    b = float(result.get("cost_cs", float("nan")))
    reasons, needed, hits = [], [], []
    lora_made = by.startswith("lora")
    if not lora_made:
        return {"label": "control", "credit": by, "key": k,
                "reasons": [f"the result was produced by {by}, not by the LoRA"], "needed": []}
    if not math.isfinite(b):
        return {"label": "undetermined", "key": k, "reasons": ["the LoRA's charged cost on this law is unknown"],
                "needed": ["cost_cs from the ledger"]}
    for arm, mult, what in A7_CHECKS:
        recs = controls.get(arm) or []
        sts = [status_at(_as_record(r), None, mult * b) if arm != "base" else status_at(_as_record(r)) for r in recs]
        tag = f"{arm}@{mult:g}x"
        if "ok" in sts:
            hits.append(tag)
            reasons.append(f"{what}: settles the same duality class within {mult * b:.1f} cs")
        elif not sts or all(s in ("cens", "missing") for s in sts):
            needed.append(f"{what} ({tag}, budget {mult * b:.1f} cs)" + (": not run" if not sts else ": censored below the budget"))
        else:
            reasons.append(f"{what}: fails within {mult * b:.1f} cs")
    if hits:
        lab = "shared"
    elif needed:
        lab = "undetermined"
    else:
        lab = "LoRA-made"
    if prov != "verified":
        reasons.append(f"LoRA provenance is '{prov}' (raw proposals not verified on this machine): the label is "
                       f"provisional; without verification the credit cannot go to the LoRA")
        if lab == "LoRA-made":
            lab = "undetermined"
    return {"label": lab, "key": k, "controls_that_settle_it": hits, "reasons": reasons, "needed": needed,
            "budget_cs": b, "provenance": prov}


def _verify_provenance(result: dict) -> dict:
    """verified iff the raw proposals file is on this machine (sha256 as recorded, if recorded) and one of the
    samples for this id, parsed in the law or in its dual, is the accepted program (normalised text)"""
    p = dict(result.get("provenance") or {})
    f = p.get("proposals")
    if not f or not Path(f).exists():
        p.update(level="claimed" if str(result.get("by", "")).startswith("lora") else "none",
                 note="raw proposals file not on this machine")
        return p
    h = sha_file(f)
    if p.get("sha256") and p["sha256"] != h:
        p.update(level="none", note="sha256 mismatch")
        return p
    s = V.Search(parse_law(result["law"]), MB, DEPTH)
    want = str(result.get("program", "")).strip()
    for i, tx in enumerate(_read_proposals(Path(f)).get(p.get("id"), [])):
        for o, prog in _sample_programs(s, tx):            # program texts and MASK FORMAT samples alike
            if D.show_program(prog, D.nvars(s.orient[o])) == want:
                p.update(level="verified", sample_found=i, orientation=o, sha256_found=h)
                return p
    p.update(level="none", note="the accepted program is not among the raw samples of this id", sha256_found=h)
    return p


def cmd_label(a):
    result = json.loads(Path(a.result).read_text())
    result["provenance"] = _verify_provenance(result)
    k = ckey(result["law"])
    pool = {"sym": "symbolic", "sym10": "symbolic", "symbolic": "symbolic", "retr": "retr", "retr10": "retr", "base": "base"}
    controls = {}
    pool["symx"] = "symbolic"
    for arm in ("sym", "sym10", "symx", "retr", "retr10", "base"):
        for f in sorted(ARMS.glob(f"{arm}_*.jsonl")):
            if f.name.endswith(".prov.jsonl"):
                continue
            for r in _done_ids(f).values():
                if r.get("key") == k:
                    controls.setdefault(pool[arm], []).append(dict(r, evidence_file=str(f)))
    for ev in a.evidence or []:
        arm, f = ev.split("=", 1) if "=" in ev else ("symbolic", ev)
        for line in Path(f).read_text().splitlines():
            if line.strip():
                r = json.loads(line)
                if r.get("law") and ckey(r["law"]) == k:
                    controls.setdefault(pool[arm], []).append(dict(r, evidence_file=f))
    v = a7_label(result, controls)
    v.update(result_file=a.result, result_sha256=sha_file(a.result), decided=now(),
             evidence_files={e: sha_file(e.split("=", 1)[-1]) for e in (a.evidence or [])})
    LABELS.mkdir(parents=True, exist_ok=True)
    outp = LABELS / (Path(a.result).stem + "_label.json")
    outp.write_text(json.dumps(v, indent=1))
    print(f"A7 LABEL: {v['label']}")
    for r in v["reasons"]:
        print("  -", r)
    for n_ in v.get("needed", []):
        print("  needed:", n_)
    print(f"  written {outp}")
    return 0


def cmd_demo_r10(a):
    """The A7 decision for run 10's one LoRA acceptance (hunt:H1066), from stored files only: the box log
    (runs8/clause/r10_s0_box_result.txt), the laptop vet (runs8/clause/r10_s0_vet.jsonl) and the symbolic sweep
    records (runs8/sweep/clause.jsonl, budget_probe.jsonl).  No checker runs on the target here."""
    pre = load_prereg()
    kappa = pre["ledger"]["kappa_box_cs_per_gpu_s"]
    txt = (K.LAB / "runs8/clause/r10_s0_box_result.txt").read_text(encoding="utf-8")
    m_gen = re.search(r'"laws": (\d+), "k": (\d+), "gen_secs": ([\d.]+)', txt)
    m_tr = re.search(r"train: steps_done (\d+), secs ([\d.]+)", txt)
    m_load = re.findall(r"loaded Qwen3.5-27B in ([\d.]+) s", txt)
    laws, k_, gen = int(m_gen.group(1)), int(m_gen.group(2)), float(m_gen.group(3))
    tr_secs = float(m_tr.group(2))
    loads = [float(x) for x in m_load]                 # first: the training run's load; second: the proposing run's
    vet = [json.loads(x) for x in (K.LAB / "runs8/clause/r10_s0_vet.jsonl").read_text().splitlines() if x.strip()]
    lora = [v for v in vet if v["by"] == "lora"]
    DEMO = OUT / "demo"
    DEMO.mkdir(parents=True, exist_ok=True)
    for v in lora:
        summary = {"propose": {"laws": laws, "gen_secs": gen}, "load_secs": loads[-1]}
        train = {"train": {"secs": tr_secs}, "load_secs": loads[0]}
        for n_am, tag in ((laws, "amortised over the 16 laws the adapter served"),):
            led = ledger_model(summary, train, laws, n_am, kappa)
        res = {"law": v["law"], "id": v["id"], "by": v["by"], "program": v["program"],
               "cost_cs": led["charged_cs_per_law_excl_checks"], "ledger": led, "ledger_note": tag,
               "provenance": {"proposals": "(box) ~/strix_lora/lab/runs8/strix/r10_s0/proposals.jsonl", "id": v["id"]},
               "sources": {"box_log": "runs8/clause/r10_s0_box_result.txt", "vet": "runs8/clause/r10_s0_vet.jsonl"}}
        rp = DEMO / f"r10_{v['id'].split(':')[-1]}.json"
        rp.write_text(json.dumps(res, indent=1))
        log(f"result file {rp.name}: law {v['law']}; LoRA charged cost {res['cost_cs']:.1f} cs "
            f"(gen {led['gen_gpu_s_per_law']:.2f} GPU-s/law, load {led['load_gpu_s_per_law']:.2f}, training {led['train_gpu_s']:.1f} GPU-s "
            f"over {n_am} laws, kappa {kappa})")
        ns = argparse.Namespace(result=str(rp), evidence=["sym=" + str(K.LAB / "runs8/sweep/clause.jsonl"),
                                                          "sym10=" + str(K.LAB / "runs8/sweep/budget_probe.jsonl")])
        cmd_label(ns)
        # sensitivity of the label to kappa (the budget only grows with kappa; the label is monotone in it)
        for kp in pre["ledger"]["kappa_sensitivity"]:
            led2 = ledger_model(summary, train, laws, laws, kp)
            log(f"  kappa {kp}: LoRA charged cost {led2['charged_cs_per_law_excl_checks']:.1f} cs per law")
    return 0


def cmd_credit(a):
    """A7 credit of every clause-channel acceptance on record (no checker runs): the hard-tier sweep, the budget
    probe, the ALPS-open probe, run 10's vetted acceptances.  Producer = the record's 'by' (or 'kind' for the sweeps,
    which ran the symbolic arm only).  A LoRA-produced record gets the full a7_label with every symbolic record on
    file as evidence; any other record is credited to its producer ('control')."""
    pre = load_prereg()
    src = [("runs8/sweep/clause.jsonl", "hunt"), ("runs8/sweep/budget_probe.jsonl", "hunt"),
           ("runs8/clause/open_probe.jsonl", None), ("runs8/clause/r10_s0_vet.jsonl", None)]
    sym_ev = {}
    rows = []
    for f, prefix in src:
        for line in (K.LAB / f).read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            if not r.get("law"):
                continue
            k = ckey(r["law"])
            acc = r.get("accepted", "check_law" in r)
            by = r.get("by") or ("symbolic:" + r["kind"] if r.get("kind") else None)
            if acc and by and not str(by).startswith("lora"):
                sym_ev.setdefault(k, []).append(dict(r, evidence_file=f))
            if acc:
                rid = r["id"] if ":" in r["id"] or prefix is None else f"{prefix}:{r['id']}"
                rows.append({"id": rid, "law": r["law"], "key": k, "by": by, "file": f})
    by_key = {}
    for r in rows:
        by_key.setdefault(r["key"], []).append(r)
    out = []
    for k, rs in sorted(by_key.items()):
        lora = [r for r in rs if str(r["by"]).startswith("lora")]
        if lora:
            v = json.loads((OUT / "labels" / "r10_H1066_label.json").read_text()) if (OUT / "labels" / "r10_H1066_label.json").exists() \
                and any(r["id"].endswith("H1066") for r in lora) else a7_label(dict(lora[0], cost_cs=float("nan")), {"symbolic": sym_ev.get(k, [])})
            lab = v["label"]
        else:
            lab = "control"
        out.append({"key": k, "ids": sorted({r["id"] for r in rs}), "producers": sorted({str(r["by"]) for r in rs}),
                    "files": sorted({r["file"] for r in rs}), "label": lab})
    tally = {}
    for o in out:
        tally[o["label"]] = tally.get(o["label"], 0) + 1
    prod = {}
    for o in out:
        for p in o["producers"]:
            prod[p.split(":")[0]] = prod.get(p.split(":")[0], 0) + 1
    res = {"written": now(), "classes_accepted": len(out), "labels": tally, "classes_by_producer": prod,
           "rows": out, "sources": {f: sha_file(K.LAB / f) for f, _ in src}}
    (OUT / "credit_on_record.json").write_text(json.dumps(res, indent=1))
    print(f"clause-channel acceptances on record: {len(out)} duality classes; A7 labels {tally}; classes by producer {prod}")
    for o in out:
        if o["label"] != "control":
            print(f"  {o['label']}: {o['ids']} producers {o['producers']}")
    return 0


# ---------------------------------------------------------------- box package for the model arms
BOX_SH = r'''#!/usr/bin/env bash
# E2 (controls and attribution) model arms on the box: Qwen3.5-27B only, every run under 28 minutes (user rule).
# The runner is the lab's p8/strix_q35.py (clause task).  It writes every raw proposal to proposals.jsonl BEFORE any
# check (A5).  The checks the runner does on the box are NOT used: the laptop re-checks the raw proposals exactly
# (python -m p8.attrib10 check-model), so --cap is tiny here.
#   bash ~/strix_lora/e2_models.sh train        LoRA on the filtered rows (held-out and excluded classes removed)
#   bash ~/strix_lora/e2_models.sh lora Da      LoRA arm, set D, slice a (ids D000-D127)
#   bash ~/strix_lora/e2_models.sh base Da      base arm (adapter after 1 step at learning rate 0 = the base model)
#   ... slices: Da, Db (ids D128-), KTF (sets K, T, F)
MODE=${1:?mode}; SL=${2:-Da}
exec > >(tee -a ~/strix_lora/logs/e2_${MODE}_${SL}.log) 2>&1
echo "===== e2 $MODE $SL start $(date -Is) ====="
cd ~/strix_lora/lab || exit 1
tar -xzf ~/strix_lora/e2_pkg.tgz -C ~/strix_lora/lab || { echo "package ~/strix_lora/e2_pkg.tgz missing: NOT starting"; exit 1; }
export PYTHONPATH=$HOME/strix_lora/lab/compat:$HOME/strix_lora/lab HF_HUB_OFFLINE=1 TOKENIZERS_PARALLELISM=false
export PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True TORCH_BLAS_PREFER_HIPBLASLT=0 HSA_OVERRIDE_GFX_VERSION=11.5.1
used=$(/home/user/.venv/bin/python -c "import torch; f,t=torch.cuda.mem_get_info(); print(int((t-f)/2**30))")
echo "GPU memory already in use: ${used} GiB"
if [ "${used:-99}" -gt 6 ]; then echo "GPU is busy: NOT starting"; exit 1; fi
sha256sum p8/strix_q35.py p8/clausebox.py runs8/swarm/E2/box/*.json | cut -c1-16
M=$HOME/strix_lora/models/Qwen3.5-27B
Q() { grep -v -e '^$' -e 'Loading weights' -e 'Loading checkpoint' -e 'Warning' -e 'warn'; }
GEN="--max-seq 256 --max-new 80 --gen-batch 8 --T 1.0 --cap 1 --wall 8 --workers 8 --seed 0"
# the base arm draws 6 samples per law: the laptop uses the first 4 + the training-cost-equivalent extra samples
# (python -m p8.attrib10 ledger prints that number); the LoRA arm draws 4
GEN_L="$GEN --k 4 --gen-secs 1150"; GEN_B="$GEN --k 6 --gen-secs 1300"
if [ "$MODE" = "train" ]; then
  timeout 600 /home/user/.venv/bin/python -u -m p8.strix_q35 --task clause --model $M --rows-dir runs8/swarm/E2/box \
    --rows rows_clause_e2train.json --steps 40 --warmup 2 --lr 4e-4 --batch 8 --micro 8 --micro-tokens 320 \
    --max-row-tokens 160 --train-secs 150 --max-seq 256 --seed 0 --train-only --name e2_train 2>&1 | Q
  echo "train exit code: ${PIPESTATUS[0]}"
elif [ "$MODE" = "lora" ]; then
  A=runs8/strix/e2_train/lora
  [ -f $A/adapter_model.safetensors ] || { echo "no adapter $A: run  bash ~/strix_lora/e2_models.sh train  first"; exit 1; }
  timeout 1680 /home/user/.venv/bin/python -u -m p8.strix_q35 --task clause --model $M --adapter $A \
    --laws runs8/swarm/E2/box/laws_$SL.json --ntest 0 $GEN_L --name e2_lora_$SL 2>&1 | Q
  echo "run exit code: ${PIPESTATUS[0]}"
elif [ "$MODE" = "base" ]; then
  timeout 1680 /home/user/.venv/bin/python -u -m p8.strix_q35 --task clause --model $M --rows-dir runs8/swarm/E2/box \
    --rows rows_clause_e2train.json --steps 1 --warmup 1 --lr 0 --batch 1 --micro 1 --max-row-tokens 160 \
    --laws runs8/swarm/E2/box/laws_$SL.json --ntest 0 $GEN_B --name e2_base_$SL 2>&1 | Q
  echo "run exit code: ${PIPESTATUS[0]}"
fi
D=runs8/strix/e2_${MODE}_${SL}; [ "$MODE" = "train" ] && D=runs8/strix/e2_train
ls -la $D 2>/dev/null; sha256sum $D/proposals.jsonl $D/summary.json 2>/dev/null
echo "===== e2 $MODE $SL end $(date -Is) ====="
'''


def cmd_boxcmd(a):
    sets = load_sets()["sets"]
    excl = load_excl()
    BOX.mkdir(parents=True, exist_ok=True)
    Ds = sets["D"]
    slices = {"Da": Ds[:128], "Db": Ds[128:], "KTF": sets["K"] + sets["T"] + sets["F"]}
    for name, lst in slices.items():
        (BOX / f"laws_{name}.json").write_text(json.dumps([{"id": x["id"], "law": x["law"]} for x in lst]))
    rows = json.loads(ROWS_DEFAULT.read_text())
    keep, drop = [], {"held_out": 0, "excluded": 0}
    for r in rows:
        k = ckey(r["law"])
        if held_out_key(k):
            drop["held_out"] += 1
        elif k in excl:
            drop["excluded"] += 1
        else:
            keep.append(r)
    (BOX / "rows_clause_e2train.json").write_text(json.dumps(keep))
    (BOX / "e2_models.sh").write_bytes(BOX_SH.replace("\r\n", "\n").encode())
    man = {"written": now(), "eval_sets_sha256": sha_file(SETS), "prereg_sha256": sha_file(PREREG),
           "files": {f.name: sha_file(f) for f in sorted(BOX.glob("*")) if f.is_file()},
           "train_rows": {"kept": len(keep), "dropped": drop, "classes": len({ckey(r['law']) for r in keep})},
           "slices": {k: len(v) for k, v in slices.items()}}
    (BOX / "MANIFEST.json").write_text(json.dumps(man, indent=1))
    log(f"box files in {BOX}: {man['slices']}; training rows kept {len(keep)} of {len(rows)} ({drop})")
    return 0


def cmd_zero_adapter(a):
    """the base arm must be exactly the base model: every lora_B tensor of its saved adapter must be zero"""
    from safetensors.numpy import load_file
    t = load_file(str(Path(a.adapter) / "adapter_model.safetensors"))
    bs = {k: float(abs(v.astype("float64")).max()) for k, v in t.items() if "lora_B" in k}
    worst = max(bs.values()) if bs else float("nan")
    ok = bool(bs) and worst == 0.0
    print(f"adapter {a.adapter}: {len(bs)} lora_B tensors, max |B| = {worst}: {'ZERO (base model exactly)' if ok else 'NOT ZERO'}")
    return 0 if ok else 1


def cmd_audit_train(a):
    """every training row's class must be neither held out nor excluded"""
    excl = load_excl()
    sets = load_sets()["sets"]
    evk = {x["key"] for lst in sets.values() for x in lst}
    rows = json.loads(Path(a.rows).read_text())
    bad = {"held_out": 0, "excluded": 0, "in_eval_sets": 0}
    for r in rows:
        k = ckey(r.get("law") or r.get("prompt", "").split("Law: ")[-1].split("\n")[0])
        bad["held_out"] += held_out_key(k)
        bad["excluded"] += k in excl
        bad["in_eval_sets"] += k in evk
    ok = not any(bad.values())
    print(f"audit {a.rows}: rows {len(rows)}; violations {bad}; {'PASS' if ok else 'FAIL'}")
    return 0 if ok else 1


def cmd_power(a):
    """minimum detectable effect of the registered decision: for n paired laws and c' control-only laws, the smallest
    number b of LoRA-only laws with LCB >= margin (each CP bound at alpha/(4|K|), |K| = 4)"""
    pre = load_prereg()
    alpha, margin = pre["statistics"]["alpha"], pre["statistics"]["margin_delta"]
    aeach = alpha / (4 * len(pre["statistics"]["controls_in_Q1"]))
    out = {"alpha_each": aeach, "margin": margin, "rows": []}
    for n in (30, 64, 128, 253):
        for cc in (0, 1, 2, 5, 10, 20):
            if cc >= n:
                continue
            need = None
            for b in range(0, n - cc + 1):
                if cp_lower(b, n, aeach) - cp_upper(cc, n, aeach) >= margin:
                    need = b
                    break
            out["rows"].append({"n": n, "control_only": cc, "min_lora_only": need,
                                "min_delta_hat": None if need is None else round((need - cc) / n, 4)})
    (OUT / "power.json").write_text(json.dumps(out, indent=1))
    print(f"each CP bound at {aeach}; margin {margin}")
    for r in out["rows"]:
        print(f"  n {r['n']:4d}  control-only {r['control_only']:3d}  ->  LoRA-only laws needed {r['min_lora_only']}  "
              f"(delta-hat {r['min_delta_hat']})")
    return 0


# ---------------------------------------------------------------- self tests
def cmd_selftest(a):
    fails = 0

    def check(cond, msg):
        nonlocal fails
        print(("PASS " if cond else "FAIL ") + msg)
        fails += not cond
    # exact binomial bounds against scipy's beta quantiles (closed form of Clopper-Pearson)
    try:
        from scipy.stats import beta
        worst = 0.0
        for n in (1, 7, 30, 253):
            for x in sorted({0, 1, 2, n // 3, n // 2, n - 1, n}):
                for al in (0.05, 0.003125):
                    lo = beta.ppf(al, x, n - x + 1) if x > 0 else 0.0
                    up = beta.ppf(1 - al, x + 1, n - x) if x < n else 1.0
                    worst = max(worst, abs(lo - cp_lower(x, n, al)), abs(up - cp_upper(x, n, al)))
        check(worst < 1e-9, f"Clopper-Pearson bounds equal scipy beta quantiles (max abs diff {worst:.2e})")
    except ImportError:
        print("SKIP scipy not available")
    # coverage of the union-bound LCB by simulation (true delta known)
    rng = random.Random(1)
    n, p10, p01, reps, miss = 60, 0.15, 0.05, 400, 0
    for _ in range(reps):
        pairs = []
        for _ in range(n):
            u = rng.random()
            pairs.append((1, 0) if u < p10 else ((0, 1) if u < p10 + p01 else (0, 0)))
        miss += paired_bounds(pairs, 0.05 / 2)["lcb"] > p10 - p01
    check(miss / reps <= 0.05, f"union-bound LCB covers the true delta (miss rate {miss / reps:.3f} <= 0.05)")
    # tree edit distance
    x, y = 0, 1
    check(ted((x, y), (x, y)) == 0, "ted(t, t) = 0")
    check(ted((x, y), (y, x)) == 2, "ted(x*y, y*x) = 2 (two relabels)")
    check(ted(x, (x, y)) == 2, "ted(x, x*y) = 2 (insert a node and a leaf)")
    check(ted(((x, y), x), (x, (y, x))) == ted((x, (y, x)), ((x, y), x)), "ted is symmetric")
    # status_at and imputation
    r_ok = {"accepted": True, "calls_at_success": 10, "cpu_at_success": 1.0}
    r_cens = {"accepted": False, "exhausted": False, "calls_total": 50, "cpu_total": 2.0, "killed": True}
    r_exh = {"accepted": False, "exhausted": True, "calls_total": 30, "cpu_total": 0.5}
    check(status_at(r_ok, 400, 35) == "ok" and status_at(r_ok, 5, None) == "fail", "anytime success read at two budgets")
    check(status_at(r_cens, None, 10.0) == "cens" and status_at(r_cens, None, 1.0) == "fail", "censoring below/above the budget")
    check(status_at(r_exh, None, 1e9) == "fail", "an exhausted search fails at every budget")
    check(outcome("cens", "c") == 1 and outcome("cens", "x") == 0, "worst-case imputation for the claim")
    # the A7 label on synthetic records (a hypothetical law, not a target)
    law = "x = y*(x*(y*z))"
    base = {"law": law, "by": "lora", "cost_cs": 100.0, "provenance": {"level": "verified"}}
    fail_rec = {"accepted": False, "exhausted": False, "calls_total": 999, "cpu_total": 2000.0}
    full = {"symbolic": [fail_rec], "retr": [fail_rec], "base": [{"accepted": False, "exhausted": True}]}
    check(a7_label(base, full)["label"] == "LoRA-made", "label LoRA-made when every control fails within budget")
    c2 = dict(full, symbolic=[fail_rec, {"accepted": True, "cpu_at_success": 500.0, "calls_at_success": 3000}])
    v2 = a7_label(base, c2)
    check(v2["label"] == "shared" and v2["controls_that_settle_it"] == ["symbolic@10x"],
          "label shared when symbolic search settles it within 10x (not 1x) the budget")
    c3 = dict(full, symbolic=[{"accepted": True, "cpu_at_success": 1500.0, "calls_at_success": 3000}])
    check(a7_label(base, c3)["label"] == "LoRA-made", "a symbolic success beyond 10x the budget does not count")
    c4 = dict(full, retr=[])
    check(a7_label(base, c4)["label"] == "undetermined", "label undetermined when a control has not run")
    c5 = dict(full, symbolic=[{"accepted": False, "exhausted": False, "calls_total": 40, "cpu_total": 150.0}])
    v5 = a7_label(base, c5)
    check(v5["label"] == "undetermined" and any("10x" in s for s in v5["needed"]),
          "a symbolic record censored between 1x and 10x leaves the 10x condition open")
    check(a7_label(base, dict(full, base=[{"accepted": True, "cpu_at_success": 0.1}]))["label"] == "shared",
          "label shared when the base model produces it")
    check(a7_label(dict(base, by="symbolic:mask"), full)["label"] == "control", "label control when the LoRA did not produce it")
    check(a7_label(dict(base, provenance={"level": "claimed"}), full)["label"] == "undetermined",
          "no LoRA-made without verified provenance")
    # the swarm's MASK FORMAT samples (a hypothetical law, not a target)
    sx = V.Search(parse_law("x = y*((x*y)*(z*x))"), MB, DEPTH)
    n_in = V.n_inner(sx.orient["law"])
    got = list(_sample_programs(sx, "L:" + "1" * n_in))
    want = D.show_program([C.mask_clause(sx.orient["law"], set(range(n_in)))], 3)
    check(len(got) == 1 and got[0][0] == "law" and D.show_program(got[0][1], 3) == want,
          "MASK FORMAT sample L:<bits> gives the mask clause of the law")
    got_d = list(_sample_programs(sx, "D:" + "0" * n_in))
    check(len(got_d) == 1 and got_d[0][0] == "dual", "MASK FORMAT sample D:<bits> gives a mask clause of the dual")
    check(list(_sample_programs(sx, "D:" + "0" * (n_in + 1))) == [], "a MASK FORMAT sample of the wrong length gives nothing")
    check(len(list(_sample_programs(sx, "=> C(x,y,x)"))) == 2, "a program text is tried in the law and in its dual")
    print(f"selftest: {fails} failures")
    return 1 if fails else 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["freeze", "run", "run-chain", "check-model", "ledger", "stats", "label", "demo-r10",
                                    "credit", "boxcmd", "audit-train", "power", "zero-adapter", "selftest"])
    ap.add_argument("--adapter", default="")
    ap.add_argument("--chain", default="")
    ap.add_argument("--inline", action="store_true", help="check-model without a worker process (tests only)")
    ap.add_argument("--run-summary", dest="run_summary", action="append")
    ap.add_argument("--train-summary", dest="train_summary", default="")
    ap.add_argument("--kappa", type=float, default=0.0)
    ap.add_argument("--n-amort", dest="n_amort", type=int, default=0)
    ap.add_argument("--cpu-cap", dest="cpu_cap", type=float, default=0.0, help="symx: CPU budget (cs) from the ledger")
    ap.add_argument("--calls", type=int, default=0, help="symx: call budget (default unlimited)")
    ap.add_argument("--arm", default="sym")
    ap.add_argument("--set", default="D")
    ap.add_argument("--laws-file", dest="laws_file", default="")
    ap.add_argument("--targets-ok", dest="targets_ok", action="store_true")
    ap.add_argument("--only-failures-of", dest="only_failures_of", default="")
    ap.add_argument("--max-minutes", dest="max_minutes", type=float, default=60.0)
    ap.add_argument("--max-laws", dest="max_laws", type=int, default=0)
    ap.add_argument("--proposals", default="")
    ap.add_argument("--summary", default="")
    ap.add_argument("--name", default="")
    ap.add_argument("--k-first", dest="k_first", type=int, default=0)
    ap.add_argument("--result", default="")
    ap.add_argument("--evidence", action="append")
    ap.add_argument("--rows", default=str(ROWS_DEFAULT))
    a = ap.parse_args(argv)
    fn = {"freeze": cmd_freeze, "run": cmd_run, "run-chain": cmd_run_chain, "check-model": cmd_check_model,
          "ledger": cmd_ledger, "stats": cmd_stats,
          "label": cmd_label, "demo-r10": cmd_demo_r10, "boxcmd": cmd_boxcmd, "audit-train": cmd_audit_train,
          "power": cmd_power, "credit": cmd_credit, "zero-adapter": cmd_zero_adapter, "selftest": cmd_selftest}[a.cmd]
    return fn(a)


if __name__ == "__main__":
    sys.exit(main() or 0)

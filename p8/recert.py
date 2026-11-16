"""Phase 8: certificate by re-proof.

A prover run in portfolio mode (AVATAR, definition steps, goal transformations) gives refutations that p8.lean_cert
cannot translate.  This module turns the RESULT of such a run (a law and a chain of proved lemmas, the last link being
x = y) into a chain of CLEAN-strategy refutations (p8.tptp.CLEAN: D10, LRS, OTT, DSC; unit superposition only) that
p8.lean_cert.full_file accepts, and compiles the file with core Lean.  The Lean kernel is the acceptor; nothing here
is trusted.

Method, per chain link (axioms = the law and every lemma of the chain before the link):
  1. direct   one prover call per link and strategy (first D10 + LRS, then OTT + DSC for what is left);
              every refutation found is kept, the first one that p8.lean_cert.link_to_lean translates is used.
  2. split    a link that fails is cut into smaller links.  Candidate cuts are the Skolem-free unit equations of the
              ORIGINAL refutation (p8.tptp.proof_lemmas), in proof order.  Each round poses, in one batch, two
              conjectures  C_m | C_m+1 | ... | C_n | target  (suffixes of the candidate list): m = 0, and m = an
              adaptive look-ahead (halved after a failure, doubled after a success).  The prover stops at the first
              disjunct it can refute; the proved disjunct of the highest successful m becomes an axiom ("cut"); the
              round repeats until the target is proved.  Candidates are only proposals: each cut is re-proved by a
              clean strategy, so the harvest needs no soundness argument.
  3. Lean     p8.lean_cert.full_file on the final chain, compiled by core Lean 4.35; the '#print axioms' line and the
              sha256 of the file are recorded.  If the compiler rejects a link and another strategy also proved that
              link, the other refutation is tried.

  certify(law_text, chain, out_dir) -> dict           one law
  certify_many({id: (law_text, chain)}, out_dir)      many laws, the direct stage pooled into shared prover batches
  certify_combined(law_text, chain, out_dir)          the consolidated route (reviewer, 2026-11-16): p8.lean_cert2 on
                                                      the original refutations first (no prover), re-proof if needed

  python -m p8.recert probe --out runs8/agents/recert/probe      the stored portfolio proofs of the development set
                                                                 (runs8/probe/triv_tier1/2.jsonl, ids below --max-id)
  python -m p8.recert one --law "x = ..." [--chain chain.json] --out DIR [--combined]
  python -m p8.recert table --out DIR                            result table from DIR/results.jsonl

Chain entries: an equation (canonical pair or text), or None for x = y (the last entry), or a pair
(equation or None, original refutation text or None); the original text is what the split harvests.
Machine limits (shared CPU): workers 2, timeout at most 5 s, at most 60 prover jobs per batch.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import time
from pathlib import Path

from protected.phase5.terms5 import parse_law, show_law
from p8 import common as K
from p8 import lean_cert as LC
from p8 import tptp as T

STRATS = ("D10", "LRS", "OTT", "DSC")
LEAN = "C:/Users/dimen/.elan/bin/lean.exe"
TOOLCHAIN = "+leanprover/lean4:v4.35.0"
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MAX_JOBS = 60                     # prover jobs per batch
MAX_TIMEOUT = 5.0


# ------------------------------------------------------------------ input forms
def _tup(t):
    if isinstance(t, (int, str)):
        return t
    return (_tup(t[0]), _tup(t[1]))


def _goal(g):
    if g is None:
        return None
    if isinstance(g, str):
        return parse_law(g)
    return (_tup(g[0]), _tup(g[1]))


def norm_chain(chain) -> list:
    """[(goal equation or None, original refutation text or None)]; the last goal must be None (x = y)."""
    out = []
    for e in chain:
        if e is None:
            out.append((None, None))
        elif isinstance(e, str):
            out.append((_goal(e), None))
        elif isinstance(e, (tuple, list)) and len(e) == 2 and (e[1] is None or isinstance(e[1], str)) \
                and not isinstance(e[0], int):
            out.append((_goal(e[0]), e[1]))
        else:
            out.append((_goal(e), None))
    if not out or out[-1][0] is not None:
        raise ValueError("the last chain entry must be None (x = y)")
    if any(g is None for g, _ in out[:-1]):
        raise ValueError("only the last chain entry may be None")
    return out


def _txt(g):
    return None if g is None else show_law(g)


# ------------------------------------------------------------------ prover calls with accounting
def _prove(problems: dict, out_path: Path, timeout, strategies, workers, acct, log) -> dict:
    """{id: {"status", "secs", "alts": [(strategy, proof)], "by": {strategy: status}}}: every strategy's refutation
    is kept (p8.tptp.prove_many returns only the first; the others are read back from its jsonl)."""
    timeout = min(float(timeout), MAX_TIMEOUT)
    out_path = Path(out_path)
    ids = list(problems)
    per = max(1, MAX_JOBS // len(strategies))
    res = {}
    for c in range(0, len(ids), per):
        part = {i: problems[i] for i in ids[c:c + per]}
        op = out_path if c == 0 else out_path.with_name(f"{out_path.stem}_b{c // per}.jsonl")
        r = T.prove_many(part, op, timeout, strategies, workers, log)
        raw = {}
        if op.exists():
            for line in op.read_text().splitlines():
                try:
                    rec = json.loads(line)
                except ValueError:
                    continue
                raw[rec["id"]] = rec
        for i in part:
            by = {s: raw.get(f"{i}|{s}", {}) for s in strategies}
            alts = [(s, by[s]["proof"]) for s in strategies if by[s].get("status") == "Theorem" and by[s].get("proof")]
            res[i] = {"status": r[i]["status"], "secs": r[i]["secs"], "alts": alts,
                      "by": {s: by[s].get("status", "missing") for s in strategies}}
            acct["secs"] = round(acct["secs"] + r[i]["secs"], 2)
            acct["jobs"] += len(strategies)
        acct["batches"] += 1
    return res


def _named(law, lemmas):
    return [("ax0", law)] + [(f"lem{j + 1}", w) for j, w in enumerate(lemmas)]


def _pick(law, lemmas, goal, alts):
    """the refutations that p8.lean_cert translates: ([(strategy, proof)], [error texts])."""
    good, errs = [], []
    for s, p in alts:
        try:
            LC.link_to_lean(_named(law, lemmas), goal, p)
            good.append((s, p))
        except Exception as e:                                      # CertError, or a parser assertion
            errs.append(f"{s}: {type(e).__name__}: {str(e)[:200]}")
    return good, errs


# ------------------------------------------------------------------ splitting one link
def harvest(orig_proof: str, law, lemmas, goal) -> list:
    """candidate cuts: Skolem-free unit equations of the original refutation, in proof order, without the axioms,
    the target and x = y."""
    if not orig_proof:
        return []
    skip = {show_law(law)} | {show_law(w) for w in lemmas}
    if goal is not None:
        skip.add(show_law(goal))
    out = []
    for eq, _, _ in T.proof_lemmas(orig_proof):
        if isinstance(eq[0], int) and isinstance(eq[1], int):
            continue
        k = show_law(eq)
        if k in skip:
            continue
        skip.add(k)
        out.append(eq)
    return out


def split_link(law, lemmas, goal, cands, out_dir: Path, tag: str, timeout=5.0, strategies=("D10", "LRS"),
               workers=2, max_cuts=40, acct=None, log=K.log, deadline=None, budget=240.0) -> dict:
    """proves `goal` (None = x = y) from the law and `lemmas` through cuts taken from `cands`.
    Returns {"ok", "links": [(equation or None, proof, strategy, [other (strategy, proof)])], "rounds", "reason"}."""
    acct = acct if acct is not None else {"secs": 0.0, "jobs": 0, "batches": 0}
    cuts, links, rounds, lo = [], [], [], 0
    if not cands:
        return {"ok": False, "links": [], "rounds": [], "reason": "no candidate cut (nothing to harvest)"}
    start = acct["secs"]
    look = max(1, len(cands) // 2)                                  # how far ahead in the original proof to aim
    for rnd in range(max_cuts + 1):
        if deadline is not None and time.time() > deadline:
            return {"ok": False, "links": links, "rounds": rounds, "reason": "wall budget spent", "resume": True}
        if acct["secs"] - start > budget:
            return {"ok": False, "links": links, "rounds": rounds,
                    "reason": f"prover budget of {budget} s for the link spent after {len(cuts)} cuts"}
        done = {show_law(c) for c in cuts}
        after = [c for c in cands[lo:] if show_law(c) not in done]
        before = [c for c in cands[:lo] if show_law(c) not in done]
        axioms = list(lemmas) + cuts
        n = len(after)
        # Two conjectures per round.  m = 0: every remaining candidate and the target; it costs little, because the
        # prover stops at the easiest disjunct.  m = ahead: only the candidates at least `ahead` places further on
        # in the original proof; a failure costs the whole timeout, so `look` halves after a failure and doubles
        # after a success (it follows how far the prover sees within the timeout).
        ahead = min(look, n - 1) if look >= 1 and n > 1 else 0
        probs, sets = {}, {}
        for m in sorted({ahead, 0}, reverse=True):
            gs = after[m:] if m > 0 else after + before
            with_target = rnd > 0                                   # round 0: the bare target has just failed
            if not gs and not with_target:
                continue
            if goal is None:
                p = T.multi_problem(law, axioms, gs, with_collapse=with_target)
                glist = gs
            else:
                glist = gs + ([goal] if with_target else [])
                p = T.multi_problem(law, axioms, glist, with_collapse=False)
            probs[f"{tag}_r{rnd}_m{m}"] = p
            sets[f"{tag}_r{rnd}_m{m}"] = (m, glist, with_target)
        if not probs:
            return {"ok": False, "links": links, "rounds": rounds, "reason": "candidates exhausted"}
        s0 = acct["secs"]
        res = _prove(probs, out_dir / f"{tag}_r{rnd}.jsonl", timeout, strategies, workers, acct, log)
        wins = []                                                   # (is target, m, equation or None, good proofs)
        for pid, (m, glist, with_target) in sets.items():
            for s, proof in res[pid]["alts"]:
                g = T.proved_goal(proof, glist)
                if g is None:
                    continue
                if g == -1:
                    if goal is not None or not with_target:
                        continue
                    eq, is_t = None, True
                else:
                    eq = glist[g]
                    is_t = goal is not None and with_target and g == len(glist) - 1
                good, _ = _pick(law, axioms, eq, [(s, proof)])
                if good:
                    wins.append((is_t, m, eq, good))
                    break
        row = {"round": rnd, "after": n, "before": len(before), "problems": len(probs),
               "secs": round(acct["secs"] - s0, 2), "proved": None}
        rounds.append(row)
        tw = [w for w in wins if w[0]]
        if tw:
            _, _, eq, good = tw[0]
            links.append((goal, good[0][1], good[0][0], good[1:]))
            row["proved"] = "TARGET"
            return {"ok": True, "links": links, "rounds": rounds, "reason": None}
        if not wins:
            return {"ok": False, "links": links, "rounds": rounds,
                    "reason": f"round {rnd}: neither a remaining candidate ({n + len(before)}) nor the target is "
                              f"proved within {timeout} s by {'+'.join(strategies)}"}
        _, m, eq, good = max(wins, key=lambda w: w[1])
        if ahead > 0:
            look = min(2 * look, len(cands)) if m > 0 else look // 2
        elif look == 0:
            look = 1
        cuts.append(eq)
        links.append((eq, good[0][1], good[0][0], good[1:]))
        row["proved"], row["threshold"], row["ahead"] = show_law(eq), m, ahead
        k = show_law(eq)
        idx = next(i for i, c in enumerate(cands) if show_law(c) == k)
        lo = max(lo, idx + 1)
    return {"ok": False, "links": links, "rounds": rounds, "reason": f"target not reached after {max_cuts} cuts"}


# ------------------------------------------------------------------ Lean
def lean_compile(path: Path, timeout: float = 100.0) -> dict:
    path = Path(path)
    t0 = time.time()
    try:
        r = subprocess.run([LEAN, TOOLCHAIN, path.name], cwd=str(path.parent), capture_output=True, text=True,
                           encoding="utf-8", errors="replace", timeout=timeout)
        out, rc = (r.stdout or "") + (r.stderr or ""), r.returncode
    except subprocess.TimeoutExpired:
        out, rc = "lean: time limit of the driver reached", -9
    except OSError as e:
        out, rc = f"lean could not be started: {e}", -8
    line = next((l.strip() for l in out.splitlines() if "depend" in l and "axiom" in l), None)
    axs = re.findall(r"[A-Za-z_][\w.]*", line.split("[", 1)[1]) if line and "[" in line else []
    errs = [l.strip() for l in out.splitlines() if "error" in l]
    ok = rc == 0 and line is not None and not errs and set(axs) <= STD_AXIOMS and "sorry" not in out
    return {"ok": ok, "rc": rc, "secs": round(time.time() - t0, 2), "axioms_line": line, "axioms": axs,
            "errors": errs[:5], "output_tail": "" if ok else out[-800:],
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}


def line_links(text: str) -> list:
    """for every line of a p8.lean_cert file (index 0 = line 1): the index of the chain link whose block contains it,
    or None (statement, header, footer).  Layout of LC.certificate: non-final links start at '  have lem<i> :',
    the final link at the first '  intro ' line after the header's '  intro M op h'."""
    out, cur, seen_header = [], None, False
    n_lem = 0
    for ln in text.splitlines():
        m = re.match(r"^  have lem(\d+) :", ln)
        if m:
            cur = int(m.group(1)) - 1
            n_lem = max(n_lem, cur + 1)
        elif ln.startswith("  intro M op h"):
            seen_header, cur = True, None
        elif seen_header and ln.startswith("  intro ") and not ln.startswith("   "):
            cur = n_lem
        elif not ln.startswith(" "):
            cur = None
        out.append(cur)
    return out


def _error_link(text: str, lean_out: list):
    ll = line_links(text)
    for e in lean_out:
        m = re.search(r":(\d+):\d+:\s*error", e)
        if m and 0 < int(m.group(1)) <= len(ll) and ll[int(m.group(1)) - 1] is not None:
            return ll[int(m.group(1)) - 1]
    return None


def build_and_compile(law, final: list, path: Path, compile_lean=True, max_retries=3, lean_timeout=100.0) -> dict:
    """final: [[goal or None, proof, strategy, [other (strategy, proof)]]] (edited in place when another refutation
    of a link is swapped in).  Writes the Lean file; returns the compile record."""
    rec, tries = None, 0
    while True:
        try:
            text = LC.full_file(law, [(g, p) for g, p, _, _ in final])
        except Exception as e:
            return {"ok": False, "stage": "translate", "errors": [f"{type(e).__name__}: {str(e)[:300]}"], "tries": tries}
        Path(path).write_text(text, encoding="utf-8")
        if not compile_lean:
            return {"ok": None, "stage": "not compiled", "tries": 0,
                    "sha256": hashlib.sha256(Path(path).read_bytes()).hexdigest()}
        rec = lean_compile(path, lean_timeout)
        rec["tries"] = tries + 1
        if rec["ok"] or tries >= max_retries:
            return rec
        k = _error_link(text, rec["errors"])
        rec["error_link"] = k
        if k is None or k >= len(final) or not final[k][3]:
            return rec
        s, p = final[k][3][0]                                        # another strategy's refutation of that link
        final[k] = [final[k][0], p, s, final[k][3][1:]]
        tries += 1


# ------------------------------------------------------------------ the driver
def certify_many(items: dict, out_dir, timeout=5.0, strategies=STRATS, workers=2, split=True, direct=True,
                 max_cuts=40, compile_lean=True, log=K.log, deadline=None, on_result=None) -> dict:
    """items: {id: (law_text, chain)}.  Returns {id: record}.  A record has "status": "certified" (Lean compiled,
    standard axioms only), "translated" (compile_lean=False), "failed" (with a "failure" report) or "not_run" (the
    wall budget `deadline` (time.time() value) was reached; call again with the same out_dir to resume)."""
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    timeout = min(float(timeout), MAX_TIMEOUT)
    workers = min(int(workers), 2)
    st = {}
    for iid, (law_text, chain) in items.items():
        st[iid] = {"law_text": law_text, "law": parse_law(law_text), "links": norm_chain(chain),
                   "acct": {"secs": 0.0, "jobs": 0, "batches": 0}, "direct": {}, "why": {}, "t0": time.time()}
    # ---- stage 1: every link of every law, pooled
    if direct:
        todo = {}
        for iid, s in st.items():
            goals = [g for g, _ in s["links"]]
            for i, g in enumerate(goals):
                todo[f"{iid}#k{i}"] = (iid, i, T.problem(s["law"], goals[:i], g))
        for wave, strats in enumerate((strategies[:2], strategies[2:])):
            if not todo or not strats:
                break
            pooled = {"secs": 0.0, "jobs": 0, "batches": 0}
            res = _prove({k: v[2] for k, v in todo.items()}, out_dir / f"direct_w{wave}.jsonl", timeout, strats,
                         workers, pooled, log)
            left = {}
            for k, (iid, i, p) in todo.items():
                s = st[iid]
                s["acct"]["secs"] = round(s["acct"]["secs"] + res[k]["secs"], 2)
                s["acct"]["jobs"] += len(strats)
                goals = [g for g, _ in s["links"]]
                good, errs = _pick(s["law"], goals[:i], goals[i], res[k]["alts"])
                w = s["why"].setdefault(i, {"by": {}, "translate_errors": []})
                w["by"].update(res[k]["by"])
                w["translate_errors"] += errs
                if good:
                    s["direct"][i] = good
                else:
                    left[k] = (iid, i, p)
            todo = left
    # ---- stage 2 and 3, law by law
    out = {}
    for iid, s in st.items():
        if deadline is not None and time.time() > deadline:
            out[iid] = {"id": iid, "law": s["law_text"], "status": "not_run"}
            continue
        law, links = s["law"], s["links"]
        final, lemmas, split_links, failure, report = [], [], [], None, []
        for i, (g, orig) in enumerate(links):
            if i in s["direct"]:
                good = s["direct"][i]
                final.append([g, good[0][1], good[0][0], good[1:]])
                report.append({"goal": _txt(g), "how": "direct", "strategy": good[0][0], "input_link": i})
            else:
                base = {"link": i, "goal": _txt(g), "direct": s["why"].get(i, {"by": {}, "translate_errors": []})}
                if not split:
                    failure = dict(base, reason="direct re-proof failed and splitting is off")
                    break
                cands = harvest(orig, law, lemmas, g)
                base["harvested"] = len(cands)
                if not orig:
                    failure = dict(base, reason="direct re-proof failed and the link has no original refutation to harvest")
                    break
                r = split_link(law, lemmas, g, cands, out_dir, f"{iid}_k{i}", timeout, strategies[:2], workers,
                               max_cuts, s["acct"], log, deadline)
                base["rounds"] = r["rounds"]
                if not r["ok"]:
                    failure = dict(base, reason=r["reason"], cuts_made=[_txt(e) for e, _, _, _ in r["links"]])
                    if r.get("resume"):
                        failure["resume"] = True
                    break
                split_links.append(i)
                for e, proof, strat, alts in r["links"]:
                    final.append([e, proof, strat, alts])
                    report.append({"goal": _txt(e), "how": "cut" if e is not g else "split-target", "strategy": strat,
                                   "input_link": i})
                    if e is not None and e is not g:
                        lemmas.append(e)
            if g is not None:
                lemmas.append(g)
        rec = {"id": iid, "law": s["law_text"], "links_in": len(links), "links_out": len(final),
               "split_links": split_links, "cuts_added": sum(1 for r_ in report if r_["how"] == "cut"),
               "prover_secs": s["acct"]["secs"], "prover_jobs": s["acct"]["jobs"], "timeout": timeout,
               "strategies": list(strategies), "chain": report, "failure": failure, "lean": None}
        if failure is not None and failure.get("resume"):
            out[iid] = {"id": iid, "law": s["law_text"], "status": "not_run"}
            continue
        if failure is None:
            safe = re.sub(r"[^A-Za-z0-9_]", "_", str(iid))
            lean_path = out_dir / f"{safe}.lean"
            rec["lean"] = build_and_compile(law, final, lean_path, compile_lean)
            rec["lean"]["file"] = str(lean_path).replace("\\", "/")
            for r_, f_ in zip(report, final):
                r_["strategy"] = f_[2]
            (out_dir / f"{safe}.chain.json").write_text(json.dumps(
                {"law": s["law_text"], "proofs": [[_txt(g), p] for g, p, _, _ in final]}))
            if rec["lean"]["ok"]:
                rec["status"] = "certified"
            elif rec["lean"]["ok"] is None:
                rec["status"] = "translated"
            else:
                rec["status"] = "failed"
                rec["failure"] = {"link": rec["lean"].get("error_link"), "reason": "Lean: " + rec["lean"].get("stage", "compile error"),
                                  "errors": rec["lean"].get("errors")}
        else:
            rec["status"] = "failed"
        rec["wall_secs"] = round(time.time() - s["t0"], 2)
        rec["written"] = K.now()
        out[iid] = rec
        if on_result:
            on_result(rec)
    return out


def certify(law_text, chain, out_dir, **kw) -> dict:
    """law_text: the law; chain: see norm_chain (for a bare collapse proof: [(None, original refutation text)]);
    out_dir: prover batches, <name>.lean and <name>.chain.json go here.  Keywords as in certify_many, plus name."""
    name = kw.pop("name", "cert")
    return certify_many({name: (law_text, chain)}, out_dir, **kw)[name]


def certify_combined(law_text, chain, out_dir, name="cert", compile_lean=True, lean_timeout=100.0, **kw) -> dict:
    """The consolidated route to a certificate for refutations that p8.lean_cert cannot translate (reviewer,
    2026-11-16; why: runs8/agents/recert/REVIEW.md).
      1. p8.lean_cert2 translates the ORIGINAL refutations (definitions, reorientation, folding, AVATAR with unit
         components): no prover call; the file <name>.lc2.lean is compiled by core Lean;
      2. only if a link has no original refutation, lean_cert2 raises (CertError: e.g. a non-unit AVATAR component)
         or Lean refuses the file: certificate by re-proof (certify above: clean strategies, splitting).
    Returns the record of the route that ended the call, with "route" ("lean_cert2" or "recert"); after a fall-back
    the attempt of route 1 is kept under "first_route".  Re-proof is also the route to use when the chain must be
    checkable by p8.eqcheck (clean refutations only)."""
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    links = norm_chain(chain)
    law = parse_law(law_text)
    safe = re.sub(r"[^A-Za-z0-9_]", "_", str(name))
    first = {"route": "lean_cert2"}
    t0 = time.time()
    if all(p for _, p in links):
        from p8 import lean_cert2 as LC2
        path = out_dir / f"{safe}.lc2.lean"
        try:
            text = LC2.full_file(law, [(g, p) for g, p in links])
            path.write_text(text, encoding="utf-8")
            first["lean"] = (lean_compile(path, lean_timeout) if compile_lean else
                             {"ok": None, "sha256": hashlib.sha256(path.read_bytes()).hexdigest()})
            first["lean"]["file"] = str(path).replace("\\", "/")
        except Exception as e:                                      # CertError or a parser error: fall back
            first["error"] = f"{type(e).__name__}: {str(e)[:300]}"
        ok = (first.get("lean") or {}).get("ok")
        if ok or (ok is None and "lean" in first):
            return {"id": name, "law": law_text, "status": "certified" if ok else "translated", "route": "lean_cert2",
                    "links_in": len(links), "links_out": len(links), "split_links": [], "cuts_added": 0,
                    "prover_secs": 0.0, "prover_jobs": 0, "failure": None, "lean": first["lean"],
                    "wall_secs": round(time.time() - t0, 2), "written": K.now()}
    else:
        first["error"] = "a link has no original refutation"
    rec = certify(law_text, chain, out_dir, name=name, compile_lean=compile_lean, **kw)
    rec["route"] = "recert"
    rec["first_route"] = first
    return rec


# ------------------------------------------------------------------ command line
def _load_results(out: Path) -> dict:
    f = out / "results.jsonl"
    res = {}
    if f.exists():
        for line in f.read_text().splitlines():
            r = json.loads(line)
            res[r["id"]] = r
    return res


def cmd_probe(a):
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    dev = json.loads((K.LAB / "runs8" / "sets" / "dev.json").read_text())["laws"]
    bad = K.firewall_keys()
    items, src = {}, {}
    for tier in a.tiers:
        f = K.LAB / "runs8" / "probe" / f"triv_tier{tier}.jsonl"
        for line in f.read_text().splitlines():
            r = json.loads(line)
            if r["status"] != "Theorem" or int(r["id"][1:]) >= a.max_id or r["id"] not in dev or r["id"] in items:
                continue
            assert K.key(parse_law(dev[r["id"]])) not in bad, "firewall"
            items[r["id"]] = (dev[r["id"]], [(None, r["proof"])])
            src[r["id"]] = {"tier": tier, "portfolio_secs": r["secs"]}
    if a.ids:
        items = {i: v for i, v in items.items() if i in set(a.ids)}
    done = _load_results(out)
    todo = {i: v for i, v in items.items() if i not in done}
    if a.limit:
        todo = dict(list(todo.items())[:a.limit])
    K.log(f"portfolio proofs with id below L{a.max_id:04d}: {len(items)} | done {len(done)} | this call {len(todo)}")
    if not todo:
        return cmd_table(a)

    def keep(rec):
        rec["source"] = src[rec["id"]]
        with (out / "results.jsonl").open("a") as fh:
            fh.write(json.dumps(rec) + "\n")
        K.log(rec["id"], rec["status"], f"links {rec['links_out']}", f"prover {rec['prover_secs']} s",
              "" if not rec["failure"] else rec["failure"]["reason"][:90])

    res = certify_many(todo, out, timeout=a.timeout, workers=a.workers, split=not a.no_split, direct=not a.force_split,
                       max_cuts=a.max_cuts, compile_lean=not a.no_lean, deadline=time.time() + a.wall, on_result=keep)
    left = [i for i, r in res.items() if r["status"] == "not_run"]
    if left:
        K.log(f"wall budget reached: {len(left)} laws left; run the same command again")
    cmd_table(a)


def cmd_table(a):
    out = Path(a.out)
    res = _load_results(out)
    rows = sorted(res.values(), key=lambda r: r["id"])
    print(f"{'id':8} {'status':10} {'in':>2} {'out':>3} {'cuts':>4} {'prover s':>8} {'lean s':>6}  axioms / failure")
    for r in rows:
        ln = r.get("lean") or {}
        tail = ln.get("axioms_line") if r["status"] == "certified" else ((r.get("failure") or {}).get("reason") or "")
        print(f"{r['id']:8} {r['status']:10} {r['links_in']:>2} {r['links_out']:>3} {r['cuts_added']:>4} "
              f"{r['prover_secs']:>8} {str(ln.get('secs', '')):>6}  {str(tail)[:110]}")
    cert = [r for r in rows if r["status"] == "certified"]
    summ = {"written": K.now(), "laws": len(rows), "certified": len(cert),
            "failed": sum(1 for r in rows if r["status"] == "failed"),
            "needed_split": sum(1 for r in rows if r["split_links"]),
            "certified_after_split": sum(1 for r in cert if r["split_links"]),
            "cuts_added": sum(r["cuts_added"] for r in rows),
            "prover_secs_total": round(sum(r["prover_secs"] for r in rows), 2),
            "prover_secs_certified": round(sum(r["prover_secs"] for r in cert), 2),
            "prover_jobs_total": sum(r["prover_jobs"] for r in rows),
            "lean_secs_total": round(sum((r.get("lean") or {}).get("secs", 0) or 0 for r in rows), 2),
            "axiom_lines": sorted({(r.get("lean") or {}).get("axioms_line") or "" for r in cert}),
            "failed_ids": [r["id"] for r in rows if r["status"] == "failed"]}
    (out / "summary.json").write_text(json.dumps(summ, indent=1))
    print(json.dumps(summ, indent=1))


def cmd_one(a):
    chain = [None]
    if a.chain:
        chain = json.loads(Path(a.chain).read_text())
        if isinstance(chain, dict):                                 # p8.chain.dump_states entry or <name>.chain.json
            chain = chain["proofs"]
    fn = certify_combined if a.combined else certify
    rec = fn(a.law, chain, a.out, timeout=a.timeout, workers=a.workers, split=not a.no_split,
             direct=not a.force_split, max_cuts=a.max_cuts, compile_lean=not a.no_lean, name=a.name)
    Path(a.out, f"{a.name}.result.json").write_text(json.dumps(rec, indent=1))
    print(json.dumps({k: v for k, v in rec.items() if k != "chain"}, indent=1))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("cmd", choices=["probe", "one", "table"])
    ap.add_argument("--out", required=True)
    ap.add_argument("--law")
    ap.add_argument("--chain")
    ap.add_argument("--name", default="cert")
    ap.add_argument("--tiers", type=int, nargs="+", default=[1, 2])
    ap.add_argument("--max-id", type=int, default=300)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--ids", nargs="+", help="probe: only these ids")
    ap.add_argument("--timeout", type=float, default=5.0)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--max-cuts", type=int, default=40)
    ap.add_argument("--wall", type=float, default=90.0, help="seconds after which no new law is started (resumable)")
    ap.add_argument("--no-split", action="store_true")
    ap.add_argument("--force-split", action="store_true", help="skip the direct stage (exercises the split path)")
    ap.add_argument("--no-lean", action="store_true")
    ap.add_argument("--combined", action="store_true",
                    help="one: p8.lean_cert2 on the original refutations first, re-proof only if needed")
    a = ap.parse_args(argv)
    K.low_priority()
    if a.cmd != "table" and not K.on_ac():
        K.log("on battery: not starting")
        return 2
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()

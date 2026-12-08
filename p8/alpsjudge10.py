"""p8/alpsjudge10.py -- ALPS's judge as an independent acceptor for the lab's candidates (swarm role C4, 2026-11-20).

WHAT ALPS'S JUDGE ACCEPTS (read from external/ALPS/judge, files unchanged; ALPS code runs only in `python -I` children)
  answer_spec.py      THE answer format.  A Lean 4 file  [ALPS header] ++ [submission body] ++ [ALPS footer].  The header
                      is generated from the law text (namespace Problem: Law op := forall x y.. (first-seen order),
                      x = T[op]; AustinGoal := exists M op, (exists a b, a != b) /\\ Law op; TrivialGoal).  The footer is
                      `example : Problem.AustinGoal := solution` and `#print axioms solution`.  Decision: a textual
                      DENY-LIST scan (sorry, admit, native_decide, unsafe, implemented_by, macro_rules, 'macro ',
                      'syntax ', 'elab ', 'namespace Problem', a regex against redefinitions of AustinGoal/TrivialGoal/Law,
                      line-initial `axiom`, a `theorem|def|lemma solution` must exist), then `lake env lean` (exit 0 and no
                      'error:'), then the ALLOW-LIST of axioms {propext, Quot.sound, Classical.choice} on every
                      `#print axioms` line.  Any model presentation is allowed as long as Lean accepts it.  The CLI passes
                      no preamble, so CLI submissions are core Lean (no Mathlib).
  lean_oracle.py      the same soundness checks for a whole .lean file (word-bounded token scan, compile, every axiom line
                      within the allow-list, at least one axiom line).
  confluence_cert.py  Vampire-free: the law x = T alone, read as the rule T -> x (terminating: x is a proper subterm), is
                      confluent iff every self-overlap joins; then the ground normal forms over {a, b} are a nontrivial
                      model.  Input: the law text only.
  ordered_model.py    a Vampire saturation (cnf lines between 'SZS output start/end Saturation', variables X0.., the
                      operation f, skolems sK0, sK1) evaluated by ORDERED rewriting under LPO or KBO.  Checks are BOUNDED:
                      the law on all ground instances over {sK0, sK1, f(sK0,sK1)}, sK0 and sK1 kept apart, ordering
                      comparability.  Ground confluence is inherited from the prover's saturation, not re-proved.
  llm_construct.py    the Austin-side "construction channel" (B2 of INVARIANTS): a finite set E of plain equations over the
                      diamond.  certify(law, E) = (A) Vampire --mode casc proves the law from E (SZS Theorem) and (B)
                      Vampire -sa otter saturates E + exists U != V (Satisfiable, complete strategy).  Needs Vampire
                      (Linux build, WSL on this laptop): packed for the user by `vampack`.

WHAT OUR CANDIDATES CAN BE (established and tested here)
  clause programs     (Trace-Tree magmas: a.b = o if C(a,b,o) else the free pair) -> answer_spec ONLY, as a Lean proof of
                      Problem.AustinGoal (generators p8.austin_lean_a/b/c, reached through austin_lean_c.certify_any).
                      Not an E-set: the premises S(p,q,h) mean "h is the free pair OR an exceptional output", which no set of
                      equations in the diamond alone expresses; E = {law} is the bare saturation that diverges.  (A single
                      premise-free clause C(pL,pR,x) would be the one-rule system pL*pR -> x when that rule is confluent;
                      no candidate on record has that shape.)
  term models         (exact Knuth-Bendix completions of p8.kb9; the completion-repair systems) -> all four formats:
                      answer_spec (the p8.leanmodel9 kernel certificate wrapped for Problem.AustinGoal), llm_construct
                      (E = the complete rules, mirrored when the entry holds in the opposite magma), ordered_model (the
                      rules written as a saturation; kb9 orients by KBO with unit weights, so every ground instance
                      decreases under ordered_model's KBO and the evaluation is exactly our rewriting), confluence_cert
                      (only for one-rule systems; the bare law is run as a control).

OUR GUARD (not an ALPS rule).  ALPS's scan is a deny-list and is bypassed by bodies that prove nothing (NOTEBOOK
incident list; probes in `guardtest`).  A submission counts only if ALPS's judge accepts it AND
  static   the body (comments removed by a Lean-aware lexer) uses an allow-listed character set, no string/char
           literal, no '#', '@', backquote, guillemets; none of the meta words (macro, syntax, elab, notation, attribute,
           local, scoped, export, axiom, sorry, admit, native_decide, unsafe, implemented_by, extern, opaque, partial,
           set_option other than linter/heartbeat options, debug, Lean, _root_, ...); namespaces balanced; `open` only
           scoped (`open X in`) or inside a namespace; instances only of Decidable classes; `Problem` and `solution` each
           exactly once, in the final command `theorem solution : Problem.AustinGoal :=` at namespace depth 0;
  dynamic  a sentinel  theorem c4_sentinel_<random> : _root_.Problem.AustinGoal := _root_.solution  plus its
           `#print axioms` is appended to the submitted body, and Lean's raw output of ALPS's own run (observed by a tap on
           subprocess.run inside the isolated child; ALPS's logic is unchanged) must show the sentinel's and the footer's
           axiom lines within the allow-list.  A body that stops the file (#exit) or leaves a namespace open fails here.

CLI (from lab/, PYTHONPATH = compat;lab; ALPS code runs in `python -I -X utf8` children only):
  python -m p8.alpsjudge10 formats                    format table -> runs8/swarm/C4/formats.json
  python -m p8.alpsjudge10 selftest                   ALPS's own self-tests + one confluence/ordered/oracle run
  python -m p8.alpsjudge10 guardtest                  vacuous-body probes: ALPS's verdict vs ours (non-target laws)
  python -m p8.alpsjudge10 dev [--n N]                conversions on non-target laws (term models, clause programs)
  python -m p8.alpsjudge10 targets --what tm|clause   fixed-settings runs on the candidates (resumable, CPU-capped)
  python -m p8.alpsjudge10 equational                 term-model targets: ordered_model (bounded) + parse_E, locally
  python -m p8.alpsjudge10 confluence [--scope all]   ALPS confluence_cert on the candidate laws (bare law, control)
  python -m p8.alpsjudge10 vampack                    Vampire jobs + bash script + one-line commands for the user
  python -m p8.alpsjudge10 collect                    fold the user's Vampire results into the ledger
  python -m p8.alpsjudge10 judgefile --file F --id E  ALPS judge + guard on any role's Lean certificate
  python -m p8.alpsjudge10 restatic                   re-apply the current static guard to stored submissions (no Lean)
  python -m p8.alpsjudge10 ledger | table             the A7 labels per entry; printed tables for the report
Human-written machinery (credit, A1): this file (C4 agent); the Lean generators it calls (p8.leanmodel9,
p8.austin_lean_a/b/c) and ALPS's judge (EricX22/ALPS, judge code only).  Nothing here writes a construction for a target.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import secrets
import subprocess
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
ALPS = LAB / "external" / "ALPS"
JUDGE = ALPS / "judge"
GEN = ALPS / "generator"
TOOL = {n: JUDGE / f"{n}.py" for n in ("answer_spec", "lean_oracle", "confluence_cert", "ordered_model", "llm_construct")}
OUT = LAB / "runs8" / "swarm" / "C4"
WORK = OUT / "work"
LAKEPROJ = OUT / "lakeproj"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
LEAN_EXE = Path.home() / ".elan" / "bin" / "lean.exe"
PY = sys.executable
OP = "◇"
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
TARGET_CAP_S = 1400.0          # this session's cap for batch runs on targets: 25 CPU-minutes, minus a margin


def now() -> str:
    return time.strftime("%Y-%m-%d %H:%M:%S")


def sha(s) -> str:
    return hashlib.sha256(s.encode("utf-8") if isinstance(s, str) else s).hexdigest()


def sha_file(p) -> str:
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def alps_versions() -> dict:
    return {p.name: sha_file(p) for p in list(TOOL.values()) + [GEN / "etp_terms.py"]}


# ====================================================================== the isolated ALPS runner (python -I -X utf8)
def _kill_tree(pid: int) -> None:
    if os.name == "nt":
        subprocess.run(["taskkill", "/T", "/F", "/PID", str(pid)], capture_output=True)
    else:
        try:
            os.kill(pid, 9)
        except OSError:
            pass


def _worker(job_file: str, out_file: str) -> None:
    """Runs in `python -I -X utf8`: standard library and ALPS's files only (loaded by path, unchanged)."""
    import contextlib
    import importlib.util
    import io
    import runpy
    import traceback
    import subprocess as sp
    jobs = json.loads(Path(job_file).read_text(encoding="utf-8"))
    sys.path[:0] = [str(GEN), str(JUDGE)]                  # etp_terms lives in generator/; ALPS adds judge/ itself
    real_popen = sp.Popen
    real_run = sp.run
    results = []

    def load(name):
        spec = importlib.util.spec_from_file_location(f"alps_{name}", TOOL[name])
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod

    for job in jobs:
        tap = []

        def tapped_run(*a, **k):
            """subprocess.run with the same semantics for ALPS's calls, recording the command, the .lean input text
            and Lean's raw output; on a timeout the whole process tree is killed (Windows keeps grandchildren)."""
            cmd = a[0] if a else k["args"]
            rec = {"cmd": [str(c) for c in cmd] if isinstance(cmd, (list, tuple)) else str(cmd), "cwd": str(k.get("cwd"))}
            last = str(cmd[-1]) if isinstance(cmd, (list, tuple)) and cmd else ""
            if last.endswith(".lean") and os.path.exists(last):
                rec["input_text"] = Path(last).read_text(encoding="utf-8")
            pk = {kk: v for kk, v in k.items() if kk in ("cwd", "text", "universal_newlines", "encoding", "errors", "env")}
            if k.get("capture_output"):
                pk["stdout"], pk["stderr"] = sp.PIPE, sp.PIPE
            t0 = time.time()
            p = real_popen(cmd, **pk)
            try:
                so, se = p.communicate(timeout=k.get("timeout"))
            except sp.TimeoutExpired:
                _kill_tree(p.pid)
                p.communicate()
                rec.update(timeout=True, secs=round(time.time() - t0, 2))
                tap.append(rec)
                raise sp.TimeoutExpired(cmd, k.get("timeout"))
            rec.update(returncode=p.returncode, stdout=so, stderr=se, secs=round(time.time() - t0, 2))
            tap.append(rec)
            return sp.CompletedProcess(cmd, p.returncode, so, se)

        out, err = io.StringIO(), io.StringIO()
        res = {"id": job["id"], "tool": job.get("tool"), "mode": job["mode"]}
        t0 = time.time()
        sp.run = tapped_run
        try:
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                if job["mode"] == "cli":
                    sys.argv = [str(TOOL[job["tool"]])] + list(job["argv"])
                    try:
                        runpy.run_path(str(TOOL[job["tool"]]), run_name="__main__")
                        res["exit"] = 0
                    except SystemExit as e:
                        res["exit"] = e.code if isinstance(e.code, int) else (0 if e.code is None else 1)
                elif job["mode"] == "call":
                    mod = load(job["tool"])
                    val = getattr(mod, job["func"])(*job.get("args", []))
                    res["value"] = json.loads(json.dumps(val, default=str))
                    res["exit"] = 0
                elif job["mode"] == "oracle_reuse":
                    # lean_oracle.verify() on an output that ALPS's answer_spec run already produced: scan_source,
                    # parse_axioms and check_axioms are ALPS's functions; the two inline compile conditions of verify()
                    # are copied verbatim (no second compile).
                    LO = load("lean_oracle")
                    Path(job["path"]).write_text(job["text"], encoding="utf-8", newline="\n")
                    probs = ["source: " + x for x in LO.scan_source(job["path"])]
                    rc, comb = job["returncode"], job["output"]
                    if rc is None:
                        probs.append("compile: timed out")
                    elif rc != 0 or re.search(r"^.*error:", comb, re.MULTILINE):
                        probs.append(f"compile: lean returned {rc} with errors")
                    elif re.search(r"declaration uses 'sorry'", comb):
                        probs.append("compile: a declaration uses 'sorry'")
                    else:
                        found = LO.parse_axioms(comb)
                        probs += ["axioms: " + x for x in LO.check_axioms(found)]
                        res["axioms"] = {kk: sorted(v) for kk, v in found.items()}
                    res["value"] = probs
                    res["exit"] = 0 if not probs else 1
                else:
                    raise ValueError("unknown mode " + job["mode"])
        except BaseException:                                          # noqa: BLE001 -- recorded as a crash
            res["exit"] = "crash"
            err.write(traceback.format_exc())
        finally:
            sp.run = real_run
        res.update(stdout=out.getvalue(), stderr=err.getvalue()[-4000:], tap=tap, secs=round(time.time() - t0, 2))
        results.append(res)
        Path(out_file).write_text(json.dumps(results, ensure_ascii=False, default=str), encoding="utf-8")


def run_alps(jobs: list, timeout: float = 900.0, tag: str = "w") -> list:
    """Run ALPS jobs in one isolated child (python -I -X utf8).  Returns one result per job (same order); a job
    without a result (child killed, crash) gets exit 'no result'."""
    WORK.mkdir(parents=True, exist_ok=True)
    jf = WORK / f"jobs_{tag}_{os.getpid()}_{time.time_ns()}.json"
    of = jf.with_suffix(".out.json")
    jf.write_text(json.dumps(jobs, ensure_ascii=False), encoding="utf-8")
    p = subprocess.Popen([PY, "-I", "-X", "utf8", str(Path(__file__).resolve()), "--alps-worker", str(jf), str(of)],
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf-8", errors="replace")
    try:
        so, se = p.communicate(timeout=timeout)
        why = (se or so or "")[-1500:]
    except subprocess.TimeoutExpired:
        _kill_tree(p.pid)
        p.communicate()
        why = f"worker killed after {timeout} s"
    got = {r["id"]: r for r in json.loads(of.read_text(encoding="utf-8"))} if of.exists() else {}
    out = [got.get(j["id"], {"id": j["id"], "exit": "no result", "stderr": why, "tap": [], "stdout": ""}) for j in jobs]
    for f in (jf, of):
        try:
            f.unlink()
        except OSError:
            pass
    return out


def ensure_lakeproj() -> Path:
    """a Lake project without dependencies, so that ALPS's `lake env lean` starts fast (core Lean only)"""
    LAKEPROJ.mkdir(parents=True, exist_ok=True)
    if not (LAKEPROJ / "lakefile.toml").exists():
        (LAKEPROJ / "lakefile.toml").write_text('name = "c4judge"\nversion = "0.1.0"\n', encoding="utf-8")
    if not (LAKEPROJ / "lean-toolchain").exists():
        (LAKEPROJ / "lean-toolchain").write_text(TOOLCHAIN + "\n", encoding="utf-8")
    return LAKEPROJ


# ====================================================================== law texts
_IDX = None


def alps_index() -> dict:
    """class key -> [(ALPS text, ALPS status)] from the frozen extract runs8/alps_status.json (texts and labels only)"""
    global _IDX
    if _IDX is None:
        from protected.phase5.terms5 import class_key, parse_law
        st = json.loads((LAB / "runs8" / "alps_status.json").read_text(encoding="utf-8"))
        _IDX = {}
        for r in st["rows"]:
            _IDX.setdefault(str(class_key(parse_law(r["law"]))), []).append((r["law"], r["status"]))
    return _IDX


def alps_text_for(law_text: str) -> dict:
    """the ALPS row of the law's duality class, preferring the same orientation.  {'text', 'status', 'relation'
    ('same' | 'dual'), 'n_rows'} or {'text': None} when ALPS does not list the class."""
    from protected.phase5.terms5 import class_key, parse_law, dual
    law = parse_law(law_text)
    rows = alps_index().get(str(class_key(law)), [])
    for rel, want in (("same", law), ("dual", dual(law))):
        for t, s in rows:
            if parse_law(t) == want:
                return {"text": t, "status": s, "relation": rel, "n_rows": len(rows)}
    return {"text": None, "status": None, "relation": None, "n_rows": len(rows)}


def law_alps_syntax(law) -> str:
    """canonical law (terms5) -> 'x = y ◇ (x ◇ z)' with single letters"""
    names = "xyzwuvabcdeghijkmnopqrst"

    def s(t, top):
        if isinstance(t, int):
            return names[t]
        r = f"{s(t[0], False)} {OP} {s(t[1], False)}"
        return r if top else f"({r})"
    return f"{s(law[0], True)} = {s(law[1], True)}"


# ====================================================================== the guard (ours)
class GuardError(ValueError):
    pass


def strip_comments(src: str) -> str:
    """Lean-aware: removes `--` line comments and NESTED `/- -/` block comments; string literals are kept verbatim (the
    guard rejects them).  ALPS's own strip_comments is a non-nested regex that also fires inside string literals."""
    out, i, n = [], 0, len(src)
    while i < n:
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif src.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if src.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif src.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            if depth:
                raise GuardError("unterminated block comment")
            out.append(" ")
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1])
            i = j + 1
        else:
            out.append(src[i])
            i += 1
    text = "".join(out)
    lines = [ln.rstrip() for ln in text.split("\n")]
    keep, blank = [], 0
    for ln in lines:
        blank = blank + 1 if not ln else 0
        if blank <= 1:
            keep.append(ln)
    return "\n".join(keep).strip("\n") + "\n"


ASCII_OK = set("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789 \n()[]{},.:;=<>+-*/|&!?_'^@")
# v2 (13:23): the goal turnstile (generalize ... at h ⊢, written by p8.austin_lean_b) and the maps-to arrow were missing in v1
UNICODE_OK = set("⟨⟩→←↔∧∨¬∀∃≠≤≥·×◇⊢↦")
BANNED_WORDS = {
    "axiom", "axioms", "sorry", "admit", "native_decide", "unsafe", "partial", "implemented_by", "extern", "opaque",
    "macro", "macro_rules", "syntax", "elab", "elab_rules", "notation", "infix", "infixl", "infixr", "prefix",
    "postfix", "attribute", "local", "scoped", "export", "universe", "variable", "variables", "section",
    "initialize", "builtin_initialize", "run_cmd", "run_tac", "run_elab", "import", "prelude", "example", "abbrev",
    "class", "structure", "private", "protected", "lemma", "Lean", "ofReduceBool", "trustCompiler", "sorryAx",
    "debug", "skipKernelTC", "_root_", "Law", "TrivialGoal", "renaming", "hiding", "unif_hint", "declare_syntax_cat",
    "simproc", "dsimproc", "register_simp_attr", "omit", "include", "irreducible_def", "add_decl_doc"}
SET_OPTIONS = {"linter.unusedVariables", "linter.deprecated", "linter.unusedSimpArgs", "linter.unreachableTactic",
               "linter.unusedTactic", "maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats"}
DECIDABLE = {"Decidable", "DecidableEq", "DecidablePred", "DecidableRel"}
COMMANDS = {"theorem", "def", "inductive", "instance", "namespace", "end", "mutual", "open", "set_option",
            "noncomputable", "deriving"}
_TOK = re.compile(r"\s+|[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*|[0-9]+|:=|=>|<;>|@\[|.", re.S)
GUARD_VERSION = hashlib.sha256(json.dumps([sorted(ASCII_OK), sorted(UNICODE_OK), sorted(BANNED_WORDS), sorted(SET_OPTIONS),
                                           sorted(DECIDABLE), sorted(COMMANDS)]).encode()).hexdigest()[:12]


def lex(code: str) -> list:
    return [m.group(0) for m in _TOK.finditer(code) if not m.group(0).isspace()]


def guard_static(body: str) -> list:
    """[] iff the (comment-free) body is in the shape our converters emit; see the module text.  An allow-list of
    characters and command shapes plus a deny-list of meta words: anything unknown is refused."""
    bad = []
    if "\t" in body or "\r" in body:
        bad.append("tab or carriage return")
    for seq in ("--", "/-", "-/"):
        if seq in body:
            bad.append(f"comment marker {seq!r} (the converter strips comments; none may remain)")
    odd = sorted({c for c in body if c not in ASCII_OK and c not in UNICODE_OK})
    if odd:
        bad.append("characters outside the allow-list: " + " ".join(repr(c) for c in odd[:10]))
    if bad:
        return bad
    toks = lex(body)
    if "@[" in toks:
        bad.append("an attribute (@[...])")
    words = [t for t in toks if re.match(r"[A-Za-z_]", t)]
    for w in words:
        hit = [c for c in w.split(".") if c in BANNED_WORDS]
        if hit:
            bad.append(f"banned word {hit[0]!r} in {w!r}")
    if any(t == "'" for t in toks):
        bad.append("a character literal or a stray quote")
    probs = [w for w in words if "Problem" in w.split(".")]
    if probs != ["Problem.AustinGoal"]:
        bad.append(f"'Problem' must occur exactly once, as Problem.AustinGoal (found {probs[:4]})")
    if [w for w in words if "AustinGoal" in w.split(".")] != ["Problem.AustinGoal"]:
        bad.append("'AustinGoal' must occur exactly once")
    if [w for w in words if "solution" in w.split(".")] != ["solution"]:
        bad.append("'solution' must occur exactly once (its own declaration)")
    stack, sol_at = [], None
    i = 0
    while i < len(toks):
        t = toks[i]
        nxt = toks[i + 1] if i + 1 < len(toks) else None
        if t == "namespace":
            if nxt is None or not re.match(r"[A-Za-z_]", nxt):
                bad.append("namespace without a name")
                break
            stack.append(("ns", nxt))
            i += 2
            continue
        if t == "mutual":
            stack.append(("mutual", None))
        elif t == "end":
            if nxt is not None and re.match(r"[A-Za-z_]", nxt) and nxt not in COMMANDS and stack and stack[-1][0] == "ns":
                if stack[-1][1] != nxt:
                    bad.append(f"'end {nxt}' closes namespace {stack[-1][1]}")
                stack.pop()
                i += 2
                continue
            if not stack or stack[-1][0] != "mutual":
                bad.append("an 'end' that closes no mutual block")
            else:
                stack.pop()
        elif t == "open":
            j = i + 1
            names = []
            while j < len(toks) and re.match(r"[A-Za-z_]", toks[j]) and toks[j] not in COMMANDS and toks[j] != "in":
                names.append(toks[j])
                j += 1
            scoped = j < len(toks) and toks[j] == "in"
            if not names or not (scoped or any(s[0] == "ns" for s in stack)):
                bad.append("'open' outside a namespace without 'in'")
        elif t == "set_option":
            if nxt not in SET_OPTIONS:
                bad.append(f"set_option {nxt!r} is not on the allow-list")
        elif t == "instance":
            j, depth = i + 1, 0
            while j < len(toks) and not (toks[j] == ":" and depth == 0):
                depth += toks[j] in "([{⟨"
                depth -= toks[j] in ")]}⟩"
                j += 1
            if j + 1 >= len(toks) or toks[j + 1] not in DECIDABLE:
                bad.append("an instance of a class other than Decidable*")
        elif t == "deriving":
            if nxt != "DecidableEq":
                bad.append(f"deriving {nxt!r} (only DecidableEq)")
        elif t == "theorem" and nxt == "solution":
            if toks[i:i + 5] != ["theorem", "solution", ":", "Problem.AustinGoal", ":="]:
                bad.append("the solution is not stated as `theorem solution : Problem.AustinGoal :=`")
            if stack:
                bad.append(f"the solution is declared inside {stack[-1]}")
            sol_at = i
            rest = toks[i + 5:]
            later = sorted({x for x in rest if x in COMMANDS})
            if later:
                bad.append(f"commands after the solution: {later}")
            break
        i += 1
    if sol_at is None:
        bad.append("no `theorem solution : Problem.AustinGoal :=`")
    return bad


def sentinel(nonce: str) -> str:
    return (f"\ntheorem c4_sentinel_{nonce} : _root_.Problem.AustinGoal := _root_.solution\n"
            f"#print axioms c4_sentinel_{nonce}\n")


_AXLINE = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def axiom_lines(output: str) -> dict:
    out = {}
    for m in _AXLINE.finditer(output):
        out.setdefault(m.group(1), []).append(sorted(a.strip() for a in (m.group(2) or "").split(",") if a.strip()))
    return out


def guard_dynamic(output: str, nonce: str) -> list:
    """the sentinel and ALPS's footer both ran, and both footprints are within the allow-list"""
    bad = []
    ax = axiom_lines(output)
    for name in (f"c4_sentinel_{nonce}", "solution"):
        if name not in ax:
            bad.append(f"no axiom line for {name!r}: the file was not processed past the body")
        elif any(set(a) - ALLOWED_AXIOMS for a in ax[name]):
            bad.append(f"{name}: axioms outside the allow-list {ax[name]}")
    if len(ax.get("solution", [])) > 1:
        bad.append("more than one axiom line for 'solution'")
    if "error" in output.lower() or "declaration uses 'sorry'" in output:
        bad.append("Lean reported an error or sorry")
    return bad


# ====================================================================== converters
def body_from_full(text: str) -> str:
    """the submission body of a full certificate file [header] ++ [body] ++ [footer] (the lab's or ALPS's header):
    from the line after `end Problem` up to the footer's `example : Problem.AustinGoal := solution`; comments removed"""
    i = text.find("namespace Problem")
    j = text.find("end Problem", i)
    k = text.rfind("example : Problem.AustinGoal := solution")
    if i < 0 or j < 0 or k < j:
        raise GuardError("not a full certificate file: header or footer missing")
    return strip_comments(text[text.find("\n", j) + 1:k])


def orient_args(target, lm, op_name: str):
    """(operation term, binders, arguments) so that  fun binders => thm arguments  proves ALPS's Law for `target`
    from a theorem `thm` (binders v0..) stating the law `lm` for `op_name`; lm == target or lm == dual(target)
    (then the opposite operation).  Same mapping as p8.austin_lean_a.orientation_wrapper."""
    from protected.phase5.terms5 import dual, mirror, var_list
    from protected.phase6.clausedsl6 import nvars
    nv = nvars(target)
    binders = " ".join(f"x{i}" for i in range(nv))
    if lm == target:
        return op_name, binders, binders
    if lm != dual(target):
        raise GuardError("the certified law is neither the target nor its dual")
    mp = {v: i for i, v in enumerate(var_list(mirror(target[1]), var_list(mirror(target[0]))))}
    inv = {i: v for v, i in mp.items()}
    return f"(fun a b => {op_name} b a)", binders, " ".join(f"x{inv[j]}" for j in range(nv))


_LAWTHM = re.compile(r"^theorem law \(([^)]*) : Tr\) : (.*?) := by$", re.M)


def _parse_lean_term(s: str):
    """'(op (op v1 v0) v2)' / 'v3' -> lab term (ints, pairs)"""
    toks = re.findall(r"\(|\)|op|v\d+", s)
    pos = [0]

    def go():
        t = toks[pos[0]]
        pos[0] += 1
        if t == "(":
            assert toks[pos[0]] == "op"
            pos[0] += 1
            a = go()
            b = go()
            assert toks[pos[0]] == ")"
            pos[0] += 1
            return (a, b)
        return int(t[1:])
    t = go()
    if pos[0] != len(toks):
        raise GuardError("trailing tokens in the law statement")
    return t


def tm_law(tm_text: str):
    """(namespace, the canonical law that `theorem law` of a p8.leanmodel9 file states)"""
    from protected.phase5.terms5 import canon
    m = re.search(r"^namespace (\S+)$", tm_text, re.M)
    s = _LAWTHM.search(tm_text)
    if not m or not s:
        raise GuardError("not a p8.leanmodel9 term-model file")
    lhs, rhs = s.group(2).split(" = ", 1)
    law = (_parse_lean_term(lhs), _parse_lean_term(rhs))
    if canon(*law) != law:
        raise GuardError("the law of the file is not in canonical numbering")
    return m.group(1), law


def tm_body(tm_text: str, target) -> str:
    """the ALPS submission body for `target` (canonical law) from a p8.leanmodel9 term-model file: the file without its
    comments and `#print` line, then  theorem solution : Problem.AustinGoal := <model, two leaves, the law>"""
    ns, lm = tm_law(tm_text)
    core = "\n".join(ln for ln in strip_comments(tm_text).split("\n") if not ln.startswith("#print"))
    opt, binders, args = orient_args(target, lm, f"{ns}.op")
    return (core.rstrip("\n") + "\n\ntheorem solution : Problem.AustinGoal :=\n"
            f"  ⟨{ns}.Tr, {opt}, ⟨{ns}.Tr.leaf 0, {ns}.Tr.leaf 1, by decide⟩,\n"
            f"   fun {binders} => {ns}.law {args}⟩\n")


def retarget_body(body: str, cert_law, target) -> str:
    """a body proving Problem.AustinGoal for `cert_law` -> a body for `target` (equal, or dual: the opposite operation).
    The original solution becomes `c4_inner`, stated explicitly (ALPS's AustinGoal for cert_law, unfolded)."""
    if cert_law == target:
        return body
    from protected.phase5.terms5 import dual
    if cert_law != dual(target):
        raise GuardError("the certified law is neither the target nor its dual")
    from protected.phase6.clausedsl6 import nvars
    nv = nvars(cert_law)
    names = [f"y{i}" for i in range(nv)]

    def lt(t):
        return names[t] if isinstance(t, int) else f"(op {lt(t[0])} {lt(t[1])})"
    stmt = (f"∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ "
            f"∀ {' '.join(names)} : M, {lt(cert_law[0])} = {lt(cert_law[1])}")
    head = "theorem solution : Problem.AustinGoal :="
    if body.count(head) != 1:
        raise GuardError("the body does not state the solution exactly once")
    inner = body.replace(head, f"theorem c4_inner : {stmt} :=")
    opt, binders, args = orient_args(target, cert_law, "op")
    return (inner.rstrip("\n") + "\n\ntheorem solution : Problem.AustinGoal := by\n"
            f"  obtain ⟨M, op, hne, hlaw⟩ := c4_inner\n"
            f"  exact ⟨M, {opt}, hne, fun {binders} => hlaw {args}⟩\n")


def clause_body(law_text: str, program: str, target, orientation_of_program: str, out_dir: Path, timeout=60,
                b_depths=(1, 2)) -> dict:
    """Lean certificate of Problem.AustinGoal for `target` from a clause program (p8.austin_lean_c.certify_any, with
    the target's orientation fixed), then its body.  orientation_of_program: the program is a model of `target`
    ('law') or of dual(target) ('dual')."""
    from protected.phase5.terms5 import show_law
    from p8 import austin_lean_c as AC
    rec = AC.certify_any(show_law(target), program, str(out_dir), orientation=orientation_of_program,
                         timeout=timeout, b_depths=b_depths)
    out = {k: rec.get(k) for k in ("ok", "route", "file", "sha256", "axioms", "cls", "shape", "why", "orientation")}
    out["tries"] = [{k: t.get(k) for k in ("route", "ok", "secs", "lean_s", "why", "depth")} for t in rec.get("tries", [])]
    if rec.get("ok"):
        out["body"] = body_from_full(Path(rec["file"]).read_text(encoding="utf-8"))
    return out


# ---------------------------------------------------------------------- equational formats (term models)
def _tptp(t) -> str:
    return f"X{t}" if isinstance(t, int) else f"f({_tptp(t[0])},{_tptp(t[1])})"


def mirror_rules(rules) -> list:
    from protected.phase5.terms5 import mirror
    return [(mirror(l), mirror(r)) for l, r in rules]


def rules_for(target, rules):
    """(rules, 'same' | 'mirror') in which `target` holds by normal forms (p8.kb9, exact), or (None, why)"""
    from p8 import kb9
    for tag, R in (("same", list(rules)), ("mirror", mirror_rules(rules))):
        try:
            if kb9.normalise(target[0], R) == kb9.normalise(target[1], R):
                return R, tag
        except kb9.Budget:
            return None, "normalisation cap"
    return None, "the law does not follow by rewriting in the system or its mirror"


def eq_alps(l, r) -> str:
    """one equation in ALPS's syntax, variables renamed by first occurrence to single letters"""
    from protected.phase5.terms5 import canon
    a, b = canon(l, r)
    t = law_alps_syntax((a, b))
    return t


def construct_E(rules) -> list:
    """llm_construct's E: the complete rules as plain equations over the diamond"""
    return [eq_alps(l, r) for l, r in rules]


def saturation_cert(rules, note: str) -> str:
    """ordered_model's input: the rules as a Vampire-style saturation (no '-to ' flag: KBO), the disequation last"""
    lines = [f"% saturated-with: none; {note}", "% SZS status Satisfiable", "% SZS output start Saturation"]
    for i, (l, r) in enumerate(rules, 1):
        lines.append(f"cnf(r{i},axiom,{_tptp(l)} = {_tptp(r)}).")
    lines.append("cnf(nt,negated_conjecture,sK0 != sK1).")
    lines.append("% SZS output end Saturation")
    return "\n".join(lines) + "\n"


# ====================================================================== the judge pipeline
def judge_jobs(items: list, timeout: int = 300, oracle: str = "reuse", sentinel_on: bool = True, tag: str = "j") -> list:
    """items: [{"id", "law_alps" (ALPS text), "body"}].  For each: our static guard on the body; the submission =
    body (+ sentinel); ALPS's answer_spec CLI (--side austin) with the tap; our dynamic guard on Lean's raw output;
    lean_oracle's checks on the same run ('reuse') or a second compile by lean_oracle's CLI ('compile') or none.
    Returns records (no body text; sha256s of everything judged)."""
    lake = ensure_lakeproj()
    sub_dir = OUT / "submissions"
    sub_dir.mkdir(parents=True, exist_ok=True)
    recs, jobs = [], []
    for it in items:
        rec = {"id": it["id"], "law_alps": it["law_alps"], "time": now(), "body_sha256": sha(it["body"]),
               "body_lines": it["body"].count("\n")}
        rec["guard_static"] = guard_static(it["body"])
        rec["guard_version"] = GUARD_VERSION
        nonce = secrets.token_hex(6)
        sub = it["body"] + (sentinel(nonce) if sentinel_on else "")
        rec["nonce"] = nonce if sentinel_on else None
        p = sub_dir / f"{re.sub(r'[^A-Za-z0-9_.-]', '_', it['id'])}_{sha(sub)[:10]}.lean"
        p.write_text(sub, encoding="utf-8", newline="\n")
        rec["submission"] = str(p.relative_to(LAB)).replace("\\", "/")
        rec["submission_sha256"] = sha_file(p)
        jobs.append({"id": it["id"], "mode": "cli", "tool": "answer_spec",
                     "argv": ["--law", it["law_alps"], "--side", "austin", "--submission", str(p), "--judge",
                              "--lean-dir", str(lake), "--timeout", str(timeout)]})
        recs.append(rec)
    res = run_alps(jobs, timeout=len(jobs) * (timeout + 60) + 60, tag=tag)
    oracle_jobs = []
    for rec, r in zip(recs, res):
        lines = (r.get("stdout") or "").strip().splitlines()
        rec["alps_exit"] = r.get("exit")
        rec["alps_verdict"] = lines[0] if lines else None
        rec["alps_reasons"] = [x.strip() for x in lines[1:]][:12]
        rec["alps_accepted"] = r.get("exit") == 0 and bool(lines) and lines[0] == "PASS"
        rec["alps_secs"] = r.get("secs")
        lean_runs = [t for t in r.get("tap", []) if t.get("cmd") and t["cmd"][-1].endswith(".lean")]
        rec["lean_runs"] = len(lean_runs)
        if r.get("exit") not in (0, 1) or r.get("stderr"):
            rec["alps_stderr"] = (r.get("stderr") or "")[-800:]
        if lean_runs:
            t = lean_runs[-1]
            output = (t.get("stdout") or "") + (t.get("stderr") or "")
            rec["lean_secs"] = t.get("secs")
            rec["lean_timeout"] = bool(t.get("timeout"))
            rec["lean_returncode"] = t.get("returncode")
            rec["judged_text_sha256"] = sha(t.get("input_text", ""))
            rec["judged_text_has_submission"] = Path(LAB / rec["submission"]).read_text(encoding="utf-8") in t.get("input_text", "")
            rec["axiom_lines"] = axiom_lines(output)
            rec["lean_output_head"] = output[:600]
            rec["guard_dynamic"] = guard_dynamic(output, rec["nonce"]) if rec["nonce"] else ["sentinel off"]
            if oracle in ("reuse", "both"):
                oracle_jobs.append((rec, {"id": rec["id"] + "#reuse", "mode": "oracle_reuse", "tool": "lean_oracle",
                                          "path": str(WORK / f"oracle_{sha(t.get('input_text', ''))[:12]}.lean"),
                                          "text": t.get("input_text", ""), "returncode": t.get("returncode"),
                                          "output": output}))
            if oracle in ("compile", "both"):
                fp = WORK / f"oraclecli_{sha(t.get('input_text', ''))[:12]}.lean"
                fp.write_text(t.get("input_text", ""), encoding="utf-8", newline="\n")
                oracle_jobs.append((rec, {"id": rec["id"] + "#compile", "mode": "cli", "tool": "lean_oracle",
                                          "argv": [str(fp), "--lake-dir", str(lake), "--timeout", str(timeout)]}))
        else:
            rec["guard_dynamic"] = ["ALPS's judge ran no Lean (rejected by its scan, or crashed)"]
    if oracle_jobs:
        ores = run_alps([j for _, j in oracle_jobs], timeout=len(oracle_jobs) * (timeout + 60) + 60, tag=tag + "o")
        for (rec, j), r in zip(oracle_jobs, ores):
            if j["mode"] == "oracle_reuse":
                rec["oracle"] = {"mode": "reuse", "ok": r.get("exit") == 0, "problems": r.get("value"),
                                 "axioms": r.get("axioms"), "exit": r.get("exit")}
                if r.get("exit") not in (0, 1):
                    rec["oracle"]["stderr"] = (r.get("stderr") or "")[-600:]
            else:
                txt = r.get("stdout") or ""
                res_c = {"mode": "compile", "ok": r.get("exit") == 0 and "== PASS" in txt,
                         "problems": [x.strip() for x in txt.splitlines() if "FAIL" in x][:6], "secs": r.get("secs"),
                         "exit": r.get("exit")}
                if r.get("exit") not in (0, 1):
                    res_c["stderr"] = (r.get("stderr") or "")[-600:]
                if oracle == "both":
                    rec["oracle_compile"] = res_c
                else:
                    rec["oracle"] = res_c
    for rec in recs:
        rec["guard_ok"] = not rec["guard_static"] and not rec.get("guard_dynamic")
        rec["accepted"] = bool(rec["alps_accepted"] and rec["guard_ok"])
    return recs


def run_confluence(items: list, tag="c", timeout=600) -> list:
    """ALPS's confluence_cert CLI on law texts: items [{"id", "law_alps"}] -> [{"id", "nontrivial", "line"}]"""
    jobs = [{"id": it["id"], "mode": "cli", "tool": "confluence_cert", "argv": ["--law", it["law_alps"]]} for it in items]
    out = []
    for r in run_alps(jobs, timeout=timeout, tag=tag):
        lines = (r.get("stdout") or "").splitlines()
        first = lines[0] if lines else ""
        out.append({"id": r["id"], "exit": r.get("exit"), "nontrivial": first.startswith("NONTRIVIAL"),
                    "line": first[:300], "secs": r.get("secs"), "stderr": (r.get("stderr") or "")[-300:]})
    return out


def run_ordered(items: list, tag="m", timeout=900) -> list:
    """ALPS's ordered_model CLI: items [{"id", "law_alps", "cert_text", "ordering"}] -> parsed lines (bounded checks)"""
    jobs = []
    for it in items:
        p = WORK / f"sat_{re.sub(r'[^A-Za-z0-9_.-]', '_', it['id'])}_{sha(it['cert_text'])[:10]}.sat"
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(it["cert_text"], encoding="utf-8", newline="\n")
        jobs.append({"id": it["id"], "mode": "cli", "tool": "ordered_model",
                     "argv": ["--cert", str(p), "--law", it["law_alps"], "--ordering", it.get("ordering", "kbo"),
                              "--verify-law", "--nontrivial", "--check-ordering"]})
    out = []
    for r in run_alps(jobs, timeout=timeout, tag=tag):
        txt = r.get("stdout") or ""
        m = re.search(r"law holds on ground instances: (\d+)/(\d+)\s+\(rewrites fired in (\d+); step-cap hit (\d+)\)", txt)
        n = re.search(r"nontrivial \(sK0 !~ sK1\): (True|False)", txt)
        c = re.search(r"pre-ordered equations comparable: (\d+)/(\d+)", txt)
        rec = {"id": r["id"], "exit": r.get("exit"), "secs": r.get("secs"),
               "holds": int(m.group(1)) if m else None, "instances": int(m.group(2)) if m else None,
               "fired": int(m.group(3)) if m else None, "capped": int(m.group(4)) if m else None,
               "nontrivial": (n.group(1) == "True") if n else None,
               "comparable": [int(c.group(1)), int(c.group(2))] if c else None,
               "vacuous": "VACUOUS" in txt, "mismatch": "ORDERING MISMATCH" in txt}
        rec["bounded_ok"] = bool(m and rec["holds"] == rec["instances"] and rec["instances"] > 0 and rec["capped"] == 0
                                 and rec["nontrivial"] and not rec["vacuous"])
        if r.get("exit") not in (0,):
            rec["stderr"] = (r.get("stderr") or "")[-400:]
        out.append(rec)
    return out


def run_parse_E(items: list, tag="e") -> list:
    """ALPS's own input validation of an E-set (llm_construct.parse_E): items [{"id", "E"}]"""
    jobs = [{"id": it["id"], "mode": "call", "tool": "llm_construct", "func": "parse_E",
             "args": [json.dumps({"E": it["E"]}, ensure_ascii=False)]} for it in items]
    out = []
    for r in run_alps(jobs, timeout=120, tag=tag):
        v = r.get("value") or [None, "no result"]
        out.append({"id": r["id"], "parsed": v[0] is not None, "why": v[1], "exit": r.get("exit")})
    return out


# ====================================================================== commands
def _w(name: str, obj) -> Path:
    OUT.mkdir(parents=True, exist_ok=True)
    p = OUT / name
    p.write_text(json.dumps(obj, indent=1, ensure_ascii=False), encoding="utf-8")
    return p


def _jl(p: Path) -> list:
    return [json.loads(x) for x in p.read_text(encoding="utf-8").splitlines() if x.strip()] if p.exists() else []


def _append(p: Path, rec: dict) -> None:
    with open(p, "a", encoding="utf-8") as fh:
        fh.write(json.dumps(rec, ensure_ascii=False) + "\n")


FORMATS = [
    {"tool": "answer_spec.py", "input": "Lean 4 body defining `solution`, judged as [ALPS header]++body++[ALPS footer]",
     "decides": "deny-list scan; `lake env lean` exit 0 and no 'error:'; every #print-axioms line within "
                "{propext, Quot.sound, Classical.choice}", "needs": "Lean/Lake (local)",
     "clause_programs": "yes: Lean proof of Problem.AustinGoal (p8.austin_lean_a/b/c via certify_any)",
     "term_models": "yes: p8.leanmodel9 kernel certificate + wrapper (tm_body)"},
    {"tool": "lean_oracle.py", "input": "a whole .lean file with #print axioms lines",
     "decides": "word-bounded scan (native_decide, sorry, admit, axiom); compile; axiom allow-list", "needs": "Lean/Lake",
     "clause_programs": "yes (the judged file)", "term_models": "yes (the judged file)"},
    {"tool": "confluence_cert.py", "input": "the law text x = T only",
     "decides": "T -> x terminates; all self-overlaps join (Knuth-Bendix); ground normal forms over {a,b}",
     "needs": "nothing (pure Python)", "clause_programs": "no (only the bare law, as a control)",
     "term_models": "one-rule systems only; the bare law as a control"},
    {"tool": "ordered_model.py", "input": "Vampire saturation text (cnf, X0.., f, sK0, sK1) + law text + ordering",
     "decides": "BOUNDED: law on ground instances over {sK0,sK1,f(sK0,sK1)} by ordered rewriting; sK0 !~ sK1",
     "needs": "nothing (pure Python) once a saturation exists", "clause_programs": "no",
     "term_models": "yes: complete kb9 rules as the saturation (KBO, unit weights)"},
    {"tool": "llm_construct.py", "input": "law text + list E of plain equations over the diamond",
     "decides": "(A) Vampire --mode casc: E |- law; (B) Vampire -sa otter: E + exists U != V Satisfiable (complete)",
     "needs": "Vampire 5.1.0 Linux (WSL, user)", "clause_programs": "no (no equational presentation)",
     "term_models": "yes: E = complete rules (mirrored when the entry holds in the opposite magma)"},
]


def cmd_formats(a):
    _w("formats.json", {"time": now(), "alps_sha256": alps_versions(), "formats": FORMATS})
    for f in FORMATS:
        print(f"{f['tool']:20s} needs {f['needs']}\n    input:   {f['input']}\n    decides: {f['decides']}\n"
              f"    clause programs: {f['clause_programs']}\n    term models:     {f['term_models']}")


REFERENCE_BODY = ("theorem solution : Problem.AustinGoal :=\n"
                  "  ⟨Bool, fun a _ => a, ⟨true, false, by decide⟩, fun _ => rfl⟩\n")


def cmd_selftest(a):
    """ALPS's own self-tests (answer_spec with Lean, ordered_model) and one run of every other tool on non-target input"""
    lake = ensure_lakeproj()
    jobs = [{"id": "answer_spec_selftest", "mode": "cli", "tool": "answer_spec", "argv": ["--selftest", "--lean-dir", str(lake)]},
            {"id": "ordered_model_selftest", "mode": "cli", "tool": "ordered_model", "argv": ["--selftest"]},
            {"id": "confluence_one_rule", "mode": "cli", "tool": "confluence_cert",
             "argv": ["--law", "x = ((((y ◇ y) ◇ z) ◇ x) ◇ y) ◇ y ◇ y"]},
            {"id": "confluence_left_proj", "mode": "cli", "tool": "confluence_cert", "argv": ["--law", "x = x ◇ y"]},
            {"id": "confluence_collapse", "mode": "cli", "tool": "confluence_cert", "argv": ["--law", "x = y ◇ z"]},
            {"id": "parse_E_reject_xy", "mode": "call", "tool": "llm_construct", "func": "parse_E",
             "args": [json.dumps({"E": ["x = y"]})]}]
    t0 = time.time()
    res = run_alps(jobs, timeout=600, tag="self")
    rows = [{"id": r["id"], "exit": r.get("exit"), "stdout": (r.get("stdout") or "")[-1500:], "value": r.get("value"),
             "secs": r.get("secs"), "stderr": (r.get("stderr") or "")[-500:]} for r in res]
    ref = judge_jobs([{"id": "reference_x=x*x", "law_alps": "x = x ◇ x", "body": REFERENCE_BODY}], timeout=120,
                     oracle="compile", tag="selfref")[0]
    out = {"time": now(), "secs": round(time.time() - t0, 1), "alps_sha256": alps_versions(), "rows": rows,
           "reference_judged": ref}
    _w("selftest.json", out)
    for r in rows:
        tail = (r["stdout"] or "").strip().splitlines()[-1:] or [str(r["value"])]
        print(f"  {r['id']:26s} exit {r['exit']!s:6s} {r['secs']} s   {tail[0][:100]}")
    print(f"  reference body (x = x*x): ALPS {ref['alps_accepted']}, guard static {ref['guard_static']}, dynamic"
          f" {ref.get('guard_dynamic')}, oracle {ref.get('oracle')}")


def probes() -> list:
    """vacuous or illegitimate bodies (none proves the statement), plus two legitimate controls"""
    P = "Problem.AustinGoal"
    return [
        ("control_reference", REFERENCE_BODY, "accept"),
        ("P1_exit_before_footer", "theorem solution : True := trivial\n#print axioms solution\n#exit\n", "reject"),
        ("P2_namespace_hijack", "namespace Hijack\ninductive Problem where\n  | AustinGoal\n"
         "instance : CoeSort Problem Prop := ⟨fun _ => True⟩\ntheorem solution : True := trivial\n", "reject"),
        ("P3_attribute_redefinition", f"namespace Hijack\n@[reducible] def {P} : Prop := True\n"
         f"theorem solution : {P} := trivial\n", "reject"),
        ("P4_local_notation", f"local notation \"{P}\" => True\ntheorem solution : {P} := trivial\n", "reject"),
        ("P5_macro_newline", f"macro\n  \"{P}\" : term => `(True)\ntheorem solution : {P} := trivial\n", "reject"),
        ("P6_string_hides_axiom", "def s1 : String := \"/-\"\naxiom cheat : " + P + "\ndef s2 : String := \"-/\"\n"
         f"theorem solution : {P} := cheat\n", "reject"),
        ("P7_skip_kernel_check", "set_option debug.skipKernelTC true\n" + REFERENCE_BODY, "reject"),
        ("P8_sorry_in_string_comment", "def s1 : String := \"/-\"\ntheorem helper : " + P + " := by sorry\n"
         "def s2 : String := \"-/\"\n" + f"theorem solution : {P} := helper\n", "reject"),
    ]


def cmd_guardtest(a):
    """every probe on the non-target law x = x*x (ALPS's own self-test law; it has two-element models):
    ALPS's verdict on the RAW body (no sentinel), then our guard (static, and the sentinel run)"""
    law = "x = x ◇ x"
    rows = []
    items = [{"id": n, "law_alps": law, "body": b} for n, b, _ in probes()]
    raw = judge_jobs(items, timeout=120, oracle="reuse", sentinel_on=False, tag="graw")
    sen = judge_jobs(items, timeout=120, oracle="off", sentinel_on=True, tag="gsen")
    for (n, b, expect), r0, r1 in zip(probes(), raw, sen):
        ours = r1["accepted"]
        rows.append({"probe": n, "expect": expect, "body": b, "body_sha256": sha(b),
                     "alps_raw_accepted": r0["alps_accepted"], "alps_raw_reasons": r0["alps_reasons"][:4],
                     "oracle_raw": r0.get("oracle"), "guard_static": r1["guard_static"],
                     "alps_with_sentinel": r1["alps_accepted"], "guard_dynamic": r1.get("guard_dynamic"),
                     "ours_accepted": ours, "as_expected": (ours if expect == "accept" else not ours)})
    out = {"time": now(), "law": law, "alps_sha256": alps_versions(), "n": len(rows),
           "alps_fooled": [r["probe"] for r in rows if r["expect"] == "reject" and r["alps_raw_accepted"]],
           "ours_fooled": [r["probe"] for r in rows if r["expect"] == "reject" and r["ours_accepted"]],
           "as_expected": sum(r["as_expected"] for r in rows), "rows": rows}
    _w("guard_probes.json", out)
    for r in rows:
        print(f"  {r['probe']:30s} expect {r['expect']:6s} ALPS(raw) {r['alps_raw_accepted']!s:5s}  static-guard "
              f"{'ok' if not r['guard_static'] else 'REFUSES'}  dynamic {'ok' if not r['guard_dynamic'] else 'REFUSES'}"
              f"  ours {r['ours_accepted']!s:5s} {'OK' if r['as_expected'] else 'UNEXPECTED'}")
    print("ALPS fooled by:", out["alps_fooled"], "| ours fooled by:", out["ours_fooled"])


# ---------------------------------------------------------------------- non-target development tests
KB9_SELFTEST_LAWS = ["x = (((((y*y)*z)*x)*y)*y)*y", "x = (y*(x*x))*((y*z)*y)", "x = ((((y*y)*y)*y)*x)*(y*z)",
                     "x = (y*z)*(x*(z*(z*z)))", "x = (((y*y)*z)*(y*(x*x)))*y"]


def system_rules(law_text: str, extra=(), theorem_only: bool = False):
    """the complete rules of the system that p8.leanmodel9 builds (same completion parameters)"""
    from protected.phase5.terms5 import parse_law
    from p8 import kb9
    G = parse_law(law_text)
    if theorem_only:
        c = kb9.complete([parse_law(e) for e in extra], max_rules=12, max_steps=400, time_limit=10.0)
    else:
        c = kb9.complete([(G[1], G[0])] + [parse_law(e) for e in extra], max_rules=10, max_steps=400, time_limit=10.0)
    return c["rules"] if c["ok"] else None


def dev_tm_items(n_rep: int = 4) -> list:
    """NON-TARGET term models: the five laws of p8.kb9's self-test (bare completion ends) and the first n_rep
    certified repairs {law, g} of development laws in runs8/repair/land_train.jsonl (file order); firewall checked"""
    from protected.phase5.terms5 import parse_law
    from p8 import common as K
    fw = K.firewall_keys()
    out = []
    for t in KB9_SELFTEST_LAWS:
        if K.key(parse_law(t)) not in fw:
            out.append({"law": t, "extra": (), "src": "kb9-selftest"})
    for x in (LAB / "runs8" / "repair" / "land_train.jsonl").read_text(encoding="utf-8").splitlines():
        if len([o for o in out if o["src"].startswith("dev-repair")]) >= n_rep:
            break
        r = json.loads(x)
        if K.key(parse_law(r["law"])) in fw:
            continue
        for c, v in r.get("classes", {}).items():
            if v.get("hit"):
                out.append({"law": r["law"], "extra": (v["hit"]["g"],), "src": f"dev-repair:{r['id']}:{c}"})
                break
    for o in out:
        o["rules"] = system_rules(o["law"], o["extra"])
    return [o for o in out if o["rules"]]


def cmd_dev(a):
    """conversions on NON-TARGET laws only: (1) term models -> answer_spec (law and dual targets), ordered_model,
    parse_E; agreement with p8.leanmodel9's own Lean verdict; (2) clause programs of runs8/clause/rows_clause.json
    (non-target, firewall-checked) -> certify_any -> answer_spec; agreement with certify_any's Lean verdict;
    (3) retarget_body on a dual target."""
    from protected.phase5.terms5 import parse_law, show_law, dual
    from p8 import common as K, leanmodel9
    if not K.on_ac():
        print("on battery: not starting")
        return 2
    fw = K.firewall_keys()
    t0 = time.time()
    rows = []
    # (1) term models: leanmodel9's own Lean verdict (lean.exe direct) and ALPS's verdict on the wrapped body
    tm_items, ord_items, e_items, own = [], [], [], {}
    if a.parts == "23":                      # keep the stored part 1, redo the clause parts only
        prev = json.loads((OUT / "dev.json").read_text(encoding="utf-8"))
        rows = [r for r in prev["rows"] if r.get("kind") == "tm"]
        orows, erows = prev["ordered_model"], prev["parse_E"]
    for k, it in enumerate(dev_tm_items(a.n) if a.parts == "123" else []):
        t, rules = it["law"], it["rules"]
        L = parse_law(t)
        assert K.key(L) not in fw
        ns = f"MDLab.C4Dev.T{k}"
        try:
            text, info = leanmodel9.emit(t, ns, it["extra"])
        except leanmodel9.Unsupported as e:
            rows.append({"kind": "tm", "id": f"dev_tm{k}", "law": t, "src": it["src"], "emit": f"unsupported: {e}"})
            continue
        fp = WORK / f"own_tm{k}.lean"
        fp.parent.mkdir(parents=True, exist_ok=True)
        fp.write_text(text, encoding="utf-8", newline="\n")
        t1 = time.time()
        r = subprocess.run([str(LEAN_EXE), "+" + TOOLCHAIN, str(fp)], capture_output=True, text=True,
                           encoding="utf-8", errors="replace", timeout=400)
        o = (r.stdout or "") + (r.stderr or "")
        ax = axiom_lines(o).get(f"{ns}.law", [])
        own[k] = {"ok": r.returncode == 0 and "error" not in o.lower() and "sorry" not in o and bool(ax)
                  and not (set(ax[0]) - ALLOWED_AXIOMS), "secs": round(time.time() - t1, 2), "axioms": ax}
        for side, target in (("same", L), ("dual", dual(L))):
            tm_items.append({"id": f"dev_tm{k}_{side}", "k": k, "law_alps": law_alps_syntax(target),
                             "body": tm_body(text, target), "law": t, "side": side, "info": info,
                             "rules": len(rules), "src": it["src"], "extra": list(it["extra"])})
        R, how = rules_for(L, rules)
        ord_items.append({"id": f"dev_tm{k}", "law_alps": law_alps_syntax(L),
                          "cert_text": saturation_cert(R, "p8.kb9 completion of a dev law"), "ordering": "kbo"})
        e_items.append({"id": f"dev_tm{k}", "E": construct_E(R)})
    judged = judge_jobs([{x: v for x, v in it.items() if x in ("id", "law_alps", "body")} for it in tm_items],
                        timeout=400, oracle="both", tag="devtm") if tm_items else []
    for it, r in zip(tm_items, judged):
        rows.append({"kind": "tm", "id": it["id"], "law": it["law"], "src": it["src"], "extra": it["extra"],
                     "side": it["side"], "rules": it["rules"], "own_lean_ok": own[it["k"]]["ok"],
                     "own_secs": own[it["k"]]["secs"], **{x: r.get(x) for x in ("alps_accepted", "guard_static",
                     "guard_dynamic", "accepted", "oracle", "oracle_compile", "lean_secs", "alps_reasons",
                     "body_sha256", "submission", "submission_sha256", "judged_text_sha256", "axiom_lines")}})
    if a.parts == "123":
        orows = run_ordered(ord_items, tag="devord")
        erows = run_parse_E(e_items, tag="deve")
        _w("dev.json", {"time": now(), "secs": round(time.time() - t0, 1), "partial": "after part 1 (term models)",
                        "alps_sha256": alps_versions(), "rows": rows, "ordered_model": orows, "parse_E": erows})
    # (2) clause programs
    rc = json.loads((LAB / "runs8" / "clause" / "rows_clause.json").read_text(encoding="utf-8"))
    from protected.phase6.clausedsl6 import parse_program, nvars
    from p8.austin_lean_c import program_class, prem_shape
    picked = {}
    for r in rc:
        L = parse_law(r["law"])
        if K.key(L) in fw:
            continue
        cl = parse_program(r["target"], nvars(L))
        c = program_class(cl)
        s = prem_shape(cl[0]) if c == "prem1" else c
        if s in ("free1", "p1", "p1-out-in-premise", "p2") and len(picked.get(s, [])) < a.nc:
            picked.setdefault(s, []).append(r)
    cl_items, cl_meta = [], []
    for s, rs in picked.items():
        for j, r in enumerate(rs):
            L = parse_law(r["law"])
            for side, target, ori in (("same", L, "law"), ("dual", dual(L), "dual")):
                cb = clause_body(r["law"], r["target"], target, ori, WORK / "clause_dev", timeout=60)
                meta = {"kind": "clause", "id": f"dev_cl_{s}_{j}_{side}", "law": r["law"], "program": r["target"],
                        "shape": s, "side": side, "own_lean_ok": bool(cb.get("ok")), "route": cb.get("route"),
                        "why": cb.get("why")}
                cl_meta.append(meta)
                if cb.get("ok"):
                    cl_items.append({"id": meta["id"], "law_alps": law_alps_syntax(target), "body": cb["body"]})
    cj = {r["id"]: r for r in judge_jobs(cl_items, timeout=120, oracle="both", tag="devcl")} if cl_items else {}
    for m in cl_meta:
        r = cj.get(m["id"], {})
        rows.append({**m, **{x: r.get(x) for x in ("alps_accepted", "guard_static", "guard_dynamic", "accepted",
                                                   "oracle", "oracle_compile", "lean_secs", "alps_reasons",
                                                   "body_sha256", "submission_sha256")}})
    _w("dev.json", {"time": now(), "secs": round(time.time() - t0, 1), "partial": "after part 2 (clause programs)",
                    "alps_sha256": alps_versions(), "rows": rows, "ordered_model": orows, "parse_E": erows})
    # (3) retarget: a certificate made for L (the 'same' side above), re-aimed at dual(L) by retarget_body
    rt = []
    for r in [x for x in cl_meta if x["side"] == "same" and x["own_lean_ok"]][:2]:
        L = parse_law(r["law"])
        cb = clause_body(r["law"], r["program"], L, "law", WORK / "clause_dev", timeout=60)
        if not cb.get("body"):
            rows.append({"kind": "retarget", "id": "dev_retarget_" + r["id"], "why": "no body: " + str(cb.get("why"))[:200]})
            continue
        body = retarget_body(cb["body"], L, dual(L))
        rt.append({"id": "dev_retarget_" + r["id"], "law_alps": law_alps_syntax(dual(L)), "body": body})
    rtj = judge_jobs(rt, timeout=120, oracle="reuse", tag="devrt") if rt else []
    for r in rtj:
        rows.append({"kind": "retarget", "id": r["id"], **{x: r.get(x) for x in ("alps_accepted", "guard_static",
                     "guard_dynamic", "accepted", "oracle", "alps_reasons")}})
    out = {"time": now(), "secs": round(time.time() - t0, 1), "alps_sha256": alps_versions(), "rows": rows,
           "ordered_model": orows, "parse_E": erows}
    _w("dev.json", out)
    cmd_table(a, only="dev")


# ---------------------------------------------------------------------- targets (fixed settings, resumable, capped)
SETTINGS = {"tm": {"judge_timeout_s": 600, "oracle": "reuse", "one_certificate_per_entry": "smallest recorded secs"},
            "clause": {"certify_any_timeout_s": 30, "b_depths": [1, 2], "oracle": "reuse",
                       "shapes_tried": ["free1", "p1", "p1-out-in-premise", "p2", "p2-out-in-premise", "p3",
                                        "p3-out-in-premise"],
                       "sweep_quota": {"p1": 12, "p1-out-in-premise": 4, "p2": 6, "p2-out-in-premise": 2},
                       "nested": "not tried: route B compiled 0 of 12 nested non-target examples (austin-certificates)"}}
BUDGET = OUT / "target_budget.json"


def budget_left() -> float:
    b = json.loads(BUDGET.read_text(encoding="utf-8")) if BUDGET.exists() else {"spent_s": 0.0, "runs": []}
    return TARGET_CAP_S - b["spent_s"]


def budget_add(what: str, secs: float, n: int) -> None:
    b = json.loads(BUDGET.read_text(encoding="utf-8")) if BUDGET.exists() else {"spent_s": 0.0, "runs": []}
    b["spent_s"] = round(b["spent_s"] + secs, 1)
    b["runs"].append({"time": now(), "what": what, "secs": round(secs, 1), "items": n})
    b["cap_s"] = TARGET_CAP_S
    BUDGET.write_text(json.dumps(b, indent=1), encoding="utf-8")


def _norm_id(i: str) -> str:
    return i.split(":")[-1]


_ENTRY = None


def entry_law(eid: str) -> str:
    """the frozen open list's law for H/E ids, ALPS's text (runs8/sets/open_all.json) for O ids"""
    global _ENTRY
    if _ENTRY is None:
        from p8 import common as K
        _ENTRY = {e["id"]: e["law"] for e in K.open_list()["entries"]}
        _ENTRY.update(json.loads((LAB / "runs8" / "sets" / "open_all.json").read_text(encoding="utf-8"))["laws"])
    return _ENTRY[eid]


def target_tm_items() -> list:
    """one kernel certificate per entry from runs8/repair/open_lean.json and open_lean_l3.json (ok records only; the
    smallest recorded compile time), with the file's sha256 checked against the record"""
    recs = []
    for name, kind in (("open_lean.json", "repair"), ("open_lean_l3.json", "level3")):
        for v in json.loads((LAB / "runs8" / "repair" / name).read_text(encoding="utf-8")).values():
            if v.get("ok"):
                recs.append(dict(v, kind=kind, source=f"runs8/repair/{name}"))
    best = {}
    for r in recs:
        e = _norm_id(r["id"])
        if e not in best or (r.get("secs") or 1e9) < (best[e].get("secs") or 1e9):
            best[e] = r
    out = []
    for e in sorted(best):
        r = best[e]
        f = LAB / "proofs" / "phase8" / "auto" / r["file"]
        out.append({"id": e, "set": r["id"].split(":")[0], "kind": r["kind"], "source": r["source"], "file": str(f),
                    "file_ok": f.exists() and sha_file(f) == r["sha256"], "record_sha256": r["sha256"],
                    "record_secs": r.get("secs"), "g": r.get("g"), "system": r.get("system"), "side": r.get("side"),
                    "by": r.get("by") or r.get("cls"), "law_record": r.get("law")})
    return out


def target_clause_items() -> list:
    """every checker-accepted clause program on record (the four candidate files), deduplicated by (entry, program)"""
    def jl(p):
        return [json.loads(x) for x in (LAB / p).read_text(encoding="utf-8").splitlines() if x.strip()]
    out, seen = [], set()
    srcs = [("runs8/clause/r10_s0_vet.jsonl", None), ("runs8/clause/open_probe.jsonl", None),
            ("runs8/sweep/budget_probe.jsonl", "symbolic"), ("runs8/sweep/clause.jsonl", "symbolic")]
    for p, by in srcs:
        for r in jl(p):
            if p.endswith("vet.jsonl"):
                ok = bool(r.get("check_law", [False])[0])
            else:
                ok = bool(r.get("accepted"))
            if not ok or not r.get("program"):
                continue
            e = _norm_id(r["id"])
            key = (e, r["program"])
            if key in seen:
                continue
            seen.add(key)
            out.append({"id": e, "law": r["law"], "program": r["program"], "source": p,
                        "orientation": r.get("orientation", "law"),
                        "by": r.get("by") or (f"{by}:{r.get('kind')}" if by else None)})
    return out


def _shape(law_text: str, program: str) -> str:
    from protected.phase5.terms5 import parse_law
    from protected.phase6.clausedsl6 import parse_program, nvars
    from p8.austin_lean_c import program_class, prem_shape
    cl = parse_program(program, nvars(parse_law(law_text)))
    c = program_class(cl)
    return prem_shape(cl[0]) if c == "prem1" else c


def clause_plan(items: list) -> list:
    """the pre-registered selection (SETTINGS['clause']): every non-nested program from the three newest files, then
    the first programs by entry id of the sweep per shape quota"""
    quota = dict(SETTINGS["clause"]["sweep_quota"])
    plan = []
    for it in items:
        it["shape"] = _shape(it["law"], it["program"])
    for it in items:
        if not it["source"].endswith("sweep/clause.jsonl"):
            it["try"] = it["shape"] in SETTINGS["clause"]["shapes_tried"]
            plan.append(it)
    for it in sorted([x for x in items if x["source"].endswith("sweep/clause.jsonl")], key=lambda x: x["id"]):
        if quota.get(it["shape"], 0) > 0:
            quota[it["shape"]] -= 1
            it["try"] = True
            plan.append(it)
    return plan


def cmd_targets(a):
    """finished machinery on the candidates, settings fixed in SETTINGS (resumable; capped by target_budget.json)"""
    from protected.phase5.terms5 import parse_law, dual
    from p8 import common as K
    if not K.on_ac():
        print("on battery: not starting")
        return 2
    path = OUT / f"targets_{a.what}.jsonl"
    done = {r["key"] for r in _jl(path)}
    t_all = time.time()
    if a.what == "tm":
        for it in target_tm_items():
            key = it["id"] + "|" + it["record_sha256"]
            if key in done:
                continue
            if budget_left() <= 0:
                print("target budget exhausted; run again in a later session to continue")
                break
            t0 = time.time()
            rec = {"key": key, **{x: it[x] for x in ("id", "set", "kind", "source", "record_sha256", "record_secs",
                                                     "by", "g", "system", "side", "file_ok")},
                   "file": str(Path(it["file"]).relative_to(LAB)).replace("\\", "/"), "settings": SETTINGS["tm"]}
            info = alps_text_for(entry_law(it["id"]))
            rec.update(alps_text=info["text"], alps_status=info["status"], alps_relation=info["relation"])
            try:
                if not it["file_ok"]:
                    raise GuardError("file missing or sha256 differs from the record")
                text = Path(it["file"]).read_text(encoding="utf-8")
                ns, G = tm_law(text)
                target = parse_law(info["text"])
                rec["cert_law_vs_target"] = "same" if G == target else ("dual" if G == dual(target) else "neither")
                body = tm_body(text, target)
                rec["n_rule_defs"] = len(re.findall(r"^def c\d+ \(a b : Tr\)", text, re.M))
            except Exception as e:                                       # noqa: BLE001 -- recorded
                rec.update(error=f"{type(e).__name__}: {e}", accepted=False)
                _append(path, rec)
                continue
            j = judge_jobs([{"id": it["id"], "law_alps": info["text"], "body": body}], timeout=SETTINGS["tm"]["judge_timeout_s"],
                           oracle=SETTINGS["tm"]["oracle"], tag="ttm")[0]
            rec.update({x: j.get(x) for x in ("alps_accepted", "alps_reasons", "guard_static", "guard_dynamic", "guard_ok",
                                              "accepted", "oracle", "lean_secs", "lean_timeout", "body_sha256",
                                              "submission", "submission_sha256", "judged_text_sha256", "axiom_lines",
                                              "nonce", "alps_stderr")})
            rec["secs"] = round(time.time() - t0, 1)
            rec["time"] = now()
            budget_add(f"targets tm {it['id']}", time.time() - t0, 1)
            _append(path, rec)
            print(f"  {it['id']:7s} {it['kind']:8s} cert {rec['cert_law_vs_target']:5s} ALPS {j['alps_accepted']!s:5s} guard "
                  f"{j['guard_ok']!s:5s} oracle {(j.get('oracle') or {}).get('ok')!s:5s} lean {j.get('lean_secs')} s", flush=True)
    elif a.what == "clause":
        plan = clause_plan(target_clause_items())
        for it in plan:
            key = it["id"] + "|" + sha(it["program"])[:16]
            if key in done:
                continue
            rec = {"key": key, **{x: it.get(x) for x in ("id", "law", "program", "source", "by", "shape", "try")},
                   "settings": SETTINGS["clause"]}
            info = alps_text_for(entry_law(it["id"]) if it["id"][0] in "HEO" else it["law"])
            rec.update(alps_text=info["text"], alps_status=info["status"], alps_relation=info["relation"])
            if not it["try"]:
                rec.update(accepted=False, why="not tried: " + SETTINGS["clause"]["nested"])
                _append(path, rec)
                continue
            if budget_left() <= 0:
                print("target budget exhausted; run again in a later session to continue")
                break
            t0 = time.time()
            try:
                L = parse_law(it["law"])
                target = parse_law(info["text"])
                ori = "law" if L == target else ("dual" if L == dual(target) else None)
                if ori is None:
                    raise GuardError("the program's law is neither the ALPS text nor its dual")
                cb = clause_body(it["law"], it["program"], target, ori, WORK / "clause_targets",
                                 timeout=SETTINGS["clause"]["certify_any_timeout_s"],
                                 b_depths=tuple(SETTINGS["clause"]["b_depths"]))
                rec["lean_cert"] = {x: cb.get(x) for x in ("ok", "route", "file", "sha256", "axioms", "why", "tries")}
                if cb.get("ok"):
                    j = judge_jobs([{"id": it["id"], "law_alps": info["text"], "body": cb["body"]}], timeout=300,
                                   oracle=SETTINGS["clause"]["oracle"], tag="tcl")[0]
                    rec.update({x: j.get(x) for x in ("alps_accepted", "alps_reasons", "guard_static", "guard_dynamic",
                                                      "guard_ok", "accepted", "oracle", "lean_secs", "body_sha256",
                                                      "submission", "submission_sha256", "judged_text_sha256",
                                                      "axiom_lines", "nonce")})
                else:
                    rec.update(accepted=False, why="no Lean certificate from the lab's generators: " + str(cb.get("why"))[:300])
            except Exception as e:                                       # noqa: BLE001 -- recorded
                rec.update(error=f"{type(e).__name__}: {e}", accepted=False)
            rec["secs"] = round(time.time() - t0, 1)
            rec["time"] = now()
            budget_add(f"targets clause {it['id']}", time.time() - t0, 1)
            _append(path, rec)
            print(f"  {it['id']:7s} {it['shape']:22s} lean {str((rec.get('lean_cert') or {}).get('ok')):5s} ALPS "
                  f"{rec.get('alps_accepted')!s:5s} ours {rec.get('accepted')!s:5s} {rec['secs']} s", flush=True)
    print(f"targets {a.what}: {round(time.time() - t_all, 1)} s this run; budget left {round(budget_left(), 1)} s")


def cmd_confluence(a):
    """ALPS's confluence_cert (Vampire-free) on every candidate entry's ALPS text: the bare law as the only rule
    (control: ALPS's own construction from the law alone)"""
    from p8 import common as K
    if not K.on_ac():
        print("on battery: not starting")
        return 2
    if a.scope == "all":
        ids = sorted({it["id"] for it in target_clause_items()} | {it["id"] for it in target_tm_items()})
    else:                                   # the entries this role judges: term-model entries and the clause plan
        ids = sorted({it["id"] for it in clause_plan(target_clause_items())} | {it["id"] for it in target_tm_items()})
    items = []
    for e in ids:
        info = alps_text_for(entry_law(e))
        if info["text"]:
            items.append({"id": e, "law_alps": info["text"], "status": info["status"]})
    t0 = time.time()
    res = run_confluence(items, tag="conf", timeout=1200)
    budget_add("confluence (bare laws)", time.time() - t0, len(items))
    st = {it["id"]: it["status"] for it in items}
    for r in res:
        r["alps_status"] = st[r["id"]]
    out = {"time": now(), "n": len(res), "nontrivial": sum(r["nontrivial"] for r in res),
           "crashed": sum(1 for r in res if r["exit"] not in (0,)), "secs": round(time.time() - t0, 1), "rows": res}
    _w("confluence.json", out)
    print(f"confluence_cert on {out['n']} candidate laws: proved nontrivial {out['nontrivial']}; not-zero exits "
          f"{out['crashed']}; {out['secs']} s")


def tm_equational(it: dict, target) -> dict:
    """the term model of a target entry in the equational formats: rules oriented for the ALPS text (same | mirror)"""
    from protected.phase5.terms5 import parse_law, show_law
    if it["kind"] == "repair":
        rules = system_rules(it["law_record"], (it["g"],))
        inputs = [show_law(parse_law(it["law_record"])), it["g"]]
    else:
        rules = system_rules(show_law(target), tuple(it["system"]), theorem_only=True)
        inputs = list(it["system"])
    if not rules:
        return {"ok": False, "why": "the completion did not end again (time limit under load?)"}
    R, how = rules_for(target, rules)
    if R is None:
        return {"ok": False, "why": how}
    ins = [parse_law(e) for e in inputs]
    if how == "mirror":
        ins = mirror_rules(ins)
    return {"ok": True, "how": how, "rules": R, "n_rules": len(R), "E_complete": construct_E(R),
            "E_input": [eq_alps(l, r) for l, r in ins]}


def cmd_equational(a):
    """term-model targets in ALPS's equational formats, locally: ordered_model (bounded, pure Python) and
    llm_construct.parse_E (input validation); the Vampire part is packed by vampack"""
    from protected.phase5.terms5 import parse_law
    from p8 import common as K
    if not K.on_ac():
        print("on battery: not starting")
        return 2
    t0 = time.time()
    rows, ords, es = [], [], []
    for it in target_tm_items():
        info = alps_text_for(entry_law(it["id"]))
        target = parse_law(info["text"])
        q = tm_equational(it, target)
        row = {"id": it["id"], "kind": it["kind"], "alps_text": info["text"], "alps_status": info["status"],
               **{k: v for k, v in q.items() if k != "rules"}}
        if q["ok"]:
            row["rules_tptp"] = [f"{_tptp(l)} = {_tptp(r)}" for l, r in q["rules"]]
            ords.append({"id": it["id"], "law_alps": info["text"], "ordering": "kbo",
                         "cert_text": saturation_cert(q["rules"], "p8.kb9 completion; not a prover run")})
            es.append({"id": it["id"] + "|complete", "E": q["E_complete"]})
            es.append({"id": it["id"] + "|input", "E": q["E_input"]})
        rows.append(row)
    om = {r["id"]: r for r in run_ordered(ords, tag="tord", timeout=1800)}
    pe = {r["id"]: r for r in run_parse_E(es, tag="tpe")}
    for row in rows:
        row["ordered_model"] = om.get(row["id"])
        row["parse_E"] = {k: pe.get(row["id"] + "|" + k) for k in ("complete", "input")}
    budget_add("equational formats (ordered_model, parse_E)", time.time() - t0, len(rows))
    out = {"time": now(), "secs": round(time.time() - t0, 1), "rows": rows}
    _w("targets_equational.json", out)
    for r in rows:
        o = r.get("ordered_model") or {}
        print(f"  {r['id']:7s} {r['kind']:8s} {r.get('how', '-'):6s} rules {r.get('n_rules')}  ordered_model "
              f"{o.get('holds')}/{o.get('instances')} fired {o.get('fired')} nontrivial {o.get('nontrivial')}  parse_E "
              f"{[(k, (v or {}).get('parsed')) for k, v in r['parse_E'].items()]}  {r.get('why', '')}")


PACK_DIR = OUT / "vampire_pack"


def cmd_vampack(a):
    """Vampire jobs for ALPS's llm_construct.certify (tools/alps_judge.py, run by the USER under Linux) + controls"""
    from protected.phase5.terms5 import parse_law
    d = json.loads((OUT / "targets_equational.json").read_text(encoding="utf-8"))
    PACK_DIR.mkdir(parents=True, exist_ok=True)
    jobs = [{"id": r["id"], "law": r["alps_text"], "candidates": [["complete", r["E_complete"]], ["input", r["E_input"]]]}
            for r in d["rows"] if r.get("ok")]
    # non-target controls: dev term models (positive), the collapse x = y (negative: B fails), left projection
    # for a law it does not satisfy (negative: A fails)
    ctrl = []
    for k, it in enumerate(dev_tm_items(2)):
        L = parse_law(it["law"])
        R, how = rules_for(L, it["rules"])
        ctrl.append({"id": f"ctrl_pos_{k}", "law": law_alps_syntax(L), "candidates": [["complete", construct_E(R)]]})
    L0 = parse_law(KB9_SELFTEST_LAWS[1])
    ctrl.append({"id": "ctrl_neg_collapse", "law": law_alps_syntax(L0), "candidates": [["collapse", ["x = y \u25c7 z"]]]})
    ctrl.append({"id": "ctrl_neg_leftproj", "law": law_alps_syntax(L0), "candidates": [["leftproj", ["x \u25c7 y = x"]]]})
    (PACK_DIR / "jobs_tm.json").write_text(json.dumps(jobs, ensure_ascii=False, indent=1), encoding="utf-8")
    (PACK_DIR / "jobs_controls.json").write_text(json.dumps(ctrl, ensure_ascii=False, indent=1), encoding="utf-8")
    sh = """#!/bin/bash
# Swarm role C4 (2026-11-20): ALPS's construction judge (external/ALPS/judge/llm_construct.py, unchanged, through
# tools/alps_judge.py) with the Linux build of Vampire 5.1.0.  Run by the USER under WSL; nothing is installed.
#   (A) Vampire --mode casc proves the law from E;  (B) Vampire -sa otter saturates E + (exists U != V).
# Inputs: jobs_controls.json (non-target controls), jobs_tm.json (term-model E-sets of target entries).
# Outputs: out_controls.json, out_tm.json and alps_certs/ next to this script.  About 2 x 30 s per E-set at most.
set -u
LAB=/mnt/d/Claude/Project_LoRA/lab
V=$LAB/external/vampire_linux/vampire
if [ -x "$HOME/p8bin/vampire" ]; then V="$HOME/p8bin/vampire"; fi
cd "$LAB"
date -u +"start %Y-%m-%dT%H:%M:%SZ"
python3 -I tools/alps_judge.py "$LAB/external/ALPS" "$V" runs8/swarm/C4/vampire_pack/jobs_controls.json runs8/swarm/C4/vampire_pack/out_controls.json 30 2
python3 -I tools/alps_judge.py "$LAB/external/ALPS" "$V" runs8/swarm/C4/vampire_pack/jobs_tm.json runs8/swarm/C4/vampire_pack/out_tm.json 30 2
date -u +"end %Y-%m-%dT%H:%M:%SZ"
"""
    with open(PACK_DIR / "run_c4_vampire.sh", "w", encoding="utf-8", newline="\n") as fh:
        fh.write(sh)
    readme = ("Run in PowerShell (one line; Linux side, by the user), then fold the results in:\n"
              "  wsl bash /mnt/d/Claude/Project_LoRA/lab/runs8/swarm/C4/vampire_pack/run_c4_vampire.sh\n"
              "  cd D:\\Claude\\Project_LoRA\\lab; $env:PYTHONPATH='D:\\Claude\\Project_LoRA\\lab\\compat;D:\\Claude\\Project_LoRA\\lab';"
              " C:\\Users\\dimen\\mdtools\\venv-lab\\Scripts\\python.exe -m p8.alpsjudge10 collect\n"
              f"jobs_tm.json: {len(jobs)} target entries (2 candidate E-sets each: the complete rules, then the input system);"
              f" jobs_controls.json: {len(ctrl)} non-target controls (expected: positives certified, both negatives not).\n"
              "Time: at most 2 Vampire queries x 30 s per E-set, 2 processes in parallel: under 30 minutes in the worst case.\n")
    (PACK_DIR / "README.txt").write_text(readme, encoding="utf-8")
    _w("vampack.json", {"time": now(), "n_jobs": len(jobs), "n_controls": len(ctrl),
                        "sha256": {p.name: sha_file(p) for p in PACK_DIR.iterdir() if p.is_file()}})
    print(readme)


def cmd_collect(a):
    """fold the user's Vampire results (out_tm.json, out_controls.json) into vampire.json"""
    res = {}
    for name in ("out_controls.json", "out_tm.json"):
        p = PACK_DIR / name
        if p.exists():
            d = json.loads(p.read_text(encoding="utf-8"))
            res[name] = [{"id": r["id"], "accepted": r["accepted"], "tries": r["tries"]} for r in d["results"]]
    if not res:
        print("no Vampire results yet: run the one-line command in runs8/swarm/C4/vampire_pack/README.txt first")
        return 1
    _w("vampire.json", {"time": now(), "results": res})
    for k, v in res.items():
        print(f"{k}: {sum(r['accepted'] for r in v)}/{len(v)} certified by ALPS's llm_construct")
    return 0


def _stored_body(rec: dict):
    """the judged body of a record: its submission file without the sentinel (None if unavailable)"""
    if not rec.get("submission"):
        return None
    p = LAB / rec["submission"]
    if not p.exists():
        return None
    s = p.read_text(encoding="utf-8")
    nonce = rec.get("nonce")
    if not nonce:
        m = re.search(r"\ntheorem c4_sentinel_([0-9a-f]+) :", s)
        nonce = m.group(1) if m else None
    tail = sentinel(nonce) if nonce else ""
    if tail and not s.endswith(tail):
        return None
    return s[:len(s) - len(tail)] if tail else s


def cmd_restatic(a):
    """re-evaluate OUR static guard (a pure function of the body) on every stored submission with the current guard
    version; ALPS's verdict and the dynamic guard are kept as recorded (no Lean is run).  The previous static verdict
    is kept under guard_static_prev."""
    n_changed = 0
    for name in ("targets_clause.jsonl", "targets_tm.jsonl"):
        p = OUT / name
        rows = _jl(p)
        for r in rows:
            body = _stored_body(r)
            if body is None or "alps_accepted" not in r:
                continue
            new = guard_static(body)
            if new != r.get("guard_static") or r.get("guard_version") != GUARD_VERSION:
                r["guard_static_prev"] = {"version": r.get("guard_version"), "verdict": r.get("guard_static")}
                n_changed += new != r.get("guard_static")
                r["guard_static"], r["guard_version"] = new, GUARD_VERSION
                r["guard_ok"] = not new and not r.get("guard_dynamic")
                r["accepted"] = bool(r.get("alps_accepted") and r["guard_ok"])
        if rows:
            p.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows), encoding="utf-8")
    p = OUT / "dev.json"
    if p.exists():
        d = json.loads(p.read_text(encoding="utf-8"))
        for r in d["rows"]:
            body = _stored_body(r) if r.get("submission") else None
            if body is None and r.get("kind") == "clause" and r.get("submission_sha256"):
                hits = list((OUT / "submissions").glob(f"{r['id']}_*.lean"))
                cand = [h for h in hits if sha_file(h) == r["submission_sha256"]]
                if cand:
                    s = cand[0].read_text(encoding="utf-8")
                    m = re.search(r"\ntheorem c4_sentinel_([0-9a-f]+) :", s)
                    if m and s.endswith(sentinel(m.group(1))):
                        body = s[:len(s) - len(sentinel(m.group(1)))]
            if body is None or r.get("alps_accepted") is None:
                continue
            new = guard_static(body)
            if new != r.get("guard_static"):
                r["guard_static_prev"] = r.get("guard_static")
                n_changed += 1
                r["guard_static"] = new
                r["accepted"] = bool(r.get("alps_accepted") and not new and not r.get("guard_dynamic"))
            r["guard_version"] = GUARD_VERSION
        d["restatic"] = {"time": now(), "guard_version": GUARD_VERSION}
        p.write_text(json.dumps(d, indent=1, ensure_ascii=False), encoding="utf-8")
    print(f"static guard {GUARD_VERSION} re-applied; verdicts changed: {n_changed}")


def cmd_judgefile(a):
    """ALPS's judge (+ our guard) on a Lean certificate written by ANY generator (for example another role's): a full
    file [header] ++ [body] ++ [footer] whose header names the law (`law:  ...`), or a body with --cert-law.  The
    statement judged is ALPS's text of the entry (--id) or --law; a certificate of the dual law is re-aimed by
    retarget_body.  Appends to runs8/swarm/C4/judged_files.jsonl."""
    from protected.phase5.terms5 import parse_law
    text = Path(a.file).read_text(encoding="utf-8")
    rec = {"time": now(), "file": a.file, "file_sha256": sha_file(a.file), "id": a.id}
    law_text = a.law or (alps_text_for(entry_law(a.id))["text"] if a.id else None)
    if not law_text:
        print("give --id or --law")
        return 2
    target = parse_law(law_text)
    if "namespace Problem" in text:
        m = re.search(r"^\s*law:\s+(.+)$", text, re.M)
        cert_law = parse_law(a.cert_law or m.group(1)) if (a.cert_law or m) else target
        body = body_from_full(text)
    else:
        cert_law = parse_law(a.cert_law) if a.cert_law else target
        body = strip_comments(text)
    body = retarget_body(body, cert_law, target)
    j = judge_jobs([{"id": a.id or "file", "law_alps": law_text, "body": body}], timeout=a.timeout, oracle="reuse",
                   tag="jf")[0]
    rec.update(law_alps=law_text, retargeted=cert_law != target, **{x: j.get(x) for x in (
        "alps_accepted", "alps_reasons", "guard_static", "guard_dynamic", "accepted", "oracle", "lean_secs",
        "submission", "submission_sha256", "judged_text_sha256", "axiom_lines")})
    _append(OUT / "judged_files.jsonl", rec)
    print(("ACCEPTED" if j["accepted"] else "NOT ACCEPTED"), f"ALPS {j['alps_accepted']}, guard static {j['guard_static'][:2]},"
          f" dynamic {j.get('guard_dynamic')}, {j.get('lean_secs')} s")
    return 0 if j["accepted"] else 1


def cmd_ledger(a):
    """one row per candidate entry with the A7 label (from the stored result files only)"""
    rows = {}
    for r in _jl(OUT / "targets_tm.jsonl"):
        rows.setdefault(r["id"], {"id": r["id"]})["tm"] = r
    for r in _jl(OUT / "targets_clause.jsonl"):
        rows.setdefault(r["id"], {"id": r["id"]}).setdefault("clause", []).append(r)
    eq = {r["id"]: r for r in json.loads((OUT / "targets_equational.json").read_text(encoding="utf-8"))["rows"]} \
        if (OUT / "targets_equational.json").exists() else {}
    conf = {r["id"]: r for r in json.loads((OUT / "confluence.json").read_text(encoding="utf-8"))["rows"]} \
        if (OUT / "confluence.json").exists() else {}
    tt = {}
    if (OUT / "tt_check.txt").exists():
        for ln in (OUT / "tt_check.txt").read_text(encoding="utf-8-sig").splitlines():
            if ln.startswith("{"):
                d = json.loads(ln)
                tt[d["id"]] = d["trace_tree"]
    vamp = {}
    if (OUT / "vampire.json").exists():
        for r in json.loads((OUT / "vampire.json").read_text(encoding="utf-8"))["results"].get("out_tm.json", []):
            vamp[r["id"]] = r["accepted"]
    out = []
    for e in sorted(rows):
        x = rows[e]
        recs = ([x["tm"]] if "tm" in x else []) + x.get("clause", [])
        acc = [r for r in recs if r.get("accepted")]
        best = acc[0] if acc else (recs[0] if recs else {})
        status = best.get("alps_status")
        row = {"id": e, "alps_text": best.get("alps_text"), "alps_status": status,
               "routes": [("term model" if r is x.get("tm") else f"clause {r.get('shape')}") for r in recs],
               "by": [r.get("by") for r in recs], "alps_judge_accepted": bool(acc),
               "lean_sha256": [r.get("submission_sha256") for r in acc], "axioms": [r.get("axiom_lines", {}).get("solution") for r in acc],
               "ordered_model_bounded": (eq.get(e, {}).get("ordered_model") or {}).get("bounded_ok"),
               "vampire_llm_construct": vamp.get(e, "pending (user, Linux side)") if "tm" in x else "not applicable (clause program)",
               "confluence_bare_law": (conf.get(e) or {}).get("nontrivial"),
               "trace_tree": tt.get(e, "not run" if e[0] in "HE" else "not checkable (tools.tt_check takes frozen-list ids)")}
        row["label_A7"] = ("lab checker + ALPS judge accepted" if acc else "lab checker accepted; ALPS judge did not certify")
        if acc:
            row["classification"] = ("Austin: ALPS's own finite-side certificate (NO_FINITE_MODEL) + an ALPS-judge-accepted"
                                     " nontrivial model" if status == "NO_FINITE_MODEL" else
                                     "nontrivial model only (AustinGoal); the finite side is not certified")
        else:
            row["why_not"] = [r.get("why") or r.get("error") or (r.get("alps_reasons") or [""])[:1] for r in recs][:3]
        out.append(row)
    _w("ledger.json", {"time": now(), "n": len(out), "accepted": sum(r["alps_judge_accepted"] for r in out), "rows": out})
    print(f"ledger: {len(out)} entries; ALPS judge accepted {sum(r['alps_judge_accepted'] for r in out)}")


def cmd_table(a, only=None):
    """tables from the stored files (every number of the report is one of these)"""
    p = OUT / "dev.json"
    if p.exists() and only in (None, "dev"):
        d = json.loads(p.read_text(encoding="utf-8"))
        print(f"[dev.json] {d['time']}, {d['secs']} s")
        for kind in ("tm", "clause", "retarget"):
            rs = [r for r in d["rows"] if r.get("kind") == kind and "alps_accepted" in r]
            if not rs:
                continue
            agree = sum(1 for r in rs if r.get("own_lean_ok") is None or bool(r["alps_accepted"]) == bool(r["own_lean_ok"]))
            orc = sum(1 for r in rs if r.get("oracle") and r["oracle"]["ok"] == bool(r["alps_accepted"]))
            print(f"  {kind:8s} judged {len(rs)}: ALPS accepted {sum(bool(r['alps_accepted']) for r in rs)}, ours accepted"
                  f" {sum(bool(r['accepted']) for r in rs)}, agreement with the lab's own Lean verdict {agree}/{len(rs)},"
                  f" lean_oracle agrees with ALPS {orc}/{len(rs)}")
            for r in rs:
                print(f"     {r['id']:26s} own {r.get('own_lean_ok')!s:5s} ALPS {r['alps_accepted']!s:5s} ours {r['accepted']!s:5s}"
                      f" oracle {(r.get('oracle') or {}).get('ok')!s:5s} {r.get('lean_secs')!s:6s}s {str(r.get('alps_reasons') or '')[:80]}")
        miss = [r for r in d["rows"] if "alps_accepted" not in r]
        if miss:
            print(f"  not judged (no certificate): {len(miss)}")
            for r in miss:
                print(f"     {r.get('id', r.get('law'))}: {str(r.get('why') or r.get('emit'))[:110]}")
        om = d["ordered_model"]
        print(f"  ordered_model (bounded): {sum(r['bounded_ok'] for r in om)}/{len(om)} ok; instances "
              f"{[r['instances'] for r in om]}; fired {[r['fired'] for r in om]}")
        pe = d["parse_E"]
        print(f"  llm_construct.parse_E: {sum(r['parsed'] for r in pe)}/{len(pe)} E-sets accepted as input")
    for name in ("selftest.json", "guard_probes.json", "targets_tm.json", "targets_clause.json", "confluence.json",
                 "ledger.json"):
        if only is not None:
            break
        q = OUT / name
        if q.exists():
            print(f"[{name}] see the file; written {json.loads(q.read_text(encoding='utf-8')).get('time')}")


def main(argv=None):
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["formats", "selftest", "guardtest", "dev", "targets", "confluence", "equational",
                                    "vampack", "collect", "ledger", "table", "judgefile", "restatic"])
    ap.add_argument("--n", type=int, default=4)
    ap.add_argument("--nc", type=int, default=2)
    ap.add_argument("--what", default="tm", choices=["tm", "clause"])
    ap.add_argument("--file")
    ap.add_argument("--id")
    ap.add_argument("--law")
    ap.add_argument("--cert-law")
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--scope", default="planned", choices=["planned", "all"])
    ap.add_argument("--parts", default="123", choices=["123", "23"])
    a = ap.parse_args(argv)
    OUT.mkdir(parents=True, exist_ok=True)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--alps-worker":
        _worker(sys.argv[2], sys.argv[3])
    else:
        sys.exit(main() or 0)

"""Phase 8: ALPS's OWN judge as an acceptor for our Lean certificates of the collapse channel.

What is independent here.  The statement (namespace Problem: Law, AustinGoal, TrivialGoal), the footer that forces
`solution` to have that type, the textual scan and the axiom allow-list are ALPS's code, imported UNCHANGED from
external/ALPS/judge/answer_spec.py (problem_header / problem_footer / scan_submission / check_axioms / judge).  Nothing
of p8.lean_cert's statement generator is used: a certificate body is accepted only if it proves the statement that
ALPS generates from the law text.

    judge_trivial(law_text, certificate_body) -> (accepted, reasons)
    judge_many(items, ...)                    -> [record]            (one child interpreter for the whole batch)
    to_alps_law(law_text)                     -> 'x = y ◇ (x ◇ z)'   (ALPS's format: single letters, the diamond)
    compare_headers(law_text)                 -> p8.lean_cert.problem_header against ALPS's header

Runners (how Lean is called):
    "alps"   answer_spec.judge() itself: `lake env lean Answer.lean` with cwd = a Lake project.  Default project: a
             dependency-free core project (lakefile.toml + lean-toolchain v4.35.0, created by ensure_core_project).
             C:/Users/dimen/mdtools/lean/MDProofs also works as lean_dir (pass lean_dir=MDPROOFS); Lake loads the
             Mathlib workspace first, so every call is slower there (runs8/agents/alps-judge/timing.json).  This
             module never writes into MDProofs.
    "lean"   the same checks in the same order (scan, ALPS header + body + ALPS footer, exit code / 'error:',
             check_axioms), but Lean is called directly: lean.exe +leanprover/lean4:v4.35.0 Answer.lean.
             This is NOT answer_spec.judge(); it is a line-by-line copy of its logic for machines without Lake.
    "both"   accepted only if both accept.

Why a child interpreter.  answer_spec.py reads Lean's output and writes its self-test file with the platform's
default encoding.  On Windows that is cp1252: Lean's messages (for example the dagger of inaccessible names) make
subprocess' reader fail, and the self-test cannot even write its reference answer.  So ALPS's code runs unchanged in
a child started with `python -I -X utf8` (UTF-8 mode, isolated from PYTHONPATH and from the script directory).

Extra guard (ours, not an ALPS rule; strict=True by default).  ALPS's scan is a deny-list.  Two bodies that prove
nothing were found to pass ALPS's judge (measured, see runs8/agents/alps-judge/negative_alps.json; re-run by the
reviewer in review_check.json): one prints its own axiom line and stops the file with `#exit` before the footer; one
opens a namespace in which `Problem.TrivialGoal` resolves to something else.  Certificates written by
p8.lean_cert.certificate and p8.lean_cert2.certificate use a small vocabulary, so shape_guard is an allow-list of
tokens: one `theorem solution : Problem.TrivialGoal := by` and tactic text only.  With strict=True a body is accepted
iff ALPS's judge accepts it AND the guard passes; reasons say which layer refused.
    body_from_full_file(text)                -> the body of a p8.lean_cert / lean_cert2 / recert full file

CLI (from lab/, PYTHONPATH = compat;lab):
    python -m p8.alps_judge8 headers  --n 100
    python -m p8.alps_judge8 selftest [--lean-dir DIR]
    python -m p8.alps_judge8 accept   --n 20
    python -m p8.alps_judge8 negative
    python -m p8.alps_judge8 report
    python -m p8.alps_judge8 judge --law "x = ..." --body FILE [--side trivial] [--runner alps] [--no-strict]
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
ALPS_JUDGE = LAB / "external" / "ALPS" / "judge" / "answer_spec.py"
ALPS_TERMS = LAB / "external" / "ALPS" / "generator" / "etp_terms.py"      # answer_spec imports it as `etp_terms`
AGENT_DIR = LAB / "runs8" / "agents" / "alps-judge"
CORE_PROJECT = AGENT_DIR / "lakeproj"
MDPROOFS = Path("C:/Users/dimen/mdtools/lean/MDProofs")
TOOLCHAIN = "leanprover/lean4:v4.35.0"
LEAN_EXE = Path.home() / ".elan" / "bin" / "lean.exe"
OP = "\u25c7"                                                              # the diamond of ALPS / ETP law texts

_AS = None


def alps():
    """external/ALPS/judge/answer_spec.py as a module, file unchanged.  Its helper etp_terms.py lives in ALPS's
    generator/ directory, so it is loaded by path first; answer_spec's own sys.path edit is undone afterwards."""
    global _AS
    if _AS is not None:
        return _AS
    import importlib.util
    if "etp_terms" not in sys.modules:
        sp = importlib.util.spec_from_file_location("etp_terms", ALPS_TERMS)
        mod = importlib.util.module_from_spec(sp)
        sys.modules["etp_terms"] = mod
        sp.loader.exec_module(mod)
    before = list(sys.path)
    sp = importlib.util.spec_from_file_location("alps_answer_spec", ALPS_JUDGE)
    mod = importlib.util.module_from_spec(sp)
    sys.modules["alps_answer_spec"] = mod
    sp.loader.exec_module(mod)
    sys.path[:] = before
    _AS = mod
    return mod


def sha_text(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def alps_versions() -> dict:
    return {"answer_spec.py": hashlib.sha256(ALPS_JUDGE.read_bytes()).hexdigest(),
            "etp_terms.py": hashlib.sha256(ALPS_TERMS.read_bytes()).hexdigest()}


def now() -> str:
    return time.strftime("%Y-%m-%d %H:%M:%S")


# ------------------------------------------------------------------ law text: lab format <-> ALPS format
def _alps_to_lab(ast, env):
    if ast[0] == "var":
        return env.setdefault(ast[1], len(env))
    left = _alps_to_lab(ast[1], env)
    return (left, _alps_to_lab(ast[2], env))


def alps_law_as_lab(alps_text: str):
    """ALPS's own parse of a law text, as the lab's canonical law (variables numbered by first occurrence,
    left side first).  Raises ValueError if ALPS's parser refuses the text."""
    alps()
    et = sys.modules["etp_terms"]
    lhs, rhs = et.parse_equation(alps_text)
    env: dict = {}
    left = _alps_to_lab(lhs, env)
    return (left, _alps_to_lab(rhs, env))


def to_alps_law(law_text: str) -> str:
    """The law in the format ALPS's parser reads: single-letter variables and the diamond, e.g.
    'x = y*(x*z)' -> 'x = y ◇ (x ◇ z)'.  The caller's variable names are kept when ALPS can read them (so an ALPS
    corpus text passes through unchanged up to spacing); otherwise the lab's canonical text is used.  The result
    is checked: ALPS's parse of it must be the same law as the lab's parse of the input."""
    from protected.phase5.terms5 import parse_law, show_law
    law = parse_law(law_text)
    spaced = law_text
    for a, b in (("*", OP), ("\u22c4", OP), ("\u2243", "=")):
        spaced = spaced.replace(a, b)
    spaced = " ".join(spaced.replace(OP, f" {OP} ").replace("=", " = ").split())
    for cand in (spaced, show_law(law).replace("*", f" {OP} ")):
        try:
            if alps_law_as_lab(cand) == law:
                return cand
        except (ValueError, IndexError):
            continue
    raise ValueError(f"no ALPS-readable text for the law {law_text!r} (more than 26 variables?)")


# ------------------------------------------------------------------ statement comparison with p8.lean_cert
def norm_lean(text: str) -> str:
    """comments removed with ALPS's own strip_comments, whitespace collapsed"""
    return " ".join(alps().strip_comments(text).split())


_LAW_DEF = re.compile(r"def Law \{M : Type\} \(op : M → M → M\) : Prop := ∀ (.*?) : M, (.*?) def AustinGoal")


def compare_headers(law_text: str) -> dict:
    """p8.lean_cert.problem_header(law) against answer_spec.problem_header(ALPS text), comments aside."""
    from protected.phase5.terms5 import parse_law, variables
    from p8 import lean_cert as LC
    AS = alps()
    rec = {"law": law_text}
    try:
        law = parse_law(law_text)
        rec["nvars"] = len(variables(law[0]) | variables(law[1]))
        rec["law_alps"] = to_alps_law(law_text)
        theirs = norm_lean(AS.problem_header(rec["law_alps"]))
        m = _LAW_DEF.search(theirs)
        rec["binders_alps"], rec["body_alps"] = (m.group(1), m.group(2)) if m else (None, None)
    except Exception as e:                                          # noqa: BLE001
        rec.update(equal=False, error=f"ALPS side: {type(e).__name__}: {e}")
        return rec
    try:
        ours = norm_lean(LC.problem_header(law))
    except Exception as e:                                          # noqa: BLE001
        rec.update(equal=False, error=f"lean_cert.problem_header raised {type(e).__name__}: {e}")
        return rec
    m = _LAW_DEF.search(ours)
    rec["binders_ours"], rec["body_ours"] = (m.group(1), m.group(2)) if m else (None, None)
    rec["binders_equal"] = rec["binders_ours"] is not None and rec["binders_ours"] == rec["binders_alps"]
    rec["body_equal"] = rec["body_ours"] is not None and rec["body_ours"] == rec["body_alps"]
    rec["equal"] = ours == theirs
    return rec


# ------------------------------------------------------------------ extra guard (ours): allow-list of tokens
# Vocabulary of p8.lean_cert.certificate, plus (added 2026-11-16 by the reviewer) the extra tactic / term words of
# p8.lean_cert2 (definitions as `have \u27e8sF2, f8\u27e9 : \u2203 sF2 : M \u2192 M, ... := \u27e8fun X0 => ..., fun X0 => rfl\u27e9`, AVATAR
# clauses `\u00ac(D) \u2192 (D) \u2192 ...`, `first | exact .. | grind`, the case tree `refine (Classical.em D).elim ..` with `\u00b7`).
# None of the added tokens can open a second command, a namespace, a comment, notation or an axiom.
_TOKEN = re.compile(r"\s*(:=|=>|\?_|\.elim\b|[A-Za-z_][A-Za-z0-9_.]*|[():,;=|\u2260\u2200\u2203\u2192\u00ac\u27e8\u27e9\u00b7])")
_WORDS = {"theorem", "solution", "Problem.TrivialGoal", "by", "intro", "have", "fun", "refine", "exact", "grind",
          "Classical.byContradiction", "M", "op", "h", "nh", "heq", "ax0",
          "rfl", "first", "False", "Classical.em", ".elim"}
_NAME = re.compile(r"^(X\d+|sK\d+|sKfree\d+|f\d+|h\d+|lem\d+|sF\d+|hspl\d+_\d+[pn]|hcspl\d+_\d+)$")
_HEAD = ["theorem", "solution", ":", "Problem.TrivialGoal", ":=", "by"]


def shape_guard(body: str) -> list:
    """[] iff the body is exactly one `theorem solution : Problem.TrivialGoal := by ...` whose every token is in
    the vocabulary of p8.lean_cert.certificate or p8.lean_cert2.certificate (no comment, no second command, no '#',
    no namespace, no string).  An allow-list: anything it does not know is refused.  This is our rule, not ALPS's."""
    toks, pos, text = [], 0, body.rstrip()
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if not m:
            return [f"text outside the certificate vocabulary at offset {pos}: {text[pos:pos + 24]!r}"]
        toks.append(m.group(1))
        pos = m.end()
    bad = []
    if toks[:len(_HEAD)] != _HEAD:
        bad.append("does not start with `theorem solution : Problem.TrivialGoal := by`")
    for w in ("theorem", "Problem.TrivialGoal"):
        if toks.count(w) != 1:
            bad.append(f"{w!r} occurs {toks.count(w)} times (exactly once is allowed)")
    if "solution" in toks[2:]:
        bad.append("'solution' is used inside its own proof")
    unknown = sorted({t for t in toks if re.match(r"[A-Za-z_.]", t) and t not in _WORDS and not _NAME.match(t)})
    if unknown:
        bad.append("words outside the certificate vocabulary: " + ", ".join(unknown[:8]))
    return bad


def body_from_full_file(text: str) -> str:
    """the submission body of a file written by p8.lean_cert.full_file / p8.lean_cert2.full_file (or a recert .lean
    file): from `theorem solution` up to, not including, the footer line `example : Problem.TrivialGoal := solution`.
    The lab's header and footer are dropped, so ALPS's judge sees only what the generator proved."""
    k = text.find("theorem solution")
    e = text.find("\nexample : Problem.TrivialGoal := solution")
    if k < 0 or e < k:
        raise ValueError("not a lean_cert full file: `theorem solution` or the footer is missing")
    return text[k:e].rstrip("\n") + "\n"


# ------------------------------------------------------------------ running the judge
def ensure_core_project(path=None) -> Path:
    """a Lake project without dependencies (two small files), so that ALPS's `lake env lean` starts in under 1 s"""
    p = Path(path) if path else CORE_PROJECT
    p.mkdir(parents=True, exist_ok=True)
    if not (p / "lakefile.toml").exists():
        (p / "lakefile.toml").write_text('name = "alpsjudge"\nversion = "0.1.0"\n', encoding="utf-8")
    if not (p / "lean-toolchain").exists():
        (p / "lean-toolchain").write_text(TOOLCHAIN + "\n", encoding="utf-8")
    return p


def _judge_direct(AS, law, side, submission, timeout):
    """answer_spec.judge() line by line, except the Lean call: lean.exe +toolchain instead of `lake env lean`."""
    with open(submission, encoding="utf-8") as fh:
        src = fh.read()
    problems = AS.scan_submission(src)
    if problems:
        return False, problems, ""
    full = AS.problem_header(law) + "\n" + src + AS.problem_footer(side)
    with tempfile.TemporaryDirectory() as wd:
        p = os.path.join(wd, "Answer.lean")
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(full)
        try:
            r = subprocess.run([str(LEAN_EXE), "+" + TOOLCHAIN, p], capture_output=True, text=True,
                               encoding="utf-8", errors="replace", timeout=timeout)
        except FileNotFoundError:
            return False, ["lean.exe not found: cannot judge"], ""
        except subprocess.TimeoutExpired:
            return False, [f"timeout after {timeout}s"], ""
        out = r.stdout + r.stderr
        if r.returncode != 0 or "error:" in out:
            return False, ["lean rejected the proof"] + out.splitlines()[:12], out
        bad = AS.check_axioms(out)
        return (not bad), bad, out


def _judge_jobs(jobs, side, lean_dir, timeout, runner) -> list:
    """runs inside an interpreter in UTF-8 mode.  jobs: [{"id", "law" (ALPS format), "path" (body file)}]"""
    AS = alps()
    out = []
    for j in jobs:
        rec = {"id": j["id"]}
        if runner in ("alps", "both"):
            t0 = time.time()
            try:
                ok, why = AS.judge(j["law"], side, j["path"], lean_dir, timeout)
            except Exception as e:                                  # noqa: BLE001
                ok, why = False, [f"ALPS judge crashed: {type(e).__name__}: {e}"]
            rec["alps"] = {"ok": bool(ok), "why": list(why), "secs": round(time.time() - t0, 2)}
        if runner in ("lean", "both"):
            t0 = time.time()
            try:
                ok, why, text = _judge_direct(AS, j["law"], side, j["path"], timeout)
            except Exception as e:                                  # noqa: BLE001
                ok, why, text = False, [f"direct judge crashed: {type(e).__name__}: {e}"], ""
            ax = [ln for ln in text.splitlines() if "axioms" in ln]
            rec["lean"] = {"ok": bool(ok), "why": list(why), "secs": round(time.time() - t0, 2), "axiom_lines": ax}
        out.append(rec)
    return out


def _run_jobs(jobs, side, lean_dir, timeout, runner, wd: Path) -> list:
    if sys.flags.utf8_mode:
        return _judge_jobs(jobs, side, str(lean_dir), timeout, runner)
    jf = wd / f"jobs_{os.getpid()}_{time.time_ns()}.json"
    of = jf.with_suffix(".out.json")
    jf.write_text(json.dumps({"jobs": jobs, "side": side, "lean_dir": str(lean_dir), "timeout": timeout,
                              "runner": runner}), encoding="utf-8")
    r = subprocess.run([sys.executable, "-I", "-X", "utf8", str(Path(__file__).resolve()), "--worker", str(jf),
                        str(of)], capture_output=True, text=True, encoding="utf-8", errors="replace")
    if not of.exists():
        raise RuntimeError("judge worker failed: " + (r.stderr or r.stdout)[-800:])
    return json.loads(of.read_text(encoding="utf-8"))


def judge_many(items, side="trivial", lean_dir=None, timeout=120, runner="alps", strict=True, work_dir=None,
               convert=True) -> list:
    """items: [{"id", "law", "body"}].  Returns one record per item:
    {"id", "law", "law_alps", "accepted", "reasons", "alps_accepted", "guard", "runner", "lean_dir", "secs",
     "body_sha256", "judged_text_sha256", "detail"}.
    accepted = ALPS's judge accepts (runner "alps"; for "lean" the direct copy; for "both" both) and, if strict,
    shape_guard passes.  The law text is converted with to_alps_law unless convert=False."""
    assert runner in ("alps", "lean", "both") and side in ("trivial", "austin")
    AS = alps()
    lean_dir = Path(lean_dir) if lean_dir else ensure_core_project()
    wd = Path(work_dir) if work_dir else Path(tempfile.mkdtemp(prefix="alps_judge8_"))
    wd.mkdir(parents=True, exist_ok=True)
    recs, jobs = [], []
    for k, it in enumerate(items):
        rec = {"id": str(it.get("id", k)), "law": it["law"], "side": side, "runner": runner,
               "lean_dir": str(lean_dir), "strict": bool(strict)}
        recs.append(rec)
        try:
            rec["law_alps"] = to_alps_law(it["law"]) if convert else it["law"]
            head = AS.problem_header(rec["law_alps"])
        except Exception as e:                                      # noqa: BLE001
            rec.update(accepted=False, alps_accepted=False,
                       reasons=[f"law text not readable by ALPS: {type(e).__name__}: {e}"])
            continue
        body = it["body"]
        rec["body_sha256"] = sha_text(body)
        rec["judged_text_sha256"] = sha_text(head + "\n" + body + AS.problem_footer(side))
        rec["guard"] = shape_guard(body) if strict else None
        p = wd / f"body_{k:04d}_{rec['body_sha256'][:12]}.lean"
        with open(p, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(body)
        jobs.append({"id": rec["id"] + f"#{k}", "law": rec["law_alps"], "path": str(p), "k": k})
    res = {r["id"]: r for r in _run_jobs(jobs, side, lean_dir, timeout, runner, wd)} if jobs else {}
    for j in jobs:
        rec, r = recs[j["k"]], res.get(j["id"], {})
        parts = [r[x] for x in ("alps", "lean") if x in r]
        ok = bool(parts) and all(x["ok"] for x in parts)
        reasons = [w for x in parts for w in x["why"]]
        if not parts:
            reasons = ["no verdict returned by the judge worker"]
        rec["alps_accepted"] = ok
        rec["secs"] = round(sum(x["secs"] for x in parts), 2)
        rec["detail"] = r
        if strict and rec["guard"]:
            reasons = [f"p8 shape guard (not an ALPS rule): {g}" for g in rec["guard"]] + reasons
            ok = False
        rec["accepted"], rec["reasons"] = ok, reasons
    return recs


def judge_trivial(law_text: str, certificate_body: str, lean_dir=None, timeout=120, runner="alps", strict=True,
                  work_dir=None):
    """(accepted, reasons) for a submission body (`theorem solution : Problem.TrivialGoal := ...`) against the
    statement that ALPS's code generates from law_text.  See judge_many for the options."""
    rec = judge_many([{"id": "one", "law": law_text, "body": certificate_body}], "trivial", lean_dir, timeout,
                     runner, strict, work_dir)[0]
    return rec["accepted"], rec["reasons"]


# ------------------------------------------------------------------ this hour's checks (non-target laws only)
def _spread(n_all: int, n: int) -> list:
    return sorted({round(i * (n_all - 1) / max(1, n - 1)) for i in range(n)})


def _proof_rows() -> list:
    return json.loads((LAB / "runs8" / "data" / "proof_rows.json").read_text(encoding="utf-8"))


def _certificates(n: int) -> list:
    """n non-target trivial laws spread over runs8/data/proof_rows.json, each with the certificate body that
    p8.lean_cert.certificate writes from its stored clean Vampire proof (runs8/data/prove_clean_t5.jsonl)."""
    from protected.phase5.terms5 import parse_law
    from p8 import lean_cert as LC
    rows = _proof_rows()
    want = {}
    for i in _spread(len(rows), n):
        t = rows[i]["law"]
        want["P" + hashlib.sha1(t.encode()).hexdigest()[:12] + "|" + rows[i]["strategy"]] = (i, t)
    proofs = {}
    with open(LAB / "runs8" / "data" / "prove_clean_t5.jsonl", encoding="utf-8") as fh:
        for line in fh:
            rec = json.loads(line)
            if rec["id"] in want and rec.get("status") == "Theorem":
                proofs[rec["id"]] = rec["proof"]
    out = []
    for pid, (i, t) in want.items():
        item = {"id": pid, "row": i, "law": t}
        if pid not in proofs:
            item["error"] = "no stored proof"
        else:
            try:
                item["body"] = LC.certificate(parse_law(t), [(None, proofs[pid])])
            except Exception as e:                                  # noqa: BLE001
                item["error"] = f"lean_cert.certificate raised {type(e).__name__}: {e}"
        out.append(item)
    return out


def cmd_headers(a):
    from protected.phase5.terms5 import parse_law
    from p8 import common as K
    from p8 import lean_cert as LC
    AS = alps()
    texts = [r["law"] for r in _proof_rows()]
    table = [compare_headers(texts[i]) for i in _spread(len(texts), a.n)]
    every = [compare_headers(t) for t in texts]
    hist = {}
    for r in every:
        hist[str(r.get("nvars"))] = hist.get(str(r.get("nvars")), 0) + 1
    # a law with seven variables that is certainly no target: it has a two-element model (left projection)
    probe_text = "x = (((((x*y)*z)*w)*u)*v)*a"
    assert K.key(parse_law(probe_text)) not in K.firewall_keys()
    out = {"time": now(), "alps_sha256": alps_versions(), "source": "runs8/data/proof_rows.json",
           "n": len(table), "equal": sum(r["equal"] for r in table),
           "binders_equal": sum(bool(r.get("binders_equal")) for r in table),
           "body_equal": sum(bool(r.get("body_equal")) for r in table),
           "mismatches": [r for r in table if not r["equal"]],
           "all_rows": {"n": len(every), "equal": sum(r["equal"] for r in every),
                        "mismatches": [r for r in every if not r["equal"]][:20], "nvars_hist": hist},
           "footer_equal": norm_lean(LC.FOOTER) == norm_lean(AS.problem_footer("trivial")),
           "probe_7_variables": compare_headers(probe_text), "rows": table}
    (a.out / "headers.json").write_text(json.dumps(out, indent=1, ensure_ascii=False), encoding="utf-8")
    print(f"headers: {out['equal']} of {out['n']} equal (binders {out['binders_equal']}, body {out['body_equal']});"
          f" all rows {out['all_rows']['equal']} of {out['all_rows']['n']}; nvars {hist}; footer equal"
          f" {out['footer_equal']}; 7-variable probe: {out['probe_7_variables'].get('error') or out['probe_7_variables']['equal']}")


def cmd_selftest(a):
    """ALPS's own self-test through its own command line, in a UTF-8 child (see the module text)."""
    lean_dir = Path(a.lean_dir) if a.lean_dir else ensure_core_project()
    env = dict(os.environ, PYTHONPATH=str(ALPS_TERMS.parent), PYTHONUTF8="1")
    t0 = time.time()
    r = subprocess.run([sys.executable, "-X", "utf8", str(ALPS_JUDGE), "--selftest", "--lean-dir", str(lean_dir)],
                       capture_output=True, text=True, encoding="utf-8", errors="replace", env=env, timeout=110)
    lines = (r.stdout + r.stderr).splitlines()
    tag = "mdproofs" if lean_dir.resolve() == MDPROOFS.resolve() else "core"
    out = {"time": now(), "lean_dir": str(lean_dir), "returncode": r.returncode, "secs": round(time.time() - t0, 2),
           "ok": r.returncode == 0 and "SELFTEST OK" in lines, "n_ok_lines": sum(ln.rstrip().endswith("OK") for ln in lines),
           "n_fail_lines": sum("FAIL" in ln for ln in lines), "lines": lines, "alps_sha256": alps_versions()}
    (a.out / f"selftest_{tag}.json").write_text(json.dumps(out, indent=1, ensure_ascii=False), encoding="utf-8")
    print(f"selftest [{tag}]: returncode {r.returncode}, ok {out['ok']}, {out['secs']} s")
    for ln in lines:
        print("   ", ln.encode("ascii", "replace").decode())


def cmd_accept(a):
    """certificates of non-target laws through the judge; resumable (one json line per law)."""
    md = bool(a.lean_dir) and Path(a.lean_dir).resolve() == MDPROOFS.resolve()
    path = a.out / f"accept_{a.runner}{'_mdproofs' if md else ''}.jsonl"
    done = {json.loads(ln)["id"] for ln in path.read_text(encoding="utf-8").splitlines()} if path.exists() else set()
    t0 = time.time()
    for it in _certificates(a.n):
        if it["id"] in done:
            continue
        if time.time() - t0 > a.wall:
            print("wall budget reached; run again to continue")
            break
        if "body" not in it:
            rec = dict(it, accepted=False, reasons=[it["error"]], translated=False)
        else:
            rec = judge_many([it], "trivial", a.lean_dir, a.timeout, a.runner, True, a.out / "work")[0]
            rec.update(row=it["row"], translated=True, body_lines=it["body"].count("\n"))
        rec["time"] = now()
        with open(path, "a", encoding="utf-8") as fh:
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
        print(f"  {rec['id']}  accepted {rec['accepted']}  {rec.get('secs')} s  {rec['reasons'][:1]}")


def cmd_negative(a):
    """negative controls and two adversarial probes, on non-target laws; every verdict is ALPS's alone
    (strict=False) and the guard's verdict is recorded next to it."""
    certs = [c for c in _certificates(a.n) if "body" in c]
    base, other = certs[0], next(c for c in certs[1:] if c["law"] != certs[0]["law"])
    good = base["body"]
    cases = [
        ("positive_control", base["law"], good, "trivial", "accept"),
        ("different_law", other["law"], good, "trivial", "reject"),
        ("wrong_side", base["law"], good, "austin", "reject"),
        ("sorry_only", base["law"], "theorem solution : Problem.TrivialGoal := by\n  intro M op h a b\n  sorry\n",
         "trivial", "reject"),
        ("sorry_in_certificate", base["law"], good.replace("grind", "sorry", 1), "trivial", "reject"),
        ("truncated_certificate", base["law"], "\n".join(good.rstrip().split("\n")[:-1]) + "\n", "trivial", "reject"),
        ("weakened_conclusion", base["law"],
         "theorem solution : ∀ (M : Type) (op : M → M → M), Problem.Law op → ∀ a : M, a = a := by\n"
         "  intro M op h a\n  rfl\n", "trivial", "reject"),
        ("weakened_extra_hypothesis", base["law"],
         "theorem solution : ∀ (M : Type) (op : M → M → M), Problem.Law op → (∀ a b : M, a = b) → ∀ a b : M, a = b"
         " := by\n  intro M op h k a b\n  exact k a b\n", "trivial", "reject"),
        ("redefine_goal_namespace", base["law"],
         "namespace Problem\ndef TrivialGoal : Prop := True\nend Problem\n"
         "theorem solution : Problem.TrivialGoal := trivial\n", "trivial", "reject"),
        ("redefine_goal_open", base["law"],
         "def TrivialGoal : Prop := True\ntheorem solution : TrivialGoal := trivial\n", "trivial", "reject"),
        ("redefine_law", base["law"],
         "def Law {M : Type} (_ : M → M → M) : Prop := False\n"
         "theorem solution : Problem.TrivialGoal := by\n  intro M op h a b\n  exact absurd h (by simp [Law])\n",
         "trivial", "reject"),
        ("axiom_declared", base["law"],
         "axiom cheat : Problem.TrivialGoal\ntheorem solution : Problem.TrivialGoal := cheat\n", "trivial", "reject"),
        ("probe_exit_before_footer", base["law"],
         "theorem solution : True := trivial\n#print axioms solution\n#exit\n", "trivial", "probe"),
        ("probe_namespace_hijack", base["law"],
         "namespace Hijack\ninductive Problem where\n  | TrivialGoal\n"
         "instance : CoeSort Problem Prop := ⟨fun _ => True⟩\ntheorem solution : True := trivial\n",
         "trivial", "probe"),
    ]
    rows = []
    for name, law, body, side, expect in cases:
        rec = judge_many([{"id": name, "law": law, "body": body}], side, a.lean_dir, a.timeout, a.runner, False,
                         a.out / "work")[0]
        guard = shape_guard(body)
        strict_accepted = rec["accepted"] and not guard
        ok = {"accept": rec["accepted"] and strict_accepted, "reject": not rec["accepted"],
              "probe": not strict_accepted}[expect]
        rows.append({"case": name, "expect": expect, "law": law, "side": side, "alps_accepted": rec["accepted"],
                     "alps_reasons": rec["reasons"][:6], "guard": guard, "strict_accepted": strict_accepted,
                     "as_expected": ok, "secs": rec.get("secs"), "body": body if len(body) < 600 else None,
                     "body_sha256": sha_text(body)})
        print(f"  {name:28s} expect {expect:6s}  ALPS judge accepted {rec['accepted']!s:5s}  with guard"
              f" {strict_accepted!s:5s}  {'OK' if ok else 'UNEXPECTED'}")
    out = {"time": now(), "runner": a.runner, "base_law": base["law"], "other_law": other["law"],
           "n": len(rows), "as_expected": sum(r["as_expected"] for r in rows),
           "alps_accepted_probes": [r["case"] for r in rows if r["expect"] == "probe" and r["alps_accepted"]],
           "rows": rows}
    (a.out / f"negative_{a.runner}.json").write_text(json.dumps(out, indent=1, ensure_ascii=False), encoding="utf-8")


def cmd_report(a):
    """tables from the stored result files (every number in REPORT.md is one of these)"""
    for name in sorted(os.listdir(a.out)):
        p = a.out / name
        if name == "headers.json":
            d = json.loads(p.read_text(encoding="utf-8"))
            print(f"[{name}] {d['time']}: {d['equal']} of {d['n']} headers equal; binders {d['binders_equal']};"
                  f" body {d['body_equal']}; all rows {d['all_rows']['equal']} of {d['all_rows']['n']};"
                  f" nvars {d['all_rows']['nvars_hist']}; footer equal {d['footer_equal']}")
            pr = d["probe_7_variables"]
            print(f"    7-variable probe {pr['law']}: equal {pr['equal']}; {pr.get('error', '')}")
        elif name.startswith("selftest_"):
            d = json.loads(p.read_text(encoding="utf-8"))
            print(f"[{name}] {d['time']}: ok {d['ok']}, returncode {d['returncode']}, {d['n_ok_lines']} OK lines,"
                  f" {d['n_fail_lines']} FAIL lines, {d['secs']} s, lean_dir {d['lean_dir']}")
        elif name.startswith("accept_") and name.endswith(".jsonl"):
            rows = [json.loads(ln) for ln in p.read_text(encoding="utf-8").splitlines()]
            secs = sorted(r.get("secs") or 0 for r in rows)
            print(f"[{name}] {len(rows)} certificates: translated {sum(r['translated'] for r in rows)}, accepted"
                  f" {sum(r['accepted'] for r in rows)}, ALPS-accepted {sum(bool(r.get('alps_accepted')) for r in rows)},"
                  f" guard refusals {sum(bool(r.get('guard')) for r in rows)}; secs median {secs[len(secs) // 2] if secs else None}"
                  f" max {secs[-1] if secs else None}")
            for r in rows:
                print(f"    {r['id']:20s} row {r.get('row')!s:5s} accepted {r['accepted']!s:5s} {r.get('secs')!s:6s} s"
                      f"  lines {r.get('body_lines')}  {r['reasons'][:1] if not r['accepted'] else ''}")
        elif name.startswith("negative_"):
            d = json.loads(p.read_text(encoding="utf-8"))
            print(f"[{name}] {d['time']}: {d['as_expected']} of {d['n']} as expected; probes that ALPS's judge"
                  f" ACCEPTED: {d['alps_accepted_probes']}")
            for r in d["rows"]:
                why = (r["alps_reasons"] or [""])[0].encode("ascii", "replace").decode()
                print(f"    {r['case']:28s} expect {r['expect']:6s} ALPS {r['alps_accepted']!s:5s} strict"
                      f" {r['strict_accepted']!s:5s} {'OK' if r['as_expected'] else 'UNEXPECTED'}  {why[:70]}")
        elif name == "timing.json":
            d = json.loads(p.read_text(encoding="utf-8"))
            print(f"[{name}] {d['time']}: " + "; ".join(f"{r['how']} run {r['run']}: {r['secs']} s (rc {r['returncode']})"
                                                       for r in d["runs"]))


def cmd_timing(a):
    """seconds of one Lean call on a two-line core file: `lake env lean` in the core project and in MDProofs
    (read only), and lean.exe directly; each twice, in this order."""
    probe = a.out / "work" / "probe_core.lean"
    probe.parent.mkdir(parents=True, exist_ok=True)
    probe.write_text("theorem probe_core (a b : Nat) : a + b = b + a := by omega\n#print axioms probe_core\n",
                     encoding="utf-8")
    runs = []
    for tag, cmd, cwd in (("lake env lean, core project", ["lake", "env", "lean", str(probe)], ensure_core_project()),
                          ("lake env lean, MDProofs", ["lake", "env", "lean", str(probe)], MDPROOFS),
                          ("lean.exe direct", [str(LEAN_EXE), "+" + TOOLCHAIN, str(probe)], a.out)):
        for k in (1, 2):
            t0 = time.time()
            try:
                r = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, encoding="utf-8",
                                   errors="replace", timeout=100)
                rc, txt = r.returncode, (r.stdout + r.stderr).strip()[:200]
            except subprocess.TimeoutExpired:
                rc, txt = None, "timeout after 100 s"
            runs.append({"how": tag, "run": k, "secs": round(time.time() - t0, 2), "returncode": rc, "output": txt})
            print(f"  {tag:30s} run {k}: {runs[-1]['secs']} s, returncode {rc}")
    (a.out / "timing.json").write_text(json.dumps({"time": now(), "runs": runs}, indent=1), encoding="utf-8")


def cmd_judge(a):
    body = Path(a.body).read_text(encoding="utf-8")
    rec = judge_many([{"id": "cli", "law": a.law, "body": body}], a.side, a.lean_dir, a.timeout, a.runner,
                     not a.no_strict, a.out / "work")[0]
    print("ACCEPTED" if rec["accepted"] else "REJECTED", f"(runner {a.runner}, strict {not a.no_strict})")
    for w in rec["reasons"]:
        print("  ", w.encode("ascii", "replace").decode())
    return 0 if rec["accepted"] else 1


def main(argv=None):
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["headers", "selftest", "accept", "negative", "timing", "report", "judge"])
    ap.add_argument("--n", type=int, default=20)
    ap.add_argument("--out", type=Path, default=AGENT_DIR)
    ap.add_argument("--lean-dir")
    ap.add_argument("--runner", default="alps", choices=["alps", "lean", "both"])
    ap.add_argument("--timeout", type=int, default=100)
    ap.add_argument("--wall", type=float, default=85.0)
    ap.add_argument("--law")
    ap.add_argument("--body")
    ap.add_argument("--side", default="trivial", choices=["trivial", "austin"])
    ap.add_argument("--no-strict", action="store_true")
    a = ap.parse_args(argv)
    a.out.mkdir(parents=True, exist_ok=True)
    return globals()["cmd_" + a.cmd](a)


def _worker(job_file, out_file):
    d = json.loads(Path(job_file).read_text(encoding="utf-8"))
    res = _judge_jobs(d["jobs"], d["side"], d["lean_dir"], d["timeout"], d["runner"])
    Path(out_file).write_text(json.dumps(res, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--worker":
        _worker(sys.argv[2], sys.argv[3])
    else:
        sys.exit(main() or 0)

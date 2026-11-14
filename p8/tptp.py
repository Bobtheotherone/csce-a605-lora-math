"""Phase 8: TPTP encodings for the collapse channel (law |= x = y) and a parser for Vampire's proofs.

A law is the lab's canonical pair (lhs, rhs) of terms (variables are ints, products are 2-tuples)."""
from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path

from protected.phase5.terms5 import canon, show_law, variables

WSL_LAB = "/mnt/d/Claude/Project_LoRA/lab"
VAMPIRE = f"{WSL_LAB}/external/vampire_linux/vampire"


def t2tptp(t, names=None) -> str:
    if isinstance(t, int):
        return f"X{t}" if names is None else names[t]
    return f"m({t2tptp(t[0], names)},{t2tptp(t[1], names)})"


def eq2tptp(eq) -> str:
    vs = sorted(variables(eq[0]) | variables(eq[1]))
    q = f"![{','.join('X%d' % v for v in vs)}]: " if vs else ""
    return f"{q}({t2tptp(eq[0])} = {t2tptp(eq[1])})"


def problem(law, lemmas=(), goal=None) -> str:
    """axioms: the law and already proved lemmas; conjecture: an equation, or x = y when goal is None."""
    out = [f"fof(law,axiom,{eq2tptp(law)})."]
    for i, w in enumerate(lemmas):
        out.append(f"fof(lem{i},axiom,{eq2tptp(w)}).")
    out.append("fof(goal,conjecture,![X,Y]:(X=Y))." if goal is None else f"fof(goal,conjecture,{eq2tptp(goal)}).")
    return "\n".join(out) + "\n"


# ------------------------------------------------------------------ proof parsing
_LINE = re.compile(r"^\s*(\d+)\.\s+(.*?)\s+\[([^\]]*)\]\s*$")
_TOK = re.compile(r"\s*(m\(|X\d+|sK\d+|[(),]|!=|=)")


def _parse_term(s, i):
    """parses m(a,b) / X12 / sK0 starting at s[i]; returns (term, next index).  Skolem constants become strings."""
    if s.startswith("m(", i):
        a, i = _parse_term(s, i + 2)
        assert s[i] == ",", s[i:]
        b, i = _parse_term(s, i + 1)
        assert s[i] == ")", s[i:]
        return (a, b), i + 1
    m = re.match(r"X(\d+)", s[i:])
    if m:
        return int(m.group(1)), i + m.end()
    m = re.match(r"sK\d+", s[i:])
    if m:
        return m.group(0), i + m.end()
    raise ValueError(s[i:i + 20])


def parse_unit(formula: str):
    """'m(X0,X1) = X0' or '( ! [X0,X1] : (m(..) = ..) )' -> (lhs, rhs, positive), or None if the formula is not a
    unit (dis)equation between terms."""
    f = formula.strip()
    while True:
        if f.startswith("(") and f.endswith(")") and _balanced(f[1:-1]):
            f = f[1:-1].strip()
        elif f.startswith("!") and not f.startswith("!="):
            g = re.sub(r"^!\s*\[[^\]]*\]\s*:\s*", "", f).strip()
            if g == f:
                return None
            f = g
        else:
            break
    f = f.replace(" ", "")
    for op, pos in (("!=", False), ("=", True)):
        k = _top_level(f, op)
        if k >= 0:
            try:
                a, i = _parse_term(f, 0)
                if i != k:
                    return None
                b, j = _parse_term(f, k + len(op))
                if j != len(f):
                    return None
                return a, b, pos
            except (ValueError, AssertionError, IndexError):
                return None
    return None


def _balanced(s):
    d = 0
    for ch in s:
        d += ch == "("
        d -= ch == ")"
        if d < 0:
            return False
    return d == 0


def _top_level(f, op):
    d = 0
    for i, ch in enumerate(f):
        d += ch == "("
        d -= ch == ")"
        if d == 0 and f.startswith(op, i) and (op == "!=" or (i == 0 or f[i - 1] != "!")):
            return i
    return -1


def has_skolem(t) -> bool:
    return isinstance(t, str) or (isinstance(t, tuple) and (has_skolem(t[0]) or has_skolem(t[1])))


_FOF = re.compile(r"fof\((f\d+),(\w+),\(\s*(.*?)\s*\),\s*(inference|file|introduced)\((.*?)\)\)\.\s*$",
                  re.DOTALL | re.MULTILINE)


def proof_steps(proof_text: str) -> list:
    """[(name, formula text, rule, [parent names])] from Vampire's TPTP proof output (the last proof in the text)."""
    k = proof_text.rfind("SZS output start Proof")
    body = proof_text[k:] if k >= 0 else proof_text
    out = []
    for chunk in re.split(r"(?m)^(?=fof\()", body):
        m = _FOF.search(chunk.strip() + "\n")
        if not m:
            continue
        name, role, formula, kind, rest = m.groups()
        if kind == "inference":
            rule = rest.split(",", 1)[0].strip()
            parents = re.findall(r"f\d+", rest.rsplit("[", 1)[-1])
        else:
            rule, parents = kind, []
        out.append((name, formula, rule, parents))
    return out


def proof_lemmas(proof_text: str) -> list:
    """Skolem-free positive unit equations derived in the proof by an inference (consequences of the axioms),
    canonical, in proof order, without input formulas.  Returns [(canonical equation, step name, rule)]."""
    seen, out = set(), []
    for name, f, rule, parents in proof_steps(proof_text):
        if rule in ("file", "introduced", "cnf_transformation", "negated_conjecture", "ennf_transformation",
                    "rectify", "flattening", "skolemisation", "nnf_transformation"):
            continue
        u = parse_unit(f)
        if u is None or not u[2] or has_skolem(u[0]) or has_skolem(u[1]):
            continue
        eq = canon(u[0], u[1])
        k = show_law(eq)
        if k not in seen:
            seen.add(k)
            out.append((eq, name, rule))
    return out


# ------------------------------------------------------------------ running batches under WSL
def run_batch(jobs: list, out_path: Path, workers: int = 5, log=print) -> dict:
    """jobs: [{"id", "tptp", "args", "timeout"}]; returns {id: record}.  Resumable through out_path (jsonl)."""
    out_path = Path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    jf = out_path.with_suffix(".jobs.json")
    jf.write_text(json.dumps(jobs))
    to_wsl = lambda p: "/mnt/" + str(p.resolve()).replace(":", "").replace("\\", "/").replace("D/", "d/", 1)
    r = subprocess.run(["wsl", "-d", "Ubuntu", "--", "python3", f"{WSL_LAB}/p8/wsl_vampire.py", VAMPIRE, to_wsl(jf),
                        to_wsl(out_path), str(workers)], capture_output=True, text=True)
    if r.returncode != 0:
        log("wsl driver failed:", (r.stderr or r.stdout)[-400:])
    res = {}
    for line in out_path.read_text().splitlines():
        rec = json.loads(line)
        res[rec["id"]] = rec
    return res

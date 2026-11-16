"""Phase 8 design study: alternative text encodings of laws and lemmas for the lemma proposer.

The frozen prompt p8step-v1 (p8/steps8.py) is NOT changed by this module; notation 'infix' with naming 'canon'
reproduces it byte for byte (tests8/test_encodings.py checks that on every stored row).

Notations (a term over one binary operation; an equation is always '<lhs> = <rhs>'):
  infix       terms5.show_law: top-level product bare, every inner product in parentheses      x = ((y*z)*x)*w
  full        every product in parentheses, the top-level one too                              x = (((y*z)*x)*w)
  lassoc      left-associative infix, parentheses only around a right operand that is a
              product (terms5.parse_law already reads it: its parser is left-associative)       x = y*z*x*w
  prefix      Polish notation, no parentheses, no separators                                   x = ***yzxw
  prefix_sp   Polish notation, one space between symbols (one tokenizer token per symbol)      x = * * * y z x w
  postfix     reverse Polish notation, no separators                                           x = yz*x*w*
  postfix_sp  reverse Polish notation, one space between symbols                               x = y z * x * w *
Namings:
  canon       variables named x, y, z, w, u, v, a, ... in order of first occurrence (terms5.canon)
  lawvars     a lemma reuses the law's variable names wherever one of its subterms is a variant (a renaming) of a
              subterm of the law: greedy, largest subterms first; the other variables take the unused names in
              order of first occurrence.  It is a renaming, so decoding (which canonicalises) is exact.

  encode(text, notation, naming, law_text)   canonical text -> encoded text
  decode(text, notation)                     encoded text (any naming, any spacing) -> canonical text; ParseError
  prompt(law_text, known, notation, naming)  the proposer prompt in that encoding
  convert_rows(rows, notation, naming)       p8step-v1 rows -> rows of the encoding
  python -m p8.prompt8 rows --notation lassoc --naming canon
        -> runs8/agents/encodings/rows/<id>/step_rows.json, step_rows_dev.json, step_rows_info.json
"""
from __future__ import annotations

import argparse
import json
import re

from protected.phase5.terms5 import NAMES, ParseError, canon, is_var, parse_law, show_law, size
from p8 import common as K
from p8 import steps8 as S

NOTATIONS = ("infix", "full", "lassoc", "prefix", "prefix_sp", "postfix", "postfix_sp")
NAMINGS = ("canon", "lawvars")
LETTERS = "xyzwuvabcdefgh"                                       # the 14 variable letters of p8step-v1's alphabet
SYMBOLS = {"infix": "*()= ", "full": "*()= ", "lassoc": "*()= ", "prefix": "*= ", "prefix_sp": "*= ",
           "postfix": "*= ", "postfix_sp": "*= "}
ALPHABETS = {n: set(LETTERS + s) for n, s in SYMBOLS.items()}    # character masks for src.qwen5.token_tables
NOTE = {"infix": "",
        "full": "Every product is written in parentheses.\n",
        "lassoc": "Products associate to the left: a*b*c means (a*b)*c.\n",
        "prefix": "Prefix notation: *ab is the product of a and b.\n",
        "prefix_sp": "Prefix notation: * a b is the product of a and b.\n",
        "postfix": "Postfix notation: ab* is the product of a and b.\n",
        "postfix_sp": "Postfix notation: a b * is the product of a and b.\n"}
OUT = K.LAB / "runs8" / "agents" / "encodings" / "rows"


def enc_id(notation: str, naming: str) -> str:
    return S.PROMPT_ID if (notation, naming) == ("infix", "canon") else f"p8enc-{notation}-{naming}-v1"


# ---------------------------------------------------------------------------------------------------- rendering

def _name(v: int) -> str:
    return NAMES[v] if v < len(NAMES) else f"v{v}"


def _infix(t, nm, top=True):
    if is_var(t):
        return nm(t)
    s = f"{_infix(t[0], nm, False)}*{_infix(t[1], nm, False)}"
    return s if top else f"({s})"


def _full(t, nm):
    return nm(t) if is_var(t) else f"({_full(t[0], nm)}*{_full(t[1], nm)})"


def _lassoc(t, nm):
    if is_var(t):
        return nm(t)
    a, b = t
    return f"{_lassoc(a, nm)}*{nm(b) if is_var(b) else '(' + _lassoc(b, nm) + ')'}"


def _symbols(t, nm, post, acc):
    """The symbols of the Polish (post=False) or reverse Polish (post=True) form of t."""
    if is_var(t):
        acc.append(nm(t))
        return acc
    if not post:
        acc.append("*")
    _symbols(t[0], nm, post, acc)
    _symbols(t[1], nm, post, acc)
    if post:
        acc.append("*")
    return acc


_RENDER = {
    "infix": _infix,
    "full": _full,
    "lassoc": _lassoc,
    "prefix": lambda t, nm: "".join(_symbols(t, nm, False, [])),
    "prefix_sp": lambda t, nm: " ".join(_symbols(t, nm, False, [])),
    "postfix": lambda t, nm: "".join(_symbols(t, nm, True, [])),
    "postfix_sp": lambda t, nm: " ".join(_symbols(t, nm, True, [])),
}


def render(eq, notation="infix", nm=_name) -> str:
    f = _RENDER[notation]
    return f"{f(eq[0], nm)} = {f(eq[1], nm)}"


# ------------------------------------------------------------------------------------------------------- naming

def _nonvar_subterms(t, acc):
    if not is_var(t):
        acc.append(t)
        _nonvar_subterms(t[0], acc)
        _nonvar_subterms(t[1], acc)
    return acc


def _sized(t, acc):
    """Appends (size, subterm) for every non-variable subterm of t in pre-order; returns size(t)."""
    if is_var(t):
        return 1
    i = len(acc)
    acc.append(None)
    n = 1 + _sized(t[0], acc) + _sized(t[1], acc)
    acc[i] = (n, t)
    return n


def _by_size(eq):
    """Distinct non-variable subterms of both sides with their sizes, largest first (stable: order of occurrence)."""
    acc = []
    _sized(eq[0], acc)
    _sized(eq[1], acc)
    seen, out = set(), []
    for n, t in acc:
        if t not in seen:
            seen.add(t)
            out.append((n, t))
    out.sort(key=lambda p: -p[0])
    return out


def _variant(t, s, m, used):
    """Extension of the injective map m (variables of t -> variables of s) that makes t a renaming of s, or None."""
    new, taken = {}, set()
    stack = [(t, s)]
    while stack:
        a, b = stack.pop()
        if is_var(a) != is_var(b):
            return None
        if is_var(a):
            cur = m.get(a, new.get(a))
            if cur is None:
                if b in used or b in taken:
                    return None
                new[a] = b
                taken.add(b)
            elif cur != b:
                return None
        else:
            stack.append((a[1], b[1]))
            stack.append((a[0], b[0]))
    return new


def law_names(law, eq, min_size=3) -> dict:
    """Variable of eq -> name index, reusing the law's variables where a subterm of eq (of size >= min_size) is a
    variant of a subterm of the law; greedy, largest subterms first.  Always a bijection onto distinct names."""
    by = {}
    for n, s in _by_size(law):
        by.setdefault(n, []).append(s)
    m, used = {}, set()
    for n, t in _by_size(eq):
        if n < min_size:
            break
        for s in by.get(n, ()):
            new = _variant(t, s, m, used)
            if new is not None:
                m.update(new)
                used.update(new.values())
                break
    free = (i for i in range(10 ** 6) if i not in used)
    for v in _var_order(eq):
        if v not in m:
            m[v] = next(free)
    return m


def _var_order(eq):
    out, seen, stack = [], set(), [eq[1], eq[0]]
    while stack:
        t = stack.pop()
        if is_var(t):
            if t not in seen:
                seen.add(t)
                out.append(t)
        else:
            stack.append(t[1])
            stack.append(t[0])
    return out


def copy_cover(law, eq, m=None) -> float:
    """Share of eq's nodes that lie in a non-variable subterm occurring literally (same names) in the law, when eq's
    variables are named by m (identity = canonical naming).  A proxy for how much of a lemma can be copied."""
    lawsub = {t for _, t in _by_size(law)}
    ren = (lambda t: t) if m is None else (lambda t: _rename(t, m))

    def cov(t):
        if is_var(t):
            return 0
        return size(t) if t in lawsub else cov(t[0]) + cov(t[1])
    a, b = ren(eq[0]), ren(eq[1])
    return (cov(a) + cov(b)) / (size(a) + size(b))


def _rename(t, m):
    return m[t] if is_var(t) else (_rename(t[0], m), _rename(t[1], m))


# ------------------------------------------------------------------------------------------- encode and decode

def encode(text: str, notation="infix", naming="canon", law_text=None, min_size=3) -> str:
    """Canonical law or lemma text -> its text in the encoding.  naming='lawvars' needs law_text."""
    eq = parse_law(text)
    if naming == "canon":
        return render(eq, notation)
    assert naming == "lawvars" and law_text is not None, "naming 'lawvars' needs the law"
    m = law_names(parse_law(law_text), eq, min_size)
    return render(eq, notation, lambda v: _name(m[v]))


_LEX = re.compile(r"\s*([A-Za-z][0-9]*|\*|=)")


def _lex(s: str):
    s, pos, out = s.strip(), 0, []
    while pos < len(s):
        mt = _LEX.match(s, pos)
        if not mt:
            raise ParseError(f"bad character at {pos}: {s[pos:pos + 10]!r}")
        out.append(mt.group(1))
        pos = mt.end()
    return out


def _stack_term(toks, env, post):
    """One complete term in reverse Polish order (post) or Polish order (read backwards with swapped operands)."""
    st = []
    for tok in (toks if post else reversed(toks)):
        if tok == "*":
            if len(st) < 2:
                raise ParseError("operator without two operands")
            b = st.pop()
            a = st.pop()
            st.append((a, b) if post else (b, a))
        else:
            st.append(env[tok])
    if len(st) != 1:
        raise ParseError("not exactly one term")
    return st[0]


def parse(text: str, notation="infix"):
    """Encoded text -> canonical law (terms5 tuples).  Whitespace is free; any variable naming is accepted."""
    if notation in ("infix", "full", "lassoc"):
        return parse_law(text)
    toks = _lex(text)
    if toks.count("=") != 1:
        raise ParseError("need exactly one '='")
    k = toks.index("=")
    env = {}
    for tok in toks:
        if tok not in ("*", "=") and tok not in env:
            env[tok] = len(env)
    post = notation.startswith("postfix")
    return canon(_stack_term(toks[:k], env, post), _stack_term(toks[k + 1:], env, post))


def decode(text: str, notation="infix") -> str:
    """Encoded text -> canonical text (what p8.chain and the prover expect).  Raises ParseError."""
    return show_law(parse(text, notation))


def try_decode(text: str, notation="infix"):
    try:
        return decode(text, notation)
    except (ParseError, RecursionError, StopIteration):
        return None


def is_exact(text: str, notation="infix", naming="canon", law_text=None) -> bool:
    """True iff text is exactly the encoder's output for the equation it denotes."""
    c = try_decode(text, notation)
    return c is not None and encode(c, notation, naming, law_text) == text


# --------------------------------------------------------------------------------------------- prompt and rows

def prompt(law_text: str, known: list, notation="infix", naming="canon") -> str:
    """The proposer prompt; law_text and known are canonical texts (as in p8.steps8.prompt)."""
    s = S.HEAD + NOTE[notation] + f"Law: {encode(law_text, notation, naming, law_text)}\n"
    for w in known[-3:]:
        s += f"Derived: {encode(w, notation, naming, law_text)}\n"
    return s + "Derived:"


def known_of(p8step_prompt: str) -> list:
    """The 'Derived:' lemmas of a p8step-v1 prompt."""
    return [ln[len("Derived: "):] for ln in p8step_prompt.split("\n") if ln.startswith("Derived: ")]


def convert_rows(rows, notation="infix", naming="canon"):
    """p8step-v1 rows {prompt, target, law} -> rows of the encoding.  'law' stays the canonical text (firewall key,
    grouping); 'target_canon' keeps the canonical target; the trainer reads only 'prompt' and 'target'."""
    out = []
    for r in rows:
        known = known_of(r["prompt"])
        assert S.prompt(r["law"], known) == r["prompt"], "not a p8step-v1 row"
        out.append({"prompt": prompt(r["law"], known, notation, naming),
                    "target": encode(r["target"], notation, naming, r["law"]),
                    "law": r["law"], "target_canon": r["target"]})
    return out


def cmd_rows(a):
    eid = enc_id(a.notation, a.naming)
    out = (K.LAB / a.out) if a.out else OUT / eid
    assert (K.LAB / "runs8" / "agents" / "encodings") in out.resolve().parents, "rows go under runs8/agents/encodings"
    out.mkdir(parents=True, exist_ok=True)
    bad = K.firewall_keys()
    info = {"prompt": eid, "notation": a.notation, "naming": a.naming, "time": K.now(),
            "alphabet": "".join(sorted(ALPHABETS[a.notation])), "source_prompt": S.PROMPT_ID}
    # reviewer's extension (2026-11-16): --src / --src-dev convert any p8step-v1 row files (for example the
    # recommended first-run rows of runs8/agents/data-v2/first_run/); the default stays runs8/data/step_rows*.json
    srcs = {"step_rows": K.LAB / a.src if a.src else S.OUT / "step_rows.json",
            "step_rows_dev": K.LAB / a.src_dev if a.src_dev else S.OUT / "step_rows_dev.json"}
    for name, src in srcs.items():
        rows = json.loads(src.read_text())
        for law in sorted({r["law"] for r in rows}):
            assert K.key(parse_law(law)) not in bad, "target or calibration law in the training material"
        if name == "step_rows_dev":
            assert all(S.is_dev(r["law"]) for r in rows), "the held-out file holds a training law"
        else:
            assert not any(S.is_dev(r["law"]) for r in rows), "the training file holds a held-out law"
        conv = convert_rows(rows, a.notation, a.naming)
        for r, c in zip(rows, conv):                                 # exact round trip of every target and prompt
            assert decode(c["target"], a.notation) == r["target"]
            assert [decode(ln[len("Derived: "):], a.notation) for ln in c["prompt"].split("\n")
                    if ln.startswith("Derived: ")] == known_of(r["prompt"])
        (out / f"{name}.json").write_text(json.dumps(conv, indent=0))
        info[name] = {"rows": len(conv), "laws": len({r["law"] for r in rows}), "source": str(src.relative_to(K.LAB)),
                      "source_sha256": K.sha_file(src), "sha256": K.sha_file(out / f"{name}.json"),
                      "targets_outside_alphabet": sum(1 for c in conv if not set(c["target"]) <= ALPHABETS[a.notation])}
    info["firewall"] = ("asserted with p8.common.firewall_keys: no law of the frozen open list, the listed order-five "
                        "laws or the ladder units")
    (out / "step_rows_info.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info))
    print("example:\n" + conv[0]["prompt"] + " " + conv[0]["target"])


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["rows"])
    ap.add_argument("--notation", choices=NOTATIONS, default="lassoc")
    ap.add_argument("--naming", choices=NAMINGS, default="canon")
    ap.add_argument("--out", default=None, help="directory under runs8/agents/encodings (relative to lab/)")
    ap.add_argument("--src", default=None, help="p8step-v1 training rows to convert (relative to lab/)")
    ap.add_argument("--src-dev", dest="src_dev", default=None, help="p8step-v1 held-out rows to convert")
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()

"""Public-record check (INVARIANTS A7) and reusable record tooling.  Written by role C3 of the swarm of 2026-11-20.

Purpose.  A list of laws found anywhere (a paper, a README, a forum post, a TPTP or Lean file, a table) must be
matched automatically against the lab's candidates.  Every law text is normalised to the lab's duality-class key
terms5.class_key, which is invariant under renaming of variables, swapping the two sides and duality (mirror image).

  1. parse_any(text)   one law in any notation -> canonical law (terms5 representation).
       operation symbols  * ◇ ⋄ ◊ · ⋅ ∘ • ∗ × ⊙ ⊗ ★ ⋆ ∙ and LaTeX \\diamond \\cdot \\ast \\star \\circ \\bullet \\times
                          \\op \\odot \\otimes \\lozenge \\mathbin{..}; juxtaposition (x = y(xz)); prefix functions
                          f(x,y), m(x,y), mult(X,Y) (TPTP), op(x,y)
       equality           = ≃ ≈ ≅ ≡ == \\approx \\simeq \\equiv
       variables          a letter with optional digits or primes, subscripts x_1 / x_{12}; X and x are different
       products without parentheses associate to the left (Lean's infixl ◇ of the ETP)
  2. extract(text)     every law in free text -> [(span, law, key)]; liberal on purpose (several readings of one
                       span are all returned), because a false reading only matters if it hits a candidate class,
                       and a hit is always shown with its span for a human to confirm.
  3. candidates()      the candidate entries on record (clause programs and completion-repair term models).
  4. offline()         the official record held on disk: ALPS's frozen status table, the ETP order-five tables
                       (record5/record6), and the INSTANCE relation (a candidate is a substitution instance of a law
                       with a public status, or a law with a public status is an instance of the candidate).
  5. tt                runs the A4 gate `python -m tools.tt_check --ids ...` on candidates of the frozen open list
                       (verdicts only; this module never reads the quarantined repository or its index).
  6. verdicts          combines 3-5 with the dated web observations of runs8/swarm/C3/web/observations.json into one
                       verdict per candidate.

Subcommands (from lab/, PYTHONPATH = lab/compat;lab):
  python -m p8.recordcheck selftest
  python -m p8.recordcheck key "x = y ◇ (x ◇ z)" "X = mult(Y, mult(X, Z))"
  python -m p8.recordcheck candidates
  python -m p8.recordcheck offline
  python -m p8.recordcheck tt
  python -m p8.recordcheck scan FILE --source NAME [--url URL]
  python -m p8.recordcheck verdicts
  python -m p8.recordcheck shortlist ID[,ID...]       human checklist rows (search strings) for a short list

Firewall (A4).  `scan` refuses any path that contains '_quarantine' or 'trace-tree' or 'trace_tree' unless the
flag --i-am-the-human is given: agents never scan the quarantined Trace-Tree repository; a human may.  ALPS is read
only through the frozen status extract runs8/alps_status.json (law text and status label).
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import html
import json
import re
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import canon, class_key, mirror, show_law
from protected.phase6 import record6

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "swarm" / "C3"
OPEN_LIST = LAB / "research" / "hunt_open_list.json"
OPEN_LIST_SHA = "f58e653d00253ea2bc47ffd4333aeed68c8fba31ce8c559357ddcf379542fa63"
ALPS = LAB / "runs8" / "alps_status.json"
OPEN_ALL = LAB / "runs8" / "sets" / "open_all.json"


def now() -> str:
    return time.strftime("%Y-%m-%d %H:%M:%S")


def sha_file(p) -> str:
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


# ----------------------------------------------------------------------------------------------------------------
# 1. Normalisation of one law
# ----------------------------------------------------------------------------------------------------------------

OP_CHARS = "◇⋄◊♢·⋅∘•∗×⊙⊗★⋆∙✱⨯⊛"
EQ_CHARS = "≃≈≅≡"
JUX_LETTERS = set("xyzwuvt")          # letters a juxtaposed product may be split into (x = y(xz))
_LATEX_SUBS = [
    (re.compile(r"\\(?:mathrm|operatorname|mathit|mathsf|mathtt|text|textrm)\s*\{([^{}]*)\}"), r" \1 "),
    (re.compile(r"\\mathbin\s*\{[^{}]*\}"), " * "),
    (re.compile(r"\\(?:diamond|Diamond|diamondsuit|lozenge|cdot|cdotp|ast|star|circ|bullet|times|op|odot|otimes|"
                r"triangleright|centerdot)(?![A-Za-z])"), " * "),
    (re.compile(r"\\(?:approx|simeq|equiv|cong|doteq|eqsim)(?![A-Za-z])"), " = "),
    (re.compile(r"\\(?:left|right|bigl|bigr|Bigl|Bigr|biggl|biggr|big|Big|bigg|Bigg)(?![A-Za-z])"), " "),
    (re.compile(r"\\[,;:! ]"), " "),
    (re.compile(r"\\(?:quad|qquad)(?![A-Za-z])"), " ; "),
    (re.compile(r"\\[()\[\]]"), " ; "),          # \( \) \[ \] math delimiters break spans
]
_SUB1 = re.compile(r"([A-Za-z])_\{([A-Za-z0-9]+)\}")
_SUB2 = re.compile(r"([A-Za-z])_([A-Za-z0-9])")
_TOK = re.compile(r"\s*(?:([A-Za-z][A-Za-z0-9]*'*)|(\d+)|(\*)|(\()|(\))|(,)|(=)|(\S))")


def prenormalise(s: str) -> str:
    """Map every notation to ASCII: '*' for the operation, '=' for equality, '(' ')' for all brackets."""
    s = html.unescape(s)
    s = s.replace(":=", " ; ").replace("==", "=").replace("$", " ")
    for rx, rep in _LATEX_SUBS:
        s = rx.sub(rep, s)
    s = _SUB1.sub(r"\1\2", s)
    s = _SUB2.sub(r"\1\2", s)
    s = s.translate({ord(c): " * " for c in OP_CHARS})
    s = s.translate({ord(c): " = " for c in EQ_CHARS})
    s = s.translate({ord("["): "(", ord("]"): ")", ord("{"): "(", ord("}"): ")"})
    return s


def tokens(s: str):
    """Tokens of a prenormalised string: (kind, text) with kind VAR, WORD, NUM, OP, LP, RP, COMMA, EQ, OTHER."""
    out = []
    for m in _TOK.finditer(s):
        w, num, op, lp, rp, comma, eq, other = m.groups()
        if w is not None:
            out.append(("VAR" if re.fullmatch(r"[A-Za-z][0-9]*'*", w) else "WORD", w))
        elif num is not None:
            out.append(("NUM", num))
        elif op:
            out.append(("OP", op))
        elif lp:
            out.append(("LP", lp))
        elif rp:
            out.append(("RP", rp))
        elif comma:
            out.append(("COMMA", comma))
        elif eq:
            out.append(("EQ", eq))
        else:
            out.append(("OTHER", other))
    return out


class _Fail(Exception):
    pass


def _jux_split(toks):
    """For juxtaposition: a WORD made only of letters in JUX_LETTERS is a product of one-letter variables."""
    out = []
    for k, t in toks:
        if k == "WORD" and set(t) <= JUX_LETTERS:
            out.extend(("VAR", c) for c in t)
        else:
            out.append((k, t))
    return out


def _num_vars(toks):
    """For laws written with numbered variables (the ETP blueprint's '(1 ◇ 1) ◇ 0 ≃ 0'): NUM -> VAR '#n'."""
    return [("VAR", "#" + t) if k == "NUM" else (k, t) for k, t in toks]


def _readings(L, R):
    """The token readings tried for one '=': explicit operator; numbered variables (only with an explicit
    operator present); juxtaposition (only without one)."""
    has_op = any(k == "OP" for k, _ in L + R)
    out = [("op", L, R)]
    if has_op and any(k == "NUM" for k, _ in L + R):
        out.append(("op", _num_vars(L), _num_vars(R)))
    if not has_op:
        out.append(("jux", _jux_split(L), _jux_split(R)))
    return out


def _parse(toks, i, mode):
    """Greedy recursive descent from toks[i]; returns (term, j).  Variables are names (str); products are pairs.
    mode 'op': explicit '*' (left associative) and prefix functions NAME(a, b); mode 'jux': implicit products."""
    t, i = _factor(toks, i, mode)
    while i < len(toks):
        if mode == "op" and toks[i][0] == "OP":
            u, i = _factor(toks, i + 1, mode)
            t = (t, u)
        elif mode == "jux" and toks[i][0] in ("VAR", "LP"):
            u, i = _factor(toks, i, mode)
            t = (t, u)
        else:
            break
    return t, i


def _factor(toks, i, mode):
    if i >= len(toks):
        raise _Fail
    k, t = toks[i]
    if mode == "op" and k in ("VAR", "WORD") and i + 1 < len(toks) and toks[i + 1][0] == "LP":
        a, j = _parse(toks, i + 2, mode)                     # prefix function f(a, b)
        if j < len(toks) and toks[j][0] == "COMMA":
            b, j = _parse(toks, j + 1, mode)
            if j < len(toks) and toks[j][0] == "RP":
                return (a, b), j + 1
        raise _Fail
    if k == "VAR":
        return t, i + 1
    if k == "LP":
        a, j = _parse(toks, i + 1, mode)
        if j < len(toks) and toks[j][0] == "RP":
            return a, j + 1
        raise _Fail
    raise _Fail


def _to_law(lhs, rhs):
    names = {}

    def conv(t):
        if isinstance(t, str):
            if t not in names:
                names[t] = len(names)
            return names[t]
        return (conv(t[0]), conv(t[1]))
    a = conv(lhs)
    b = conv(rhs)
    return canon(a, b)


def ops(t) -> int:
    return 0 if isinstance(t, int) else 1 + ops(t[0]) + ops(t[1])


def parse_any(text: str):
    """One law in any supported notation -> canonical law; raises ValueError if the text is not exactly one law."""
    toks = tokens(prenormalise(text))
    eqs = [i for i, (k, _) in enumerate(toks) if k == "EQ"]
    if len(eqs) != 1:
        raise ValueError(f"need exactly one '=' in {text!r}")
    L, R = toks[:eqs[0]], toks[eqs[0] + 1:]
    for mode, l_, r_ in _readings(L, R):
        try:
            a, i = _parse(l_, 0, mode)
            b, j = _parse(r_, 0, mode)
        except (_Fail, RecursionError):
            continue
        if i == len(l_) and j == len(r_):
            return _to_law(a, b)
    raise ValueError(f"not a law: {text!r}")


def key(law_or_text) -> str:
    """Duality-class key of a law (canonical tuple form or any text form)."""
    law = parse_any(law_or_text) if isinstance(law_or_text, str) else law_or_text
    return str(class_key(law))


# ----------------------------------------------------------------------------------------------------------------
# 2. Extraction of every law in free text
# ----------------------------------------------------------------------------------------------------------------

_ETP_NUM = re.compile(r"(?:\b(?:Equation|equation|Eq|eq|EQ|Eqn|eqn)\.?\s*[_\-#]?\s*|\bE)(\d{1,6})\b")
MAX_SIDE = 80          # tokens on each side of '=' that are looked at


def _all_suffix_terms(toks, mode):
    """Every complete term that ends at the end of toks (start index varies)."""
    out = []
    for i in range(max(0, len(toks) - MAX_SIDE), len(toks)):
        try:
            t, j = _parse(toks, i, mode)
        except (_Fail, RecursionError):
            continue
        if j == len(toks):
            out.append(t)
    return out


def _all_prefix_terms(toks, mode):
    """Every complete term that starts at toks[0]: the greedy one and its shorter readings."""
    out = []
    toks = toks[:MAX_SIDE]
    for j in range(len(toks), 0, -1):
        try:
            t, e = _parse(toks[:j], 0, mode)
        except (_Fail, RecursionError):
            continue
        if e == j:
            out.append(t)
    return out


def _regions(toks):
    """For each '=', the maximal runs of law tokens to its left and right."""
    law_kinds = {"VAR", "WORD", "NUM", "OP", "LP", "RP", "COMMA"}
    for k, (kind, _) in enumerate(toks):
        if kind != "EQ":
            continue
        a = k
        while a > 0 and toks[a - 1][0] in law_kinds:
            a -= 1
        b = k + 1
        while b < len(toks) and toks[b][0] in law_kinds:
            b += 1
        yield toks[a:k], toks[k + 1:b]


def extract(text: str, min_ops: int = 1):
    """Every law readable in text -> list of dicts {span, law, key, ops}; one entry per distinct law."""
    seen, out = set(), []
    chunks = text.splitlines() + [" ".join(text.splitlines())]       # per line, and once with lines joined
    for chunk in chunks:
        toks = tokens(prenormalise(chunk))
        for L, R in _regions(toks):
            if not L or not R:
                continue
            for mode, l_, r_ in _readings(L, R):
                lefts = _all_suffix_terms(l_, mode)
                if not lefts:
                    continue
                rights = _all_prefix_terms(r_, mode)
                for a in lefts:
                    for b in rights:
                        try:
                            law = _to_law(a, b)
                        except RecursionError:
                            continue
                        n = ops(law[0]) + ops(law[1])
                        if n < min_ops or law in seen:
                            continue
                        seen.add(law)
                        out.append({"span": show_law(law), "law": law, "key": str(class_key(law)), "ops": n,
                                    "mode": mode})
    return out


def etp_numbers(text: str):
    """ETP equation numbers mentioned in text ('Equation 5093', 'E5093', 'eq. 5093')."""
    return sorted({int(m.group(1)) for m in _ETP_NUM.finditer(text)})


# ----------------------------------------------------------------------------------------------------------------
# 3. Candidates on record
# ----------------------------------------------------------------------------------------------------------------

def _jl(p):
    p = LAB / p
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()]


def open_list() -> dict:
    assert sha_file(OPEN_LIST) == OPEN_LIST_SHA, "the frozen open list changed"
    return {e["id"]: e for e in json.loads(OPEN_LIST.read_text(encoding="utf-8"))["entries"]}


def _plain_id(i: str) -> str:
    return i.split(":", 1)[1] if ":" in i else i


CANDIDATE_FILES = {
    "sweep": "runs8/sweep/clause.jsonl",
    "budget": "runs8/sweep/budget_probe.jsonl",
    "open_probe": "runs8/clause/open_probe.jsonl",
    "r10_vet": "runs8/clause/r10_s0_vet.jsonl",
    "repair_l3": "runs8/repair/l3.json",
    "repair_lean_own": "runs8/repair/open_lean.json",
    "repair_lean_l3": "runs8/repair/open_lean_l3.json",
}


def candidates() -> dict:
    """{id: row}.  A row: id, set ('hunt' = frozen open list, 'open_all' = ALPS OPEN classes), law, key, evidence
    (one item per record that accepted the entry), lean (kernel replays of term models, as recorded by their
    writers; not recompiled here)."""
    ol = open_list()
    oa = json.loads(OPEN_ALL.read_text(encoding="utf-8"))["laws"]
    rows: dict = {}

    def law_of(i):
        return ol[i]["law"] if i in ol else oa[i]

    def add(i, ev, law=None):
        i = _plain_id(i)
        law = law or law_of(i)
        r = rows.setdefault(i, {"id": i, "set": "hunt" if i in ol else "open_all", "law": law,
                                "key": key(law), "evidence": [], "lean": []})
        assert r["key"] == key(law), (i, law, r["law"])
        r["evidence"].append(ev)

    for r in _jl(CANDIDATE_FILES["sweep"]):
        if r.get("accepted") is True:
            add(r["id"], {"file": "sweep", "kind": f"clause:{r.get('kind')}", "clauses": r.get("clauses"),
                          "orientation": r.get("orientation")}, r["law"])
    for r in _jl(CANDIDATE_FILES["budget"]):
        if r.get("accepted") is True:
            add(r["id"], {"file": "budget", "kind": f"clause:{r.get('kind')}", "clauses": r.get("clauses"),
                          "orientation": r.get("orientation")}, r.get("law"))
    for r in _jl(CANDIDATE_FILES["open_probe"]):
        if r.get("accepted") is True:
            add(r["id"], {"file": "open_probe", "kind": f"clause:{r.get('by')}", "clauses": r.get("clauses"),
                          "orientation": r.get("orientation")}, r.get("law"))
    for r in _jl(CANDIDATE_FILES["r10_vet"]):
        ok = isinstance(r.get("check_law"), list) and r["check_law"][0] is True
        if ok:
            add(r["id"], {"file": "r10_vet", "kind": f"clause:{r.get('by')}", "clauses": None,
                          "orientation": None}, r["law"])
    l3 = json.loads((LAB / CANDIDATE_FILES["repair_l3"]).read_text(encoding="utf-8"))
    for r in l3["rows"]:
        add(r["open_id"], {"file": "repair_l3", "kind": "term_model", "by": r.get("by"),
                           "own_target": r.get("own_target"), "before": r.get("before"),
                           "made_for": r.get("made_for")})
    for name in ("repair_lean_own", "repair_lean_l3"):
        d = json.loads((LAB / CANDIDATE_FILES[name]).read_text(encoding="utf-8"))
        for v in d.values():
            i = _plain_id(v["id"])
            if i in rows:
                rows[i]["lean"].append({"file": name, "ok": v.get("ok"), "sha256": v.get("sha256"),
                                        "axioms": v.get("axioms"), "lean_file": v.get("file")})
    return rows


# ----------------------------------------------------------------------------------------------------------------
# 4. Offline record: ALPS frozen labels, ETP order-five tables, instance relations
# ----------------------------------------------------------------------------------------------------------------

def _order5_status() -> dict:
    """ETP order-five numbers -> list of public statuses (record5 = 2026-11-09 snapshot, record6 = Order5 repo
    status snapshot of 2026-11-09; the C3 web check of 2026-11-20 found no newer commit in either source, except the
    ETP paper footnote on 5093 recorded in the web observations)."""
    st = defaultdict(list)
    for n in record5.KNOWN_AUSTIN_10:
        st[n].append("ETP Table 20.1: Austin (known)")
    for n in record5.CANDIDATE_96:
        st[n].append("ETP Table 20.2: finite models trivial, infinite side open in the blueprint")
    for n in record5.UNKNOWN_FINITE_24:
        st[n].append("ETP Table 20.3: finite side unknown")
    for n in record5.TT_NEW_28 + record5.TT_KNOWN_4:
        st[n].append("Trace-Tree v3 (arXiv 2609.05690): certified Austin (abstract-level list held in record5)")
    for n in record5.TT_INFINITE_KNOWN:
        st[n].append("Trace-Tree v3: infinite model certified, finite side open")
    for n in record5.ALPS_RESOLVED:
        st[n].append("ALPS (arXiv 2608.15979): resolved as Austin")
    listed = {**record5.KNOWN_AUSTIN_10, **record5.CANDIDATE_96, **record5.UNKNOWN_FINITE_24}
    for n in listed:
        if n in record6.ORDER5_REPO_IMPOSSIBLE:
            st[n].append("YanbiaoLab/Order5-Austin-Law-Proofs: claimed impossible/trivial (unrefereed)")
        elif n in record6.OPEN_EVERYWHERE_INFINITE:
            st[n].append("YanbiaoLab/Order5-Austin-Law-Proofs: infinite-model certificate pending")
        else:
            st[n].append("YanbiaoLab/Order5-Austin-Law-Proofs: nontrivial infinite model claimed (unrefereed)")
    return dict(st)


def order5_laws() -> dict:
    return {n: t for n, t in {**record5.KNOWN_AUSTIN_10, **record5.CANDIDATE_96,
                              **record5.UNKNOWN_FINITE_24}.items()}


def _variants(law):
    l, r = law
    ml, mr = mirror(l), mirror(r)
    return [(l, r), (r, l), (ml, mr), (mr, ml)]


def _mask(t, pos=1, acc=0):
    """Bit set of the positions (heap numbering, depth <= 4) that hold a product."""
    if isinstance(t, int) or pos >= 32:
        return acc
    acc |= 1 << pos
    acc = _mask(t[0], 2 * pos, acc)
    return _mask(t[1], 2 * pos + 1, acc)


def _match(p, t, s) -> bool:
    stack = [(p, t)]
    while stack:
        p, t = stack.pop()
        if isinstance(p, int):
            b = s.get(p)
            if b is None:
                s[p] = t
            elif b != t:
                return False
        elif isinstance(t, int):
            return False
        else:
            stack.append((p[1], t[1]))
            stack.append((p[0], t[0]))
    return True


class InstanceIndex:
    """Targets indexed by (mask lhs, mask rhs); query: which targets are substitution instances of a pattern law
    (up to side swap and duality of the pattern)."""

    def __init__(self, targets):                  # targets: list of (tag, law)
        self.groups = defaultdict(list)
        for tag, law in targets:
            self.groups[(_mask(law[0]), _mask(law[1]))].append((tag, law, ops(law[0]) + ops(law[1])))

    def instances_of(self, pattern):
        hits = []
        n_p = ops(pattern[0]) + ops(pattern[1])
        for pl, pr in _variants(pattern):
            ml, mr = _mask(pl), _mask(pr)
            for (tl, tr), members in self.groups.items():
                if ml & ~tl or mr & ~tr:
                    continue
                for tag, law, n in members:
                    if n < n_p:
                        continue
                    s = {}
                    if _match(pl, law[0], s) and _match(pr, law[1], s):
                        hits.append(tag)
        return hits


def public_laws():
    """Laws with a public status, as (status_class, source, text).  status_class:
       model     a nontrivial model is public (Austin, or an infinite model claimed)
       finite    a nontrivial finite model is public
       trivial   the law forces x = y
       admiss    every finite model is trivial (ALPS 'admissible'; ETP Tables 20.1 and 20.2)
       satonly   ALPS label SATISFIABLE_ONLY (kept apart: its meaning is not used for implications)"""
    out = []
    alps = json.loads(ALPS.read_text(encoding="utf-8"))["rows"]
    for r in alps:
        s = r["status"]
        if s == "AUSTIN_PROVEN":
            out += [("model", "ALPS AUSTIN_PROVEN", r["law"]), ("admiss", "ALPS AUSTIN_PROVEN", r["law"])]
        elif s == "HAS_FINITE_MODEL":
            out.append(("finite", "ALPS HAS_FINITE_MODEL", r["law"]))
        elif s == "TRIVIAL":
            out.append(("trivial", "ALPS TRIVIAL", r["law"]))
        elif s == "NO_FINITE_MODEL":
            out.append(("admiss", "ALPS NO_FINITE_MODEL", r["law"]))
        elif s == "SATISFIABLE_ONLY":
            out.append(("satonly", "ALPS SATISFIABLE_ONLY", r["law"]))
    st = _order5_status()
    for n, t in order5_laws().items():
        tags = " | ".join(st.get(n, []))
        src = f"ETP order-5 E{n}"
        if n in record5.KNOWN_AUSTIN_10 or n in record5.TT_NEW_28 + record5.TT_KNOWN_4 or n in record5.ALPS_RESOLVED:
            out.append(("model", src + " (Austin: " + tags + ")", t))
        elif n in record5.TT_INFINITE_KNOWN:
            out.append(("model", src + " (infinite model: " + tags + ")", t))
        elif n not in record6.ORDER5_REPO_IMPOSSIBLE and n not in record6.OPEN_EVERYWHERE_INFINITE:
            out.append(("model", src + " (claimed, unrefereed: " + tags + ")", t))
        if n in record6.ORDER5_REPO_IMPOSSIBLE:
            out.append(("trivial", src + " (claimed trivial, unrefereed)", t))
        if n in record5.KNOWN_AUSTIN_10 or n in record5.CANDIDATE_96:
            out.append(("admiss", src + " (ETP Table 20.1/20.2: finite models trivial)", t))
    # dated web observations that carry a status class (runs8/swarm/C3/web/observations.json, field 'status')
    o5 = order5_laws()
    for o in load_observations():
        for c in o.get("status", []):
            for t in o.get("laws", []):
                out.append((c, f"web row {o['row']}: {o['source'][:80]}", t))
            for n in o.get("etp", []):
                if n in o5:
                    out.append((c, f"web row {o['row']} (E{n}): {o['source'][:80]}", o5[n]))
    return out


def offline(cands: dict) -> dict:
    t0 = time.time()
    alps = json.loads(ALPS.read_text(encoding="utf-8"))
    alps_by_key = defaultdict(list)
    for r in alps["rows"]:
        alps_by_key[key(r["law"])].append(r["status"])
    ol = open_list()
    o5 = order5_laws()
    o5st = _order5_status()
    o5_by_key = defaultdict(list)
    for n, t in o5.items():
        o5_by_key[key(t)].append(n)
    ol_by_key = defaultdict(list)
    for e in ol.values():
        ol_by_key[key(e["law"])].append(e["id"])

    pub = public_laws()
    pub_parsed = [(c, s, t, parse_any(t)) for c, s, t in pub]
    # (a) generalisations: candidate is an instance of a public law with a model / a finite model / satonly
    cand_index = InstanceIndex([(cid, parse_any(r["law"])) for cid, r in cands.items()])
    implied = defaultdict(list)
    for c, s, t, law in pub_parsed:
        if c not in ("model", "finite", "satonly"):
            continue
        for cid in cand_index.instances_of(law):
            if key(law) == cands[cid]["key"]:
                continue                                     # same class: a listing, reported by the key match
            implied[cid].append({"relation": "candidate is an instance of", "status": c, "source": s, "law": t})
    # (b) consequences: a public law that is trivial / admissible is an instance of the candidate
    pub_index = InstanceIndex([(k, law) for k, (c, s, t, law) in enumerate(pub_parsed) if c in ("trivial", "admiss")])
    for cid, r in cands.items():
        for k in pub_index.instances_of(parse_any(r["law"])):
            c, s, t, law = pub_parsed[k]
            if key(law) == r["key"]:
                continue
            implied[cid].append({"relation": "instance of the candidate", "status": c, "source": s, "law": t})
    res = {}
    for cid, r in cands.items():
        k = r["key"]
        res[cid] = {
            "alps_labels": sorted(Counter(alps_by_key.get(k, [])).items()),
            "open_list_ids": sorted(ol_by_key.get(k, [])),
            "open_list_status": [ol[i]["status"] for i in sorted(ol_by_key.get(k, []))],
            "order5": [{"E": n, "status": o5st.get(n, [])} for n in sorted(o5_by_key.get(k, []))],
            "implied": implied.get(cid, []),
        }
    print(f"offline: {len(cands)} candidates, {len(pub_parsed)} public-status laws, {time.time() - t0:.1f} s")
    return res


# ----------------------------------------------------------------------------------------------------------------
# 5. The A4 gate for Trace-Tree (verdicts only)
# ----------------------------------------------------------------------------------------------------------------

def run_tt(ids, py=sys.executable, chunk=200):
    """python -m tools.tt_check --ids ... (frozen-open-list ids only).  Returns {id: verdict}."""
    out = {}
    for a in range(0, len(ids), chunk):
        part = ids[a:a + chunk]
        p = subprocess.run([py, "-m", "tools.tt_check", "--ids", ",".join(part)], cwd=LAB, capture_output=True,
                           text=True, timeout=600)
        if p.returncode != 0:
            raise RuntimeError(p.stderr[-2000:])
        for line in p.stdout.splitlines():
            if line.strip().startswith("{"):
                d = json.loads(line)
                out[d["id"]] = d["trace_tree"]
    return out


# ----------------------------------------------------------------------------------------------------------------
# 6. Web observations and verdicts
# ----------------------------------------------------------------------------------------------------------------

OBS = OUT / "web" / "observations.json"


def load_observations():
    """Rows written by the C3 agent while reading public pages (status only).  Each row: row, kind (official,
    arxiv, github, forum, web, tt), source, url, seen (clock window), found (status text), laws (law texts the
    source states a status for), etp (ETP numbers with a stated status), claim (the stated status)."""
    if not OBS.exists():
        return []
    return json.loads(OBS.read_text(encoding="utf-8"))["rows"]


def verdicts():
    cands = json.loads((OUT / "candidates.json").read_text(encoding="utf-8"))["candidates"]
    off = json.loads((OUT / "offline.json").read_text(encoding="utf-8"))["offline"]
    ttf = OUT / "tt_check.json"
    tt = json.loads(ttf.read_text(encoding="utf-8"))["verdicts"] if ttf.exists() else {}
    return decide(cands, off, tt)


def read_law_list(path):
    """A list of laws in any of three formats: JSON (a list of {"id", "law"} or a dict id -> law), JSONL (rows with
    "law" and optionally "id"), or plain text (one law per line, optionally 'id<TAB>law' or 'id: law').
    Returns {id: law_text}."""
    text = Path(path).read_text(encoding="utf-8", errors="replace").strip()
    out = {}
    try:
        d = json.loads(text)
        if isinstance(d, dict):
            d = [{"id": k, "law": v} for k, v in d.items()]
        for i, r in enumerate(d):
            out[str(r.get("id", f"L{i + 1:04d}"))] = r["law"]
        return out
    except (json.JSONDecodeError, TypeError, KeyError, AttributeError):
        pass
    for i, line in enumerate(l for l in text.splitlines() if l.strip()):
        line = line.strip()
        if line.startswith("{"):
            r = json.loads(line)
            out[str(r.get("id", f"L{i + 1:04d}"))] = r["law"]
        elif "\t" in line:
            a, b = line.split("\t", 1)
            out[a.strip()] = b.strip()
        elif re.match(r"^[A-Za-z0-9_:\-]+:\s", line) and line.count("=") == 1:
            a, b = line.split(":", 1)
            out[a.strip()] = b.strip()
        else:
            out[f"L{i + 1:04d}"] = line
    return out


def check_laws(laws: dict):
    """Record verdicts for ANY list of laws (other roles' new hits, a target list): {id: law_text} -> decide()."""
    cands = {}
    for cid, t in laws.items():
        law = parse_any(t)
        cands[cid] = {"id": cid, "law": t, "key": str(class_key(law)), "set": "given", "evidence": [], "lean": []}
    off = offline(cands)
    return decide(cands, off, {})


SETTLED_WORDS = ("Austin (known)", "certified Austin", "infinite model certified", "resolved as Austin",
                 "nontrivial infinite model claimed", "claimed impossible/trivial")


def decide(cands, off, tt):
    """Verdict per entry: LISTED (a public source states a settled status for its class: a model, Austin, trivial,
    or a finite model; unrefereed claims count, as A7 says), IMPLIED (an instance of a law with a public model),
    NAMED AS OPEN (its class appears in a public table only with an open status), or NO PUBLIC RECORD FOUND."""
    obs = load_observations()
    o5 = order5_laws()
    by_key = defaultdict(list)
    for cid, r in cands.items():
        by_key[r["key"]].append(cid)
    web_hits = defaultdict(list)
    for o in obs:
        for t in o.get("laws", []):
            try:
                k = key(t)
            except ValueError:
                continue
            for cid in by_key.get(k, []):
                web_hits[cid].append({"row": o["row"], "source": o["source"], "claim": o.get("claim")})
        for n in o.get("etp", []):
            if n in o5:
                for cid in by_key.get(key(o5[n]), []):
                    web_hits[cid].append({"row": o["row"], "source": o["source"], "claim": o.get("claim"),
                                          "via": f"E{n}"})
    out = {}
    for cid, r in cands.items():
        f = off[cid]
        v_tt = tt.get(cid)
        listed = []
        for h in web_hits.get(cid, []):
            listed.append(f"listed as '{h['claim']}' in {h['source']} (row {h['row']})")
        named_open = []
        for o in f["order5"]:
            settled = [s for s in o["status"] if any(w in s for w in SETTLED_WORDS)]
            if settled:
                listed.append(f"same class as ETP order-five E{o['E']}: " + "; ".join(o["status"]))
            else:
                named_open.append(f"same class as ETP order-five E{o['E']}, listed as open: " + "; ".join(o["status"]))
        implied = [f"{i['relation']} {i['source']} [{i['status']}]: {i['law']}" for i in f["implied"]]
        model_implied = [i for i in f["implied"] if i["status"] == "model" and i["relation"].startswith("candidate")]
        finite_implied = [i for i in f["implied"] if i["status"] == "finite" and i["relation"].startswith("candidate")]
        triv_implied = [i for i in f["implied"] if i["status"] == "trivial" and i["relation"].startswith("instance")]
        adm_implied = [i for i in f["implied"] if i["status"] == "admiss" and i["relation"].startswith("instance")]
        # tools.tt_check: rule (c) of the gate also fires on a plain list of ALPS's hard tier (C3.md, section 4),
        # so its 'settled' cannot be read as a Trace-Tree result for an H entry; the human check decides.
        tt_note = ("tt_check 'settled' (not interpretable for the hard tier: human check required)" if v_tt == "settled"
                   else f"tt_check '{v_tt}'" if v_tt else "tt_check not applicable (id not on the frozen open list): "
                   "human check required")
        if listed:
            verdict = "LISTED"
        elif model_implied:
            verdict = "IMPLIED"
        elif named_open:
            verdict = "NAMED AS OPEN"
        else:
            verdict = "NO PUBLIC RECORD FOUND"
        listed += named_open
        alps = dict(f["alps_labels"])
        official = ("ALPS hard tier (NO_FINITE_MODEL, unresolved at release 2026-08-16)" if "NO_FINITE_MODEL" in alps
                    else "ALPS OPEN (unclassified at release 2026-08-16)" if "OPEN" in alps
                    else f"ALPS labels {alps}" if alps else "not in ALPS's status table")
        lean_ok = any(x.get("ok") is True for x in r["lean"])
        out[cid] = {"id": cid, "law": r["law"], "set": r["set"],
                    "evidence": sorted({e["kind"] for e in r["evidence"]}),
                    "lean_ok_recorded": lean_ok, "official": official, "tt_check": v_tt, "tt_note": tt_note,
                    "listed": listed, "implied": implied,
                    "flags": {"model_implied": len(model_implied), "finite_model_implied": len(finite_implied),
                              "trivial_implied": len(triv_implied), "admissible_implied": len(adm_implied)},
                    "verdict": verdict}
    return out


# ----------------------------------------------------------------------------------------------------------------
# Human checklist strings for a short list
# ----------------------------------------------------------------------------------------------------------------

def search_strings(law_text: str):
    """The strings a human searches for when checking a source by hand: the law and its dual, each with '*' and
    with '◇', in the lab's canonical variable names, plus the class key."""
    law = parse_any(law_text)
    d = canon(mirror(law[0]), mirror(law[1]))
    out = []
    for L in (law, d):
        s = show_law(L)
        out += [s, s.replace("*", " ◇ ")]
    out.append(str(class_key(law)))
    seen, res = set(), []
    for s in out:
        if s not in seen:
            seen.add(s)
            res.append(s)
    return res


# ----------------------------------------------------------------------------------------------------------------
# Self-test
# ----------------------------------------------------------------------------------------------------------------

def selftest():
    base = "x = y*(x*((z*x)*w))"
    k = key(base)
    same = [
        "x = y ◇ (x ◇ ((z ◇ x) ◇ w))",
        "x=y⋄(x⋄((z⋄x)⋄w))",
        "a = b * (a * ((c * a) * d))",
        "y*(x*((z*x)*w)) = x",                                   # side swap
        "x = ((w*(x*z))*x)*y",                                   # dual (mirror image), renamed
        "X = mult(Y, mult(X, mult(mult(Z, X), W)))",             # TPTP prefix
        "x = f(y, f(x, f(f(z, x), w)))",
        r"$x \diamond$ ... ",                                    # (not a law: filtered below)
        r"x = y \diamond (x \diamond ((z \diamond x) \diamond w))",
        r"x \approx y \cdot (x \cdot ((z \cdot x) \cdot w))",
        "x = y(x((zx)w))",                                       # juxtaposition
        "x1 = x2 · (x1 · ((x3 · x1) · x4))",
        "x_1 = x_2 ∘ (x_1 ∘ ((x_3 ∘ x_1) ∘ x_4))",
        "x = y &#9671; (x &#9671; ((z &#9671; x) &#9671; w))",
    ]
    ok = 0
    for s in same:
        try:
            kk = key(s)
        except ValueError:
            assert "..." in s, s
            continue
        assert kk == k, (s, kk, k)
        ok += 1
    different = ["x = y*(x*((z*x)*z))", "x = (y*x)*((z*x)*w)", "x = y*((x*(z*x))*w)"]
    for s in different:
        assert key(s) != k, s
    # left association of unparenthesised chains (Lean: infixl ◇)
    assert key("x = y ◇ x ◇ z") == key("x = (y*x)*z")
    # numbered variables, as in the ETP blueprint's statement of Austin's law
    assert key("(((1 ◇ 1) ◇ 1) ◇ 0) ◇ (((1 ◇ 1) ◇ ((1 ◇ 1) ◇ 1)) ◇ 2) ≃ 0") == \
        key("x = (((y*y)*y)*x)*(((y*y)*((y*y)*y))*z)")
    assert any(e["key"] == key("x = (((y*y)*y)*x)*(((y*y)*((y*y)*y))*z)")
               for e in extract("Austin's law: (((1 ◇ 1) ◇ 1) ◇ 0) ◇ (((1 ◇ 1) ◇ ((1 ◇ 1) ◇ 1)) ◇ 2) ≃ 0, 1965."))
    # extraction from prose, LaTeX, Lean and TPTP
    text = ("Theorem 3. The law x = y ◇ (x ◇ ((z ◇ x) ◇ w)) has an infinite model.\n"
            r"In LaTeX: $x = y \diamond (x \diamond ((z \diamond x) \diamond w))$ holds." "\n"
            "abbrev Equation9 (G : Type _) [Magma G] := ∀ x y z w : G, x = y ◇ (x ◇ ((z ◇ x) ◇ w))\n"
            "fof(e, axiom, ![X,Y,Z,W]: X = mult(Y, mult(X, mult(mult(Z, X), W)))).\n"
            "a wrapped one: x = y * (x * ((z *\n x) * w)) ends here; Equation 5093 and E41179 are mentioned.\n")
    ex = extract(text)
    keys_found = Counter(e["key"] for e in ex)
    assert keys_found[k] >= 1, ex
    for line in text.splitlines()[:4]:
        assert any(e["key"] == k for e in extract(line)), line
    assert any(e["key"] == k for e in extract(text.splitlines()[4] + text.splitlines()[5])), "wrapped"
    assert etp_numbers(text) == [9, 5093, 41179], etp_numbers(text)
    # instance relation
    idx = InstanceIndex([("inst", parse_any("x = y*(x*(((z*z)*x)*w))")), ("no", parse_any("x = y*((x*z)*w)"))])
    assert idx.instances_of(parse_any(base)) == ["inst"], idx.instances_of(parse_any(base))
    idx2 = InstanceIndex([("dual-inst", parse_any("x = ((w*(x*(z*z)))*x)*y"))])
    assert idx2.instances_of(parse_any(base)) == ["dual-inst"]
    # record5 tables parse and are internally consistent (the dual pairs of Table 20.1 share keys)
    o5 = order5_laws()
    assert len(o5) == 130, len(o5)
    nk = len({key(t) for t in o5.values()})
    print(f"selftest: {ok} notations of one law agree; extraction, ETP numbers, instance relation ok; "
          f"130 order-five laws in {nk} classes")


# ----------------------------------------------------------------------------------------------------------------

def _guard(path: str, human: bool):
    """Refuse, before any file is touched, the material A4 closes to agents."""
    low = path.replace("\\", "/").lower()
    if human:
        return
    if any(s in low for s in ("_quarantine", "trace-tree", "trace_tree", "tracetree")):
        sys.exit("refused (INVARIANTS A4): agents never scan the quarantined Trace-Tree material; a human may run "
                 "this with --i-am-the-human")
    if "alps" in low and any(s in low for s in ("/certs", "llm_runs", "/baseline")):
        sys.exit("refused (INVARIANTS A4): ALPS folders certs/, llm_runs/ and baseline/ are closed to agents")
    if "sealed" in low:
        sys.exit("refused (INVARIANTS A4): the lab's sealed data sets are for the human only")


def main(argv=None):
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("selftest")
    p = sub.add_parser("key")
    p.add_argument("laws", nargs="+")
    sub.add_parser("candidates")
    sub.add_parser("offline")
    sub.add_parser("tt")
    p = sub.add_parser("scan")
    p.add_argument("file")
    p.add_argument("--source", required=True)
    p.add_argument("--url", default="")
    p.add_argument("--i-am-the-human", action="store_true")
    sub.add_parser("verdicts")
    p = sub.add_parser("shortlist")
    p.add_argument("ids")
    sub.add_parser("report")
    sub.add_parser("verify-implied")
    sub.add_parser("shortlist-file")
    sub.add_parser("ttrule")
    p = sub.add_parser("check")
    p.add_argument("file")
    p.add_argument("--out", default="")
    sub.add_parser("openlist")
    p = sub.add_parser("scan-dir")
    p.add_argument("root")
    p.add_argument("--i-am-the-human", action="store_true")
    a = ap.parse_args(argv)

    if a.cmd == "selftest":
        selftest()
    elif a.cmd == "key":
        for s in a.laws:
            law = parse_any(s)
            print(json.dumps({"text": s, "canonical": show_law(law), "class_key": str(class_key(law))},
                             ensure_ascii=False))
    elif a.cmd == "candidates":
        c = candidates()
        OUT.mkdir(parents=True, exist_ok=True)
        src = {n: {"path": p_, "sha256": sha_file(LAB / p_)} for n, p_ in CANDIDATE_FILES.items()}
        (OUT / "candidates.json").write_text(json.dumps({"written": now(), "sources": src, "candidates": c},
                                                        indent=1, ensure_ascii=False), encoding="utf-8")
        tally = Counter((r["set"], tuple(sorted({e["kind"] for e in r["evidence"]}))) for r in c.values())
        print(f"{len(c)} candidate entries in {len({r['key'] for r in c.values()})} classes")
        for (s, kinds), n in sorted(tally.items(), key=lambda x: -x[1]):
            print(f"  {n:5d}  {s:8s} {', '.join(kinds)}")
    elif a.cmd == "offline":
        c = json.loads((OUT / "candidates.json").read_text(encoding="utf-8"))["candidates"]
        res = offline(c)
        (OUT / "offline.json").write_text(json.dumps({"written": now(), "alps_sha256": sha_file(ALPS),
                                                      "offline": res}, indent=1, ensure_ascii=False),
                                          encoding="utf-8")
        lab = Counter(tuple(k for k, _ in v["alps_labels"]) for v in res.values())
        print("ALPS labels of the candidate classes:", dict(lab))
        print("candidates in the class of an ETP order-five law:", sum(1 for v in res.values() if v["order5"]))
        rel = Counter((i["relation"], i["status"]) for v in res.values() for i in v["implied"])
        print("instance relations (pairs):", dict(rel))
        print("candidates with any relation:", sum(1 for v in res.values() if v["implied"]))
    elif a.cmd == "tt":
        c = json.loads((OUT / "candidates.json").read_text(encoding="utf-8"))["candidates"]
        ids = sorted(i for i, r in c.items() if r["set"] == "hunt")
        t0 = now()
        v = run_tt(ids)
        (OUT / "tt_check.json").write_text(json.dumps({"started": t0, "finished": now(), "tool": "python -m "
                                                       "tools.tt_check --ids <ids>", "verdicts": v}, indent=1),
                                           encoding="utf-8")
        print(f"tools.tt_check on {len(ids)} frozen-list candidates:", dict(Counter(v.values())))
        print("not applicable (ids outside the frozen open list):", sum(1 for r in c.values() if r["set"] != "hunt"))
    elif a.cmd == "scan":
        _guard(a.file, a.i_am_the_human)
        text = Path(a.file).read_text(encoding="utf-8", errors="replace")
        c = json.loads((OUT / "candidates.json").read_text(encoding="utf-8"))["candidates"]
        by_key = defaultdict(list)
        for cid, r in c.items():
            by_key[r["key"]].append(cid)
        ex = extract(text)
        hits = [{"candidate": cid, "span": e["span"], "key": e["key"]} for e in ex for cid in by_key.get(e["key"], [])]
        nums = etp_numbers(text)
        row = {"scanned": now(), "source": a.source, "url": a.url, "file": a.file, "sha256": sha_file(a.file),
               "laws_read": len(ex), "classes_read": len({e["key"] for e in ex}), "etp_numbers": nums,
               "hits": hits}
        with open(OUT / "scan_hits.jsonl", "a", encoding="utf-8") as f:
            f.write(json.dumps(row, ensure_ascii=False) + "\n")
        print(json.dumps({k: v for k, v in row.items() if k != "etp_numbers"}, ensure_ascii=False))
    elif a.cmd == "verdicts":
        v = verdicts()
        (OUT / "verdicts.json").write_text(json.dumps({"written": now(), "verdicts": v}, indent=1,
                                                      ensure_ascii=False), encoding="utf-8")
        with open(OUT / "verdicts.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["id", "set", "law", "evidence", "lean_ok_recorded", "official", "verdict", "listed",
                        "tt_check", "implied"])
            for cid in sorted(v):
                r = v[cid]
                w.writerow([cid, r["set"], r["law"], ";".join(r["evidence"]), r["lean_ok_recorded"], r["official"],
                            r["verdict"], " || ".join(r["listed"]), r["tt_note"], " || ".join(r["implied"])])
        print("verdicts:", dict(Counter(r["verdict"] for r in v.values())))
        print("verdict x set:", dict(Counter((r["verdict"], r["set"]) for r in v.values())))
        print("verdict x evidence:", dict(Counter((r["verdict"], "term_model" if "term_model" in r["evidence"]
                                                   else "clause") for r in v.values())))
        print("tt_check:", dict(Counter(str(r["tt_check"]) for r in v.values())))
        fl = Counter(k for r in v.values() for k, n in r["flags"].items() if n)
        print("implication flags (candidates):", dict(fl))
        lean = [r for r in v.values() if r["lean_ok_recorded"]]
        print("term models with a recorded kernel replay (ok):", len(lean), dict(Counter(r["verdict"] for r in lean)))
    elif a.cmd == "shortlist":
        c = json.loads((OUT / "candidates.json").read_text(encoding="utf-8"))["candidates"]
        for i in a.ids.split(","):
            r = c[i]
            print(json.dumps({"id": i, "law": r["law"], "search": search_strings(r["law"])}, ensure_ascii=False))
    elif a.cmd == "report":
        report()
    elif a.cmd == "shortlist-file":
        shortlist_file()
    elif a.cmd == "ttrule":
        ttrule()
    elif a.cmd == "check":
        laws = read_law_list(a.file)
        v = check_laws(laws)
        rows = [{"id": cid, "law": r["law"], "verdict": r["verdict"], "official": r["official"],
                 "listed": r["listed"], "implied": [x for x in r["implied"] if "[model]" in x or "[finite]" in x]}
                for cid, r in v.items()]
        if a.out:
            Path(a.out).write_text(json.dumps({"written": now(), "input": a.file, "input_sha256": sha_file(a.file),
                                               "observations_sha256": sha_file(OBS) if OBS.exists() else None,
                                               "rows": rows}, indent=1, ensure_ascii=False), encoding="utf-8")
        for r in rows:
            print(json.dumps(r, ensure_ascii=False))
        print("verdicts:", dict(Counter(r["verdict"] for r in rows)))
    elif a.cmd == "openlist":
        ol = open_list()
        v = check_laws({i: e["law"] for i, e in ol.items()})
        out = {i: {"verdict": r["verdict"], "listed": r["listed"],
                   "implied_model": [x for x in r["implied"] if "[model]" in x and x.startswith("candidate")]}
               for i, r in v.items()}
        (OUT / "openlist_record.json").write_text(json.dumps({"written": now(), "open_list_sha256": OPEN_LIST_SHA,
                                                              "observations_sha256": sha_file(OBS),
                                                              "entries": out}, indent=1, ensure_ascii=False),
                                                  encoding="utf-8")
        tally = Counter((i[0], r["verdict"]) for i, r in out.items())
        print("frozen open list, public-record verdicts by id prefix:", dict(sorted(tally.items())))
        tgt = Counter((i[0], ol[i]["target"], r["verdict"]) for i, r in out.items())
        print("by (prefix, target flag, verdict):", dict(sorted(tgt.items())))
        src = Counter()
        for i, r in out.items():
            if r["verdict"] == "IMPLIED":
                kinds = {("ALPS AUSTIN_PROVEN" if "ALPS AUSTIN_PROVEN" in x else
                          "Order5 repository claim" if "claimed, unrefereed" in x else
                          "web row" if "web row" in x else "ETP order-five Austin") for x in r["implied_model"]}
                src[" + ".join(sorted(kinds))] += 1
        print("IMPLIED frozen-list entries by public source of the general law:", dict(src.most_common()))
    elif a.cmd == "verify-implied":
        ok, bad = verify_implied()
        print(f"IMPLIED cross-check with a second matcher: {ok} (candidate, general law) pairs confirmed, {bad} not")
    elif a.cmd == "scan-dir":
        scan_dir(a.root, a.i_am_the_human)


def _subst(t, s):
    return s.get(t, t) if isinstance(t, int) else (_subst(t[0], s), _subst(t[1], s))


def _match_rec(p, t, s):
    """Second, independent matcher (recursive, returns the substitution or None) for the cross-check."""
    if isinstance(p, int):
        if p in s:
            return s if s[p] == t else None
        s = dict(s)
        s[p] = t
        return s
    if isinstance(t, int):
        return None
    s = _match_rec(p[0], t[0], s)
    return None if s is None else _match_rec(p[1], t[1], s)


def verify_implied():
    """Cross-check of every IMPLIED verdict with a second matcher: rebuild sigma(A) and compare class keys."""
    from protected.phase5.terms5 import dual as dual5
    c = json.loads((OUT / "candidates.json").read_text(encoding="utf-8"))["candidates"]
    off = json.loads((OUT / "offline.json").read_text(encoding="utf-8"))["offline"]
    ok = bad = 0
    for cid, v in off.items():
        L = parse_any(c[cid]["law"])
        for i in v["implied"]:
            if i["status"] != "model" or not i["relation"].startswith("candidate"):
                continue
            A = parse_any(i["law"])
            found = False
            for B in (A, dual5(A)):
                for l, r in ((B[0], B[1]), (B[1], B[0])):
                    for tl, tr in ((L[0], L[1]), (L[1], L[0])):
                        s = _match_rec(l, tl, {})
                        s = None if s is None else _match_rec(r, tr, s)
                        if s is not None and str(class_key(canon(_subst(l, s), _subst(r, s)))) == c[cid]["key"]:
                            found = True
            ok += found
            bad += not found
    return ok, bad


def scan_dir(root: str, human: bool):
    """HUMAN USE for quarantined material (A4): every text file under root -> candidate ids whose class occurs in it.
    Prints file path and candidate ids only (no file content); writes nothing."""
    _guard(root, human)
    c = json.loads((OUT / "candidates.json").read_text(encoding="utf-8"))["candidates"]
    by_key = defaultdict(list)
    for cid, r in c.items():
        by_key[r["key"]].append(cid)
    exts = {".md", ".txt", ".json", ".jsonl", ".csv", ".tsv", ".lean", ".py", ".tex", ".p", ".tptp", ".yaml", ".yml",
            ".html", ".log", ".out"}
    hits_total = Counter()
    for f in sorted(Path(root).rglob("*")):
        if not f.is_file() or f.suffix.lower() not in exts or f.stat().st_size > 50_000_000:
            continue
        text = f.read_text(encoding="utf-8", errors="replace")
        ids = sorted({cid for e in extract(text) for cid in by_key.get(e["key"], [])})
        if ids:
            hits_total.update(ids)
            print(f"{f.relative_to(root)}\t{len(ids)} candidates\t{','.join(ids)}")
    print(f"candidates found in at least one file: {len(hits_total)} of {len(c)}")


def shortlist_file():
    """The short list for the human Trace-Tree check, chosen by a fixed rule (no hand-picked ids): every candidate
    with verdict NO PUBLIC RECORD FOUND that (a) has a kernel replay recorded as ok, or (b) is an ALPS-OPEN clause
    entry, or (c) was vetted in run 10.  Each row carries the strings a human searches for, including the exact ALPS
    texts of the entry's class (a repository that copied ALPS's strings would contain these verbatim)."""
    c = json.loads((OUT / "candidates.json").read_text(encoding="utf-8"))["candidates"]
    vv = json.loads((OUT / "verdicts.json").read_text(encoding="utf-8"))["verdicts"]
    alps = json.loads(ALPS.read_text(encoding="utf-8"))["rows"]
    alps_by_key = defaultdict(list)
    for r in alps:
        alps_by_key[key(r["law"])].append(r["law"].strip())
    rows = []
    for cid in sorted(vv):
        v, r = vv[cid], c[cid]
        if v["verdict"] != "NO PUBLIC RECORD FOUND":
            continue
        why = []
        if v["lean_ok_recorded"]:
            why.append("kernel replay recorded ok")
        if r["set"] == "open_all" and "term_model" not in v["evidence"]:
            why.append("ALPS-OPEN clause entry")
        if any(e["file"] == "r10_vet" for e in r["evidence"]):
            why.append("run-10 vetted")
        if not why:
            continue
        rows.append({"id": cid, "law": r["law"], "set": r["set"], "evidence": v["evidence"], "why": why,
                     "official": v["official"], "tt_check": v["tt_check"],
                     "search": search_strings(r["law"]) + sorted(set(alps_by_key.get(r["key"], [])))})
    (OUT / "shortlist.json").write_text(json.dumps({"written": now(), "rule": shortlist_file.__doc__,
                                                    "rows": rows}, indent=1, ensure_ascii=False), encoding="utf-8")
    with open(OUT / "human_tt_template.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["id", "law_as_on_record", "search_1_law_star", "search_2_law_diamond", "search_3_dual_star",
                    "search_4_dual_diamond", "alps_texts_of_class", "FOUND_IN_FILE (relative path, or none)",
                    "FILE_KIND (results / input list / other)", "WORDING_NEXT_TO_THE_LAW (status words only)",
                    "COMMIT_OR_DATE", "VERDICT (settled / listed as input only / not found)", "CHECKED_BY", "CHECKED_ON"])
        for x in rows:
            s = x["search"]                     # [law *, law ◇, dual *, dual ◇, class key, ALPS texts...]
            law_forms = s[:4]
            alps_texts = [t for t in s[4:] if "◇" in t and t not in law_forms]
            w.writerow([x["id"], x["law"]] + (law_forms + [""] * 4)[:4] + [" || ".join(alps_texts)] + [""] * 7)
    print(f"short list: {len(rows)} entries", dict(Counter(" + ".join(x["why"]) for x in rows)))


def ttrule():
    """Would rule (c) of tools/tt_check.py fire on a plain list of these laws?  Computed from lab files only
    (record5 and the ALPS extract); the quarantined index is never read.  Rule (c): a file whose law texts contain
    >= 14 of the 16 classes of Trace-Tree's 32 certified laws and < 62 of the 65 order-five classes."""
    listed = order5_laws()
    calib = {key(listed[n]) for n in record5.TT_NEW_28 + record5.TT_KNOWN_4}
    all65 = {key(t) for t in listed.values()}
    rows = json.loads(ALPS.read_text(encoding="utf-8"))["rows"]
    by = defaultdict(set)
    for r in rows:
        by[r["status"]].add(key(r["law"]))
    hk = {key(e["law"]) for i, e in open_list().items() if i.startswith("H")}
    lists = [("ALPS NO_FINITE_MODEL", by["NO_FINITE_MODEL"]), ("frozen-list H entries", hk),
             ("whole ALPS table", set().union(*by.values()))]
    print("| law list | calibration classes (of 16) | order-five classes (of 65) | rule (c) fires on a plain list |")
    print("|---|---|---|---|")
    for name, S in lists:
        a, b = len(S & calib), len(S & all65)
        print(f"| {name} | {a} | {b} | {'yes' if a >= 14 and b < 62 else 'no'} |")
    pub = Counter(c for c, s, t in public_laws())
    print("public-status laws by class (instance relation):", dict(pub))


def report():
    """Markdown tables for C3.md, computed from the stored files only."""
    c = json.loads((OUT / "candidates.json").read_text(encoding="utf-8"))
    off = json.loads((OUT / "offline.json").read_text(encoding="utf-8"))["offline"]
    v = json.loads((OUT / "verdicts.json").read_text(encoding="utf-8"))
    vv = v["verdicts"]
    cc = c["candidates"]
    print(f"candidates.json written {c['written']}; verdicts.json written {v['written']}")
    print("\n| set | evidence | entries | LISTED | IMPLIED | NO PUBLIC RECORD FOUND |\n|---|---|---|---|---|---|")
    groups = defaultdict(list)
    for cid, r in vv.items():
        ev = "term model" if "term_model" in r["evidence"] else "clause program"
        groups[(r["set"], ev)].append(r["verdict"])
    for (s, ev), vs in sorted(groups.items()):
        n = Counter(vs)
        print(f"| {s} | {ev} | {len(vs)} | {n['LISTED']} | {n['IMPLIED']} | {n['NO PUBLIC RECORD FOUND']} |")
    n = Counter(r["verdict"] for r in vv.values())
    print(f"| all | all | {len(vv)} | {n['LISTED']} | {n['IMPLIED']} | {n['NO PUBLIC RECORD FOUND']} |")
    print("\nLISTED entries\n\n| id | law | evidence | same class as | public status |\n|---|---|---|---|---|")
    for cid in sorted(vv):
        r = vv[cid]
        if r["verdict"] == "LISTED":
            es = ", ".join(f"E{o['E']}" for o in off[cid]["order5"])
            st = sorted({s for o in off[cid]["order5"] for s in o["status"]})
            web = [x for x in r["listed"] if x.startswith("listed as")]
            print(f"| {cid} | `{r['law']}` | {', '.join(r['evidence'])} | {es or '-'} | "
                  f"{'; '.join(st + web)} |")
    print("\nIMPLIED entries by the public source of the general law (an entry may have several)\n")
    src = Counter()
    for cid, r in vv.items():
        if r["verdict"] != "IMPLIED":
            continue
        kinds = set()
        for i in off[cid]["implied"]:
            if i["status"] != "model" or not i["relation"].startswith("candidate"):
                continue
            s = i["source"]
            kinds.add("ALPS AUSTIN_PROVEN" if s.startswith("ALPS") else
                      "Order5 repository claim (unrefereed)" if "claimed, unrefereed" in s else
                      "ETP order-five Austin (Table 20.1, Trace-Tree v3 certified, or ALPS-resolved)")
        src[" + ".join(sorted(kinds))] += 1
    print("| public source(s) of the general law | entries |\n|---|---|")
    for k, m in src.most_common():
        print(f"| {k} | {m} |")
    pats = Counter()
    for cid, r in vv.items():
        if r["verdict"] == "IMPLIED":
            for i in off[cid]["implied"]:
                if i["status"] == "model" and i["relation"].startswith("candidate"):
                    pats[(i["source"].split(" (")[0], i["law"])] += 1
    print(f"\ndistinct general laws used: {len(pats)}; the ten most used:\n\n| general law | source | entries |\n|---|---|---|")
    for (s, t), m in pats.most_common(10):
        print(f"| `{t.strip()}` | {s} | {m} |")
    print("\nTerm models with a kernel replay recorded as ok (not recompiled by C3)\n")
    print("| id | set | law | Lean file | sha256 (prefix) | verdict | detail |\n|---|---|---|---|---|---|---|")
    for cid in sorted(vv):
        r = vv[cid]
        if not r["lean_ok_recorded"]:
            continue
        L = [x for x in cc[cid]["lean"] if x.get("ok") is True][0]
        det = r["listed"][0] if r["listed"] else (r["implied"][0][:90] if r["verdict"] == "IMPLIED" else r["official"])
        print(f"| {cid} | {r['set']} | `{r['law']}` | {L['lean_file']} | {str(L['sha256'])[:16]} | {r['verdict']} | {det} |")
    print("\nALPS-OPEN clause candidates (open_probe and run 10)\n")
    print("| id | law | evidence | verdict | detail |\n|---|---|---|---|---|")
    for cid in sorted(vv):
        r = vv[cid]
        if r["set"] == "open_all" and "term_model" not in r["evidence"]:
            det = r["implied"][0][:100] if r["verdict"] == "IMPLIED" else r["official"]
            print(f"| {cid} | `{r['law']}` | {', '.join(r['evidence'])} | {r['verdict']} | {det} |")
    obs = json.loads(OBS.read_text(encoding="utf-8"))
    print(f"\nWeb observations: {len(obs['rows'])} rows; by kind {dict(Counter(o['kind'] for o in obs['rows']))}; "
          f"windows {obs['windows']}\n")
    print("| row | kind | source | seen | status found |\n|---|---|---|---|---|")
    for o in obs["rows"]:
        w = obs["windows"][o["seen"]]
        print(f"| {o['row']} | {o['kind']} | {o['source']} ({o['url']}) | {w[0][11:]}-{w[1][11:]} | "
              f"{o['found']} |")
    print("\nRun-10 vetted entries\n")
    r10 = [cid for cid, r in cc.items() if any(e["file"] == "r10_vet" for e in r["evidence"])]
    print("| id | law | by | verdict | tt_check |\n|---|---|---|---|---|")
    for cid in sorted(r10):
        r = vv[cid]
        by = ", ".join(e["kind"] for e in cc[cid]["evidence"] if e["file"] == "r10_vet")
        print(f"| {cid} | `{r['law']}` | {by} | {r['verdict']} | {r['tt_check']} |")


if __name__ == "__main__":
    main()

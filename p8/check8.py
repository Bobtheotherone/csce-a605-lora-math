"""Phase 8: mechanical checks of the invariants that can be checked from files (handoff/INVARIANTS.md Part A), in the
style of tools/check_invariants.py.  Run from lab/ with the usual PYTHONPATH:

  python -m p8.check8                       every check; writes runs8/agents/firewall-audit/CHECKS.txt and CHECKS.json
  python -m p8.check8 --only 1,5,7          a subset
  python -m p8.check8 --tag early           writes CHECKS_early.txt / CHECKS_early.json instead
  python -m p8.check8 --max-seconds 80      wall-time budget of the file scans (a later run resumes from scan_cache.json)

  1  frozen open list: sha256 of research/hunt_open_list.json == p8.common.OPEN_LIST_SHA                      (A6)
  2  training-data firewall: no law of runs8/data/proof_rows.json, runs8/data/step_rows*.json or of a JSON rows file
     under runs8/agents/*/ has a class key in p8.common.firewall_keys()                             (A1, A3, David's I7)
     2b: no equation at all (law, known line, target) of the trainer's input step_rows*.json is in a firewall class;
     2e (WARN): lemmas of the proof corpus proof_rows.json in a firewall class (read by no model; integration 2026-11-16)
  3  the same for the development set runs8/sets/dev.json                                                     (A1)
  4  answer-file quarantine, static: no Python file under p8/ names a quarantined or answer path, or reads an ALPS
     answer field as a dictionary key, except tools/tt_check.py, tools/alps_extract.py, p8/alps_extract8.py    (A4)
  5  provenance: every run directory under runs8/arms/ has prov.json with prompt id and hash, model, adapter
     sha256, seed and sampling settings, and its raw proposals texts_r<k>.json are older than the leg outputs   (A5)
  6  leak scan: no text output under runs8/agents/*/ contains a law whose class key is a firewall key, or an
     order-five equation number other than the ten public Austin laws                                         (A1, A4)
  7  git: no commit after the base commit (ee9f302), nothing staged                                           (hour rule 5)
Lines are PASS, FAIL, WARN (listed for a human look, not a breach), SKIP (could not run) or PART (a scan did not finish
inside the time budget, nothing found so far).  Exit status 0 iff there is no FAIL and no PART.

Takeover changes (2026-11-16, agent run-readiness):
  - a post-pass (categorize) over the files that have a hit counts DISTINCT firewall classes by kind: in the frozen open
    list (targets) or another firewall class (listed order-five laws, ALPS ladder units: known-answer laws), at the LAW
    level (the subject of a work item: a 'law'/'laws' field, a 'Law: ' prompt line, the law axiom of a TPTP problem)
    and at the EQUATION level (lemmas, derived equations).  Keys stay in memory; only counts and file names are written.
  - check 6 is split: 6a (law level) FAILs; 6d (equation level only) WARNs.  2b keeps FAIL (the lab's rule says the
    firewall classes must never appear in training data) with the kinds spelled out for the integrator.
  - check 4: 'external' means a string pointing into external/ or ALPS/, not a sentence mentioning ALPS; a membership
    test of the ambiguous key 'cert' is a soft read; a bare 'certs'/'baseline'/'llm_runs' fails only when joined to a
    path into external/ or ALPS/ (one-step data flow); quarantined repository names in sentences or URLs are listed for
    a human look (they are not local access; whether a web page was read is a question for that agent's review).

Firewall hygiene of this script itself: the frozen list and the listed order-five laws are loaded only through
p8.common.firewall_keys() and record5.all_order5_listed(), and only their class keys / equation numbers are held, for
comparison.  The script never prints or stores a law text or an equation number: reports name files, counts and
locations (line or row numbers).  It reads none of runs8/sweep, runs8/sets/targets.json, runs8/alps_status.json,
runs7*, external/ or the hunt data.

The six order-five laws of lab/proofs/phase6/ (settled by the lab, their Lean proofs are this hour's templates) are
firewall classes too; hits on them are counted apart ("template classes") and fail only with --strict-templates.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import ParseError, canon, order, parse_law
from p8 import common as K

LAB = K.LAB
OUT_DIR = LAB / "runs8" / "agents" / "firewall-audit"
BASE_COMMIT = "ee9f302"
SCANNER_VERSION = 3
MAX_WHERE = 8                      # locations kept per file and category

# ---------------------------------------------------------------------------------------------------------------
# the firewall, as keys


class Firewall:
    def __init__(self, keys=None, listed=None, ten=None, template_numbers=None, open_keys=None, ka10_keys=None,
                 rows_keys=None):
        """With no argument: the lab's firewall.  With arguments: a synthetic one (tests).
        open_keys (takeover 2026-11-16): the class keys of the frozen open list, a subset of keys; the other firewall
        keys are listed order-five laws or ALPS ladder units (known-answer laws).  Used only to COUNT hits by kind."""
        if keys is None:
            keys = K.firewall_keys()
            open_keys = {K.key(parse_law(e["law"])) for e in K.open_list()["entries"]}
            ka10_keys = {K.key(parse_law(s)) for s in record5.KNOWN_AUSTIN_10.values()}
            rows_keys = clause_rows_keys()
            listed = {int(n): K.key(parse_law(s)) for n, s in record5.all_order5_listed().items()}
            ten = {int(n) for n in record5.KNOWN_AUSTIN_10}
            template_numbers = set()
            for p in (LAB / "proofs" / "phase6").glob("*"):
                for m in re.finditer(r"\d{3,6}", p.name):
                    if int(m.group()) in listed:
                        template_numbers.add(int(m.group()))
        self.open_keys = set(open_keys or ())
        # the ten public Austin laws (non-target data the agents may use): if some of their classes are firewall keys
        # (entries of the frozen open list), hits on them are counted apart as kind 'ka10'
        self.ka10_keys = set(ka10_keys or ())
        # the classes of the handoff's certified clause rows (data the agents were told is non-target) that are
        # firewall classes anyway (INVARIANTS B2: ALPS hard-tier laws the lab's symbolic generator settled): kind 'rows'
        self.rows_keys = set(rows_keys or ())
        self.collect = None                    # post-pass only: {category: set of class keys}; never printed
        self.contexts = False                  # post-pass only: also treat 'Law: ...' lines and fof(law,axiom,...) as laws
        self._decl = False
        self.keys = set(keys)
        self.listed = dict(listed or {})                                   # equation number -> class key
        self.ten = set(ten or ())
        self.tpl_keys = {self.listed[n] for n in (template_numbers or ()) if n in self.listed}
        self.tpl_nums = {n for n, k in self.listed.items() if k in self.tpl_keys}
        self.shapes = set()                                                # (ops on smaller side, ops on larger side)
        for k in self.keys:
            law = parse_law(k)
            self.shapes.add(tuple(sorted((order(law[0]), order(law[1])))))
        h = hashlib.sha256()
        for k in sorted(self.keys):
            h.update(k.encode() + b"\n")
        h.update(repr((sorted(self.listed.items()), sorted(self.ten), sorted(self.tpl_nums))).encode())
        self.sig = h.hexdigest()[:16]
        self._seen = {}

    def classify_key(self, k):
        """'fw' (firewall class), 'tpl' (template class of lab/proofs/phase6) or None."""
        c = "tpl" if k in self.tpl_keys else ("fw" if k in self.keys else None)
        if c and self.collect is not None:
            kind = "tpl" if c == "tpl" else "ka10" if k in self.ka10_keys else "rows" if k in self.rows_keys else \
                "open" if k in self.open_keys else "other"
            self.collect.setdefault(("law_" if self._decl else "eq_") + kind, set()).add(k)
        return c

    def classify_text(self, s):
        """a string that is exactly one law in the lab's notation, or None if it does not parse"""
        try:
            return self.classify_key(K.key(parse_law(s)))
        except (ParseError, ValueError, IndexError, RecursionError):
            return None

    def classify_eq(self, lhs, rhs):
        """lhs, rhs: terms with variables as strings (see equations())"""
        c = self._seen.get((lhs, rhs), 0)
        if c != 0:
            return c
        a, b = _ops(lhs), _ops(rhs)
        if ((a, b) if a <= b else (b, a)) not in self.shapes:
            c = None
        else:
            env = {}
            c = self.classify_key(K.key(canon(_to_int(lhs, env), _to_int(rhs, env))))
        if len(self._seen) > 400000:
            self._seen.clear()
        self._seen[(lhs, rhs)] = c
        return c


def _ops(t):
    return 0 if isinstance(t, str) else 1 + _ops(t[0]) + _ops(t[1])


def _to_int(t, env):
    if isinstance(t, str):
        v = env.get(t)
        if v is None:
            v = env[t] = len(env)
        return v
    return (_to_int(t[0], env), _to_int(t[1], env))


# ---------------------------------------------------------------------------------------------------------------
# equations in free text: infix (x = (y*x)*z, with *, ◇ or ⋄) and prefix (X = m(m(Y,X),Z), any binary symbol)

_RUN = re.compile(r"[A-Za-z0-9_*◇⋄(), \t=≃]+")
_SPLIT = re.compile(r"[=≃]")
_TOK = re.compile(r"[A-Za-z_][A-Za-z0-9_]*|[*◇⋄(),]")
_OPS = ("*", "◇", "⋄")
_PUNCT = ("*", "◇", "⋄", "(", ")", ",")
_SIDE = 400                                                                # characters of each side that are looked at


def _atom(toks, i):
    n = len(toks)
    if i >= n:
        return None
    t = toks[i]
    if t == "(":
        r = _expr(toks, i + 1)
        if r is None or r[1] >= n or toks[r[1]] != ")":
            return None
        return r[0], r[1] + 1
    if t in _PUNCT:
        return None
    if i + 1 < n and toks[i + 1] == "(":                                   # f(a, b): any binary symbol is the product
        r = _expr(toks, i + 2)
        if r is not None and r[1] < n and toks[r[1]] == ",":
            r2 = _expr(toks, r[1] + 1)
            if r2 is not None and r2[1] < n and toks[r2[1]] == ")":
                return (r[0], r2[0]), r2[1] + 1
    return t, i + 1


def _expr(toks, i):
    """longest product chain that starts at token i: (term, next index) or None"""
    r = _atom(toks, i)
    if r is None:
        return None
    t, i = r
    n = len(toks)
    while i + 1 < n and toks[i] in _OPS:
        r = _atom(toks, i + 1)
        if r is None:
            break
        t, i = (t, r[0]), r[1]
    return t, i


def _tail_start(toks):
    """start index of the longest product chain that ends at the end of toks, or None"""
    i, start = len(toks), None
    while i > 0:
        t = toks[i - 1]
        if t == ")":
            depth, j = 0, i - 1
            while j >= 0:
                if toks[j] == ")":
                    depth += 1
                elif toks[j] == "(":
                    depth -= 1
                    if depth == 0:
                        break
                j -= 1
            if j < 0:
                break
            if j >= 1 and toks[j - 1] not in _PUNCT:                       # identifier before "(": application?
                d = 0
                for q in range(j + 1, i - 1):
                    if toks[q] == "(":
                        d += 1
                    elif toks[q] == ")":
                        d -= 1
                    elif toks[q] == "," and d == 0:
                        j -= 1
                        break
            a = j
        elif t in _PUNCT:
            break
        else:
            a = i - 1
        start = a
        if a >= 1 and toks[a - 1] in _OPS:
            i = a - 1
        else:
            break
    return start


def equations(text):
    """Yields (lhs, rhs) for every '=' or '≃' in the text that has a magma term on both sides: the longest term that
    ends at the sign and the longest that starts after it.  Variables are identifier strings, products 2-tuples.
    '==', '!=', ':=', '<=', '>=', '=>' are not equations ('!', ':', '<', '>' end a run; an empty side is dropped)."""
    if "=" not in text and "≃" not in text:
        return
    for m in _RUN.finditer(text):
        s = m.group()
        if "=" not in s and "≃" not in s:
            continue
        parts = _SPLIT.split(s)
        for a, b in zip(parts, parts[1:]):
            lt, rt = _TOK.findall(a[-_SIDE:]), _TOK.findall(b[:_SIDE])
            if not lt or not rt:
                continue
            st = _tail_start(lt)
            if st is None:
                continue
            lhs = None
            for s0 in range(st, min(st + 6, len(lt))):
                r = _expr(lt, s0)
                if r is not None and r[1] == len(lt):
                    lhs = r[0]
                    break
            if lhs is None:
                continue
            r = _expr(rt, 0)
            if r is not None:
                yield lhs, r[0]


_ENUM_WIDE = re.compile(r"(?<![A-Za-z0-9])(?:E|Eq|eq|EQ|Equation|equation|Law|law)[ _#]?(\d{4,6})(?![A-Za-z0-9])")
_ENUM_E = re.compile(r"(?<![A-Za-z0-9_])E(\d{4,6})(?![A-Za-z0-9_])")
_UESC = re.compile(r"\\u([0-9a-fA-F]{4})")


# ---------------------------------------------------------------------------------------------------------------
# one file -> counts and locations (never a law, never a number)

def _new_result():
    return {"mode": "", "decl": 0, "eqs": 0,
            "decl_fw": {"n": 0, "where": []}, "decl_tpl": {"n": 0, "where": []},
            "fw": {"n": 0, "where": []}, "tpl": {"n": 0, "where": []},
            "e_listed": {"n": 0, "where": []}, "e_tpl": {"n": 0, "where": []}, "e_other": {"n": 0, "where": []}}


def _hit(res, cat, loc):
    res[cat]["n"] += 1
    if len(res[cat]["where"]) < MAX_WHERE and loc not in res[cat]["where"]:
        res[cat]["where"].append(loc)


_LAWLINE = re.compile(r"(?:^|\n)\s*Law:\s*([^\n]+)")
_FOFLAW = re.compile(r"fof\(\s*law\s*,\s*axiom\s*,")


def _declared(s, loc, fw, res):
    c = None
    fw._decl = True
    try:
        c = fw.classify_key(K.key(parse_law(s)))
        res["decl"] += 1
    except (ParseError, ValueError, IndexError, RecursionError):
        pass
    finally:
        fw._decl = False
    if c:
        _hit(res, "decl_" + c, loc)


def scan_string(s, loc, fw, res, declared=False):
    if declared:
        _declared(s, loc, fw, res)
    if fw.contexts:                     # post-pass (takeover): the subject law of a prompt or of a TPTP problem
        for m in _LAWLINE.finditer(s):
            _declared(m.group(1).strip(), loc, fw, res)
        for m in _FOFLAW.finditer(s):
            eqs = list(equations(s[m.end():m.end() + 2 * _SIDE]))
            if not eqs:
                continue
            lhs, rhs = eqs[0]
            try:
                env = {}
                k = K.key(canon(_to_int(lhs, env), _to_int(rhs, env)))
            except RecursionError:
                continue
            fw._decl = True
            try:
                c = fw.classify_key(k)
            finally:
                fw._decl = False
            res["decl"] += 1
            if c:
                _hit(res, "decl_" + c, loc)
    for lhs, rhs in equations(s):
        res["eqs"] += 1
        c = fw.classify_eq(lhs, rhs)
        if c:
            _hit(res, c, loc)
    if "E" in s or "q" in s or "aw" in s:
        for m in _ENUM_WIDE.finditer(s):                                   # E5833, Eq 5833, Equation5833, law 5833
            n = int(m.group(1))
            if n in fw.ten:
                continue
            if n in fw.tpl_nums:
                _hit(res, "e_tpl", loc)
            elif n in fw.listed:
                _hit(res, "e_listed", loc)
        for m in _ENUM_E.finditer(s):                                      # any other E<digits> of order five or more
            n = int(m.group(1))
            if n > 4694 and n not in fw.ten and n not in fw.listed:        # laws of order at most four end at E4694
                _hit(res, "e_other", loc)


def _walk(x, loc, fw, res, under=None):
    """under: 'law' / 'laws' when x is the value of such a key (or sits inside a 'laws' container): a declared law"""
    if isinstance(x, str):
        scan_string(x, loc, fw, res, declared=under is not None)
    elif isinstance(x, dict):
        for k, v in x.items():
            if isinstance(k, str):
                scan_string(k, loc, fw, res, declared=under == "laws")
            if fw.contexts and under == "laws" and not isinstance(v, str):
                # post-pass (takeover): a record inside a 'laws' container ({"laws": [{"id", "lemmas": [...]}]}) is
                # decided by its own keys, so its lemmas are equations, not declared laws (lawgen's retime_unres.json)
                nxt = k if k in ("law", "laws") else None
            else:
                nxt = "laws" if under == "laws" else (k if k in ("law", "laws") else None)
            _walk(v, loc, fw, res, nxt)
    elif isinstance(x, list):
        for v in x:
            _walk(v, loc, fw, res, under)


def decode(raw: bytes):
    """text of a file, or None if it looks binary"""
    if raw[:2] in (b"\xff\xfe", b"\xfe\xff"):
        return raw.decode("utf-16", errors="replace")
    if raw[:3] == b"\xef\xbb\xbf":
        raw = raw[3:]
    if b"\0" in raw[:8192]:
        return None
    return raw.decode("utf-8", errors="replace")


def scan_file(path: Path, fw) -> dict:
    res = _new_result()
    text = decode(path.read_bytes())
    if text is None:
        res["mode"] = "binary"
        return res
    suf = path.suffix.lower()
    if suf == ".json":
        try:
            doc = json.loads(text)
        except ValueError:
            doc = None
        if doc is not None:
            res["mode"] = "json"
            if isinstance(doc, list):
                for i, v in enumerate(doc):
                    _walk(v, f"row {i}", fw, res)
            elif isinstance(doc, dict):
                for i, (k, v) in enumerate(doc.items()):
                    if isinstance(k, str):
                        scan_string(k, f"entry {i}", fw, res)
                    _walk(v, f"entry {i}", fw, res, k if k in ("law", "laws") else None)
            else:
                _walk(doc, "value", fw, res)
            return res
    if suf == ".jsonl":
        res["mode"] = "jsonl"
        for i, line in enumerate(text.splitlines(), 1):
            if not line.strip():
                continue
            try:
                _walk(json.loads(line), f"line {i}", fw, res)
            except ValueError:
                scan_string(_UESC.sub(lambda m: chr(int(m.group(1), 16)), line), f"line {i}", fw, res)
        return res
    res["mode"] = "text"
    for i, line in enumerate(text.splitlines(), 1):
        if "\\u" in line:
            line = _UESC.sub(lambda m: chr(int(m.group(1), 16)), line)
        scan_string(line, f"line {i}", fw, res)
    return res


class Scanner:
    """scan_file with a cache keyed on (path, size, mtime) and a wall-time budget"""

    def __init__(self, fw, cache_file: Path, max_seconds: float):
        self.fw, self.cache_file, self.deadline = fw, cache_file, time.time() + max_seconds
        self.cache = {}
        if cache_file.exists():
            try:
                d = json.loads(cache_file.read_text(encoding="utf-8"))
                if d.get("version") == SCANNER_VERSION and d.get("sig") == fw.sig:
                    self.cache = d["files"]
            except (ValueError, KeyError):
                pass
        self.fresh = 0

    def scan(self, paths):
        """-> ({rel: result}, [rel not scanned: budget], [rel unreadable])"""
        out, left, bad = {}, [], []
        items = []
        for p in paths:
            try:
                st = p.stat()
                items.append((st.st_size, p, st))
            except OSError:
                bad.append(rel(p))
        for size, p, st in sorted(items, key=lambda x: (x[0], str(x[1]))):
            r = rel(p)
            c = self.cache.get(r)
            if c and c["size"] == size and c["mtime_ns"] == st.st_mtime_ns:
                out[r] = c["res"]
                continue
            if time.time() > self.deadline:
                left.append(r)
                continue
            try:
                res = scan_file(p, self.fw)
            except OSError:
                bad.append(r)
                continue
            self.cache[r] = {"size": size, "mtime_ns": st.st_mtime_ns, "res": res}
            self.fresh += 1
            out[r] = res
        return out, left, bad

    def save(self):
        self.cache_file.parent.mkdir(parents=True, exist_ok=True)
        tmp = self.cache_file.with_suffix(".tmp")
        tmp.write_text(json.dumps({"version": SCANNER_VERSION, "sig": self.fw.sig, "files": self.cache}), encoding="utf-8")
        tmp.replace(self.cache_file)


KINDS = ("law_open", "law_other", "law_rows", "law_tpl", "law_ka10", "eq_open", "eq_other", "eq_rows", "eq_tpl", "eq_ka10")


def clause_rows_keys() -> set:
    """class keys of the laws in handoff/data/clause_rows.json and clause_rows_patch.json (non-target data by the
    takeover rules; some of their classes are in the frozen open list).  Keys only, for counting."""
    out = set()

    def walk(o):
        if isinstance(o, dict):
            for k, v in o.items():
                if k == "law" and isinstance(v, str):
                    try:
                        out.add(K.key(parse_law(v)))
                    except (ParseError, ValueError, IndexError, RecursionError):
                        pass
                else:
                    walk(v)
        elif isinstance(o, list):
            for v in o:
                walk(v)
    for name in ("clause_rows.json", "clause_rows_patch.json"):
        f = LAB.parent / "handoff" / "data" / name
        if f.exists():
            walk(json.loads(f.read_text(encoding="utf-8")))
    return out


def categorize(paths, fw, deadline):
    """Takeover post-pass over files that already have a hit.  Per file: the number of DISTINCT firewall classes by
    kind: 'open' = a class of the frozen open list (a target), 'other' = another firewall class (a listed order-five
    law or an ALPS ladder unit: known-answer laws), 'tpl' = a template class of lab/proofs/phase6; at the LAW level
    (the subject of a work item: a 'law'/'laws' field, a 'Law: ' prompt line, the law axiom fof(law,axiom,...) of a
    TPTP problem) and at the EQUATION level (any equation, lemmas included).  The keys stay in memory; only counts
    leave this function.  Returns ({rel: counts}, {kind: number of distinct classes over all files}, [not done])."""
    out, union, left = {}, {k: set() for k in KINDS}, []
    for p in paths:
        r = rel(p)
        if time.time() > deadline:
            left.append(r)
            continue
        fw._seen.clear()
        fw.collect, fw.contexts = {}, True
        try:
            res = scan_file(Path(p), fw)
        except OSError:
            left.append(r)
            continue
        finally:
            col, fw.collect, fw.contexts = fw.collect, None, False
        out[r] = {k: len(col.get(k, ())) for k in KINDS}
        out[r]["law_where"] = (res["decl_fw"]["where"] + res["decl_tpl"]["where"])[:3]
        for k in KINDS:
            union[k] |= col.get(k, set())
    fw._seen.clear()
    return out, {k: len(v) for k, v in union.items()}, left


def _cat_files(cat, kinds, limit=12):
    fs = [f"{f} ({', '.join(f'{k} {c[k]}' for k in kinds if c[k])}{'; ' + ', '.join(c['law_where']) if c.get('law_where') else ''})"
          for f, c in sorted(cat.items()) if any(c[k] for k in kinds)]
    return fs[:limit] + ([f"... and {len(fs) - limit} more files"] if len(fs) > limit else [])


def rel(p: Path) -> str:
    try:
        return Path(p).resolve().relative_to(LAB).as_posix()
    except ValueError:
        return Path(p).as_posix()


def _sum(results, cat):
    return sum(r[cat]["n"] for r in results.values())


def _files(results, cat, limit=12):
    fs = [f"{f} ({r[cat]['n']}: {', '.join(r[cat]['where'][:3])})" for f, r in sorted(results.items()) if r[cat]["n"]]
    return fs[:limit] + ([f"... and {len(fs) - limit} more files"] if len(fs) > limit else [])


# ---------------------------------------------------------------------------------------------------------------
# check 4: static scan of Python sources

ANSWER_KEYS = ("model_witness", "witness", "cert", "cert_id", "baseline_resolution", "gold")
AMBIGUOUS_KEYS = ("cert",)        # the lab's own tables use "cert" (tools/check_invariants.py makes the same exception)
_QUAR = re.compile(r"_quarantine_trace_tree|trace-tree-magmas|trace_tree_index|Order5-Austin-Law-Proofs|llm_runs"
                   r"|ALPS[\\/]+(?:certs|baseline)(?![A-Za-z0-9_])", re.I)
_COMPONENTS = ("certs", "baseline", "llm_runs")
EXEMPT_PY = {"tools/tt_check.py", "tools/alps_extract.py", "p8/alps_extract8.py"}
SELF_PY = re.compile(r"^(p8/check8\.py|tests8/test_firewall_audit[^/]*\.py)$")   # they name the marks to look for them


def scan_py(src: str) -> dict:
    """-> {'paths': [(line, mark)], 'reads': [(line, key)], 'soft_reads': [...], 'writes': [...], 'external': bool}"""
    out = {"paths": [], "reads": [], "soft_reads": [], "writes": [], "external": False, "syntax_error": None,
           "web": [], "soft_paths": [], "mentions": False}
    try:
        tree = ast.parse(src)
    except (SyntaxError, ValueError, RecursionError) as e:
        out["syntax_error"] = type(e).__name__
        for i, line in enumerate(src.splitlines(), 1):                     # fallback: raw lines, comments included
            m = _QUAR.search(line)
            if m:
                out["paths"].append((i, m.group(0)))
            for k in ANSWER_KEYS:
                if re.search(r"""[\[(]\s*["']%s["']\s*[\]),]""" % k, line):
                    out["soft_reads" if k in AMBIGUOUS_KEYS else "reads"].append((i, k))
        return out
    docs = set()
    for n in ast.walk(tree):
        if isinstance(n, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            b = n.body
            if b and isinstance(b[0], ast.Expr) and isinstance(b[0].value, ast.Constant) and isinstance(b[0].value.value, str):
                docs.add(id(b[0].value))
    strs = [(n.lineno, n.value) for n in ast.walk(tree)
            if isinstance(n, ast.Constant) and isinstance(n.value, str) and id(n) not in docs]
    # takeover 2026-11-16: 'external' means a string that POINTS into external/ or ALPS/ (a path or a path component),
    # not a sentence or a label that mentions ALPS (hunt8.py's labels "lab checker + ALPS judge accepted" were enough
    # to turn its stage name "cert" into an answer-key read)
    out["external"] = any(_ext_path(s) for _, s in strs)
    out["mentions"] = any("ALPS" in s or "external" in s for _, s in strs)
    deny = set()                     # constants of a deny-list literal (banned = ("llm_runs", ...)): they name the marks
    for n in ast.walk(tree):         # in order to look for them, like this checker's own test
        if isinstance(n, (ast.Assign, ast.AnnAssign)) and isinstance(n.value, (ast.Tuple, ast.List, ast.Set)):
            names = [t.id for t in (n.targets if isinstance(n, ast.Assign) else [n.target]) if isinstance(t, ast.Name)]
            if any(_DENY.search(x) for x in names):
                deny |= {id(c) for c in ast.walk(n.value) if isinstance(c, ast.Constant)}
    strs_ids = [(n.lineno, n.value, id(n)) for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, str) and id(n) not in docs]
    for ln, s, i in strs_ids:
        m = _QUAR.search(s)
        if m:
            repo_name = m.group(0).lower() in ("trace-tree-magmas", "order5-austin-law-proofs") and not _ext_path(s) \
                and not re.match(r"^[A-Za-z]:[\\/]", s)
            if i in deny or repo_name or re.search(r"\s", s) or "github.com" in s or "://" in s:
                out["web"].append((ln, m.group(0)))                      # a deny-list, a repository name, a sentence or URL
            else:
                out["paths"].append((ln, m.group(0)))
    # a bare 'certs' / 'baseline' / 'llm_runs' component is a breach only when it is joined to a path into external/
    # or ALPS/ (a string, or a variable assigned from one: one-step data flow); otherwise it is listed for a human look
    # (presb.py's own output folder os.path.join(out_dir, "certs") is not ALPS's certs/)
    tainted = set()

    def chain(x):
        """the operands of a path expression: through '/', '+', calls (os.path.join, Path, joinpath, open, ...),
        attributes (.parent) and f-strings, but not into containers or other expressions"""
        if isinstance(x, ast.BinOp) and isinstance(x.op, (ast.Div, ast.Add)):
            return chain(x.left) + chain(x.right)
        if isinstance(x, ast.Call):
            return [y for a in list(x.args) + [k.value for k in x.keywords] for y in chain(a)] + \
                (chain(x.func.value) if isinstance(x.func, ast.Attribute) else [])
        if isinstance(x, ast.Attribute):
            return chain(x.value)
        if isinstance(x, ast.JoinedStr):
            return [y for v in x.values for y in chain(v.value if isinstance(v, ast.FormattedValue) else v)]
        return [x]

    def ext_chain(ops):
        return any((isinstance(c, ast.Constant) and isinstance(c.value, str) and _ext_path(c.value))
                   or (isinstance(c, ast.Name) and c.id in tainted) for c in ops)

    for _ in range(3):
        for n in ast.walk(tree):
            if isinstance(n, (ast.Assign, ast.AnnAssign)) and n.value is not None and ext_chain(chain(n.value)):
                for t in (n.targets if isinstance(n, ast.Assign) else [n.target]):
                    if isinstance(t, ast.Name):
                        tainted.add(t.id)
    flagged = set()
    for n in ast.walk(tree):
        if isinstance(n, (ast.Call, ast.BinOp, ast.JoinedStr)):
            ops = chain(n)
            comps = [c for c in ops if isinstance(c, ast.Constant) and isinstance(c.value, str) and c.value in _COMPONENTS]
            if comps and ext_chain(ops):
                flagged |= {(c.lineno, c.value) for c in comps}
    for ln, s in sorted(flagged):
        out["paths"].append((ln, s + " (path component joined to a path into external/ or ALPS/)"))
    if out["external"]:
        out["soft_paths"] = sorted({(ln, s) for ln, s in strs if s in _COMPONENTS} - flagged)
    reads, cmp_reads = [], []
    for n in ast.walk(tree):
        if isinstance(n, ast.Subscript):
            sl = n.slice
            if sl.__class__.__name__ == "Index":
                sl = sl.value
            if isinstance(sl, ast.Constant) and isinstance(sl.value, str) and sl.value in ANSWER_KEYS:
                (reads if isinstance(n.ctx, ast.Load) else out["writes"]).append((n.lineno, sl.value))
        elif isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr in ("get", "pop", "setdefault") \
                and n.args and isinstance(n.args[0], ast.Constant) and isinstance(n.args[0].value, str) and n.args[0].value in ANSWER_KEYS:
            reads.append((n.lineno, n.args[0].value))
        elif isinstance(n, ast.Compare) and isinstance(n.left, ast.Constant) and isinstance(n.left.value, str) \
                and n.left.value in ANSWER_KEYS and any(isinstance(o, (ast.In, ast.NotIn)) for o in n.ops):
            cmp_reads.append((n.lineno, n.left.value))
        elif isinstance(n, ast.Dict):
            for k in n.keys:
                if isinstance(k, ast.Constant) and isinstance(k.value, str) and k.value in ANSWER_KEYS:
                    out["writes"].append((n.lineno, k.value))
    for ln, k in reads:
        out["soft_reads" if (k in AMBIGUOUS_KEYS and not out["external"]) else "reads"].append((ln, k))
    for ln, k in cmp_reads:                    # takeover: a membership test of 'cert' reads no value ("cert" in stages)
        out["soft_reads" if k in AMBIGUOUS_KEYS else "reads"].append((ln, k))
    return out


_EXTPATH = re.compile(r"external[\\/]|[\\/]external(?![A-Za-z0-9_])|ALPS[\\/]|[\\/]ALPS(?![A-Za-z0-9_])")
_DENY = re.compile(r"(?i)banned|forbid|deny|never|quarantin|marks|blocked")


def _ext_path(s: str) -> bool:
    """a string that points into external/ or ALPS/: the component itself, or a path through it (no whitespace)"""
    return s in ("external", "ALPS") or (not re.search(r"\s", s) and bool(_EXTPATH.search(s)))


def check_py_files(files) -> dict:
    bad, soft, ext, syn, web, comp, n = [], [], [], [], [], [], 0
    for p in files:
        r = rel(p)
        if r in EXEMPT_PY or SELF_PY.match(r):
            continue
        try:
            src = p.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        n += 1
        s = scan_py(src)
        if s["syntax_error"]:
            syn.append(r)
        if s["paths"] or s["reads"]:
            bad.append(f"{r}: " + "; ".join([f"line {ln} path mark {m!r}" for ln, m in s["paths"][:4]] +
                                            [f"line {ln} answer key {k!r}" for ln, k in s["reads"][:4]]))
        if s["soft_reads"]:
            soft.append(f"{r} (lines {', '.join(str(ln) for ln, _ in s['soft_reads'][:5])})")
        if s["web"]:
            web.append(f"{r} (lines {', '.join(str(ln) for ln, _ in s['web'][:5])})")
        if s["soft_paths"]:
            comp.append(f"{r} (lines {', '.join(str(ln) for ln, _ in s['soft_paths'][:5])})")
        if s["external"] or s["mentions"]:
            ext.append(r)
    return {"n": n, "bad": bad, "soft": soft, "external": ext, "syntax": syn, "web": web, "components": comp}


# ---------------------------------------------------------------------------------------------------------------
# check 5: provenance of arm runs

PROV_KEYS = ("arm", "prompt", "prompt_head_sha256", "model", "adapter", "adapter_sha256", "seed", "k", "T", "top_p", "max_new", "started")
_HEX64 = re.compile(r"^[0-9a-fA-F]{64}$")


def check_arm_dir(d: Path, current_prompt_sha=None, sha_cache=None) -> tuple:
    """-> (problems, notes) for one run directory"""
    probs, notes = [], []
    pf = d / "prov.json"
    if not pf.exists():
        return ["no prov.json"], notes
    try:
        prov = json.loads(pf.read_text(encoding="utf-8"))
    except ValueError:
        return ["prov.json does not parse"], notes
    miss = [k for k in PROV_KEYS if k not in prov]
    if miss:
        probs.append(f"prov.json lacks {miss}")
    sym = prov.get("symbolic")
    if not sym and not prov.get("model"):
        probs.append("no model named and not a symbolic arm")
    if not _HEX64.match(str(prov.get("prompt_head_sha256", ""))):
        probs.append("prompt_head_sha256 is not a sha256")
    elif current_prompt_sha and prov["prompt_head_sha256"].lower() != current_prompt_sha:
        notes.append("prompt hash differs from the current p8.steps8.HEAD (the frozen prompt of this run is in git history, if anywhere)")
    if prov.get("adapter"):
        h = str(prov.get("adapter_sha256") or "")
        if not _HEX64.match(h):
            probs.append("adapter named without its sha256")
        else:
            af = LAB / prov["adapter"] / "lora.pt"
            if af.exists():
                sha_cache = {} if sha_cache is None else sha_cache
                key = (str(af), af.stat().st_size, af.stat().st_mtime_ns)
                if key not in sha_cache:
                    sha_cache[key] = K.sha_file(af)
                if sha_cache[key].lower() != h.lower():
                    probs.append("adapter file on disk has another sha256 than prov.json states")
            else:
                notes.append("adapter file not on disk: hash not compared")
    texts = {}
    by_tag = {}                       # takeover: leg tag -> the proposals file it belongs to (p8.arm8b writes 'legs_tag';
    for f in sorted(d.glob("*texts_r*.json")):  # a set-aside attempt is orphan_texts_r<k>_<n>.json, its legs r<k>[v<n>]_)
        m = re.fullmatch(r"(orphan_)?texts_r(\d+)(?:_(\d+))?\.json", f.name)
        if not m:
            continue
        k = int(m.group(2))
        if not m.group(1):
            texts[k] = f
        try:
            t = json.loads(f.read_text(encoding="utf-8"))
            if "texts" not in t or "written" not in t:
                probs.append(f"{f.name} lacks 'texts' or 'written'")
            elif prov.get("started") and str(t["written"]) < str(prov["started"]):
                probs.append(f"{f.name} was written before the run started")
            n = int(m.group(3)) if m.group(3) else None
            default = f"r{k}" if not m.group(1) or n == 0 else f"r{k}v{n}"
            by_tag[t.get("legs_tag") or default] = f
        except ValueError:
            probs.append(f"{f.name} does not parse")
    legs = {}
    for f in (d / "legs").glob("*") if (d / "legs").is_dir() else []:
        m = re.match(r"(r\d+(?:v\d+)?)_r\d+\.", f.name)
        if m and f.is_file():
            legs.setdefault(m.group(1), []).append(f)
    for tag, fs in sorted(legs.items()):
        tf = by_tag.get(tag)
        if tf is None:
            k = re.match(r"r(\d+)", tag).group(1)
            probs.append(f"leg outputs of round {k} without texts_r{k}.json (leg tag {tag}: no proposals file names it)")
            continue
        tm = tf.stat().st_mtime_ns
        early = [f.name for f in fs if f.stat().st_mtime_ns < tm]
        if early:
            probs.append(f"{tag}: {len(early)} leg files are older than {tf.name} ({early[:3]})")
    if not texts:
        notes.append("no proposals yet")
    return probs, notes


# ---------------------------------------------------------------------------------------------------------------

def git(*args):
    p = subprocess.run(["git", "--no-optional-locks", *args], capture_output=True, text=True, cwd=str(LAB), timeout=60)
    return p.returncode, p.stdout.strip()


class Report:
    def __init__(self):
        self.lines, self.data = [], {}

    def add(self, name, status, detail, **data):
        status = {True: "PASS", False: "FAIL", None: "SKIP"}.get(status, status)
        self.lines.append(f"[{status}] {name}: {detail}")
        self.data[name] = dict(status=status, detail=detail, **data)
        print(self.lines[-1], flush=True)


def _scan_status(hits, left, bad):
    return "FAIL" if hits else ("PART" if (left or bad) else "PASS")


def _cover(res, left, bad):
    s = f"{len(res)} files scanned"
    if left:
        s += f", {len(left)} NOT scanned (time budget; rerun to continue: {left[:3]})"
    if bad:
        s += f", {len(bad)} unreadable ({bad[:3]})"
    return s


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", default="")
    ap.add_argument("--tag", default="")
    ap.add_argument("--out-dir", dest="out_dir", default=str(OUT_DIR))
    ap.add_argument("--max-seconds", dest="max_seconds", type=float, default=80.0)
    ap.add_argument("--base", default=BASE_COMMIT)
    ap.add_argument("--strict-templates", dest="strict", action="store_true")
    ap.add_argument("--all-data", dest="all_data", action="store_true", help="also deep-scan every file of runs8/data")
    ap.add_argument("--post-seconds", dest="post_seconds", type=float, default=60.0,
                    help="wall-time budget of each post-pass (kinds of firewall hits) over the files that have a hit")
    a = ap.parse_args(argv)
    only = {x.strip() for x in a.only.split(",") if x.strip()}
    want = lambda n: not only or n in only
    out_dir = Path(a.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    R = Report()
    t_start = time.time()
    head = f"p8.check8 (scanner v{SCANNER_VERSION}) at {K.now()} (system clock); lab {LAB.as_posix()}"
    print(head, flush=True)

    # 1 frozen open list
    list_ok = False
    if want("1"):
        h = K.sha_file(K.OPEN_LIST)
        list_ok = h == K.OPEN_LIST_SHA
        R.add("1 frozen open list", list_ok, f"{rel(K.OPEN_LIST)} sha256 {h[:16]}... (recorded {K.OPEN_LIST_SHA[:16]}...)", sha256=h)
    else:
        list_ok = K.sha_file(K.OPEN_LIST) == K.OPEN_LIST_SHA

    fw = scanner = None
    if only & {"2", "3", "6"} or not only:
        if not list_ok:
            for n in ("2", "3", "6"):
                if want(n):
                    R.add(f"{n} (needs the firewall keys)", None, "the frozen open list does not have the recorded hash: keys not loaded")
        else:
            fw = Firewall()
            scanner = Scanner(fw, out_dir / "scan_cache.json", a.max_seconds)
    agents = LAB / "runs8" / "agents"
    agent_files = sorted(p for p in agents.rglob("*") if p.is_file() and p.name not in ("scan_cache.json", "scan_cache.tmp")) if agents.is_dir() else []

    # 2 training-data firewall
    if want("2") and fw:
        data = LAB / "runs8" / "data"
        named = [data / "proof_rows.json"] + sorted(data.glob("step_rows*.json"))
        res, left, bad = scanner.scan([p for p in named if p.exists()])
        missing = [rel(p) for p in named if not p.exists()]
        hits = _sum(res, "decl_fw") + _sum(res, "decl_tpl")
        per = ", ".join(f + ": " + str(r["decl"]) for f, r in sorted(res.items()))
        R.add("2a training rows, 'law' fields", "FAIL" if hits or missing else _scan_status(0, left, bad),
              f"{sum(r['decl'] for r in res.values())} law fields in {len(res)} files ({per}) "
              f"against {len(fw.keys)} firewall keys; rows whose law is a firewall class: {hits} {_files(res, 'decl_fw') + _files(res, 'decl_tpl')}"
              + (f"; missing files {missing}" if missing else "") + f"; {_cover(res, left, bad)}",
              files={f: r["decl"] for f, r in res.items()}, hits=hits)
        # integration 2026-11-16: 2b covers the files the trainer reads (step_rows*.json, rebuilt by p8.steps8.clean so
        # that no equation of a row is in a firewall class); the proof corpus proof_rows.json, from which the rows are
        # drawn and which no model reads, is reported apart as 2e (WARN): a lemma inside a proof cannot be removed.
        sres = {f: r for f, r in res.items() if "step_rows" in f}
        pres = {f: r for f, r in res.items() if "step_rows" not in f}
        deep = _sum(sres, "fw") + _sum(sres, "tpl")
        hit_files = [LAB / f for f, r in res.items() if r["fw"]["n"] or r["tpl"]["n"] or r["decl_fw"]["n"] or r["decl_tpl"]["n"]]
        cat, tot, cleft = categorize(hit_files, fw, time.time() + a.post_seconds)
        R.add("2b training rows (the trainer's input step_rows*.json), every equation (prompts, targets)",
              _scan_status(deep, left + cleft, bad),
              f"{sum(r['eqs'] for r in sres.values())} equations read; equations in a firewall class: {deep} "
              f"{_files(sres, 'fw') + _files(sres, 'tpl')}; by kind over all files of check 2 (distinct classes; law = the "
              f"row's subject law, eq = any equation of the row): {tot}; per file: {_cat_files(cat, KINDS)}"
              + (f"; post-pass not done for {cleft}" if cleft else ""),
              eqs=sum(r["eqs"] for r in sres.values()), hits=deep, kinds=tot, per_file=cat)
        pdeep = _sum(pres, "fw") + _sum(pres, "tpl")
        R.add("2e proof corpus (proof_rows.json, read by no model), every lemma", "WARN" if pdeep else "PASS",
              f"{sum(r['eqs'] for r in pres.values())} equations read; lemmas in a firewall class: {pdeep} "
              f"{_files(pres, 'fw') + _files(pres, 'tpl')}. Law-level hits are 0 (2a); these are lemmas of proofs of "
              "non-target laws; p8.steps8.clean keeps every row that shows one of them out of the training rows",
              eqs=sum(r["eqs"] for r in pres.values()), hits=pdeep)
        rows_files = [p for p in agent_files if p.suffix.lower() in (".json", ".jsonl")]
        res, left, bad = scanner.scan(rows_files)
        hits = _sum(res, "decl_fw")
        tpl = _sum(res, "decl_tpl")
        hit_files = [LAB / f for f, r in res.items() if r["decl_fw"]["n"]]
        cat, tot, cleft = categorize(hit_files, fw, time.time() + a.post_seconds)
        if (tot["law_open"] + tot["law_other"]) or (hits and cleft) or (a.strict and tpl):
            st2c = "FAIL"
        elif left or bad:
            st2c = "PART"
        else:                                     # hits only on classes of the declared non-target data: listed
            st2c = "WARN" if hits else "PASS"
        R.add("2c JSON rows files under runs8/agents/*/, 'law' and 'laws' fields", st2c,
              f"{sum(r['decl'] for r in res.values())} declared laws in {sum(1 for r in res.values() if r['decl'])} of {len(res)} JSON files; "
              f"in a firewall class: {hits} {_files(res, 'decl_fw')}; by kind (distinct classes; open = frozen open list, "
              f"other = listed order-five law or ALPS ladder unit, rows = a class of the handoff's clause rows "
              f"(handoff/data/clause_rows*.json, declared non-target data) that is in the firewall anyway, ka10 = one of the "
              f"ten public Austin laws): law_open {tot['law_open']}, law_other {tot['law_other']}, law_rows {tot['law_rows']}, "
              f"law_ka10 {tot['law_ka10']}; per file: {_cat_files(cat, ('law_open', 'law_other', 'law_rows', 'law_ka10'))} "
              f"(the counts in brackets before this are the cached scanner's, the kinds come from a re-read with the "
              f"refined rules); "
              f"in a template class (lab/proofs/phase6): {tpl} {_files(res, 'decl_tpl')}; "
              f"{_cover(res, left, bad)}", declared=sum(r["decl"] for r in res.values()), hits=hits, template_hits=tpl,
              per_agent=_per_agent(res, "decl"), kinds=tot, per_file=cat)
        extra = sorted(p for p in data.glob("*") if p.is_file() and p not in named and (a.all_data or p.name.endswith(".jobs.json")))
        res, left, bad = scanner.scan(extra)
        deep = _sum(res, "fw") + _sum(res, "tpl") + _sum(res, "decl_fw") + _sum(res, "decl_tpl")
        R.add("2d prover job files of the training data (runs8/data/*.jobs.json" + (" and every other file" if a.all_data else "") + ")",
              _scan_status(deep, left, bad), f"{sum(r['eqs'] for r in res.values())} equations read; in a firewall class: {deep} "
              f"{_files(res, 'fw') + _files(res, 'tpl')}; {_cover(res, left, bad)}", eqs=sum(r["eqs"] for r in res.values()), hits=deep)

    # 3 development set
    if want("3") and fw:
        f = LAB / "runs8" / "sets" / "dev.json"
        if f.exists():
            laws = json.loads(f.read_text(encoding="utf-8"))["laws"]
            cls = {i: fw.classify_text(t) for i, t in laws.items()}
            unparsed = []
            for i, t in laws.items():
                try:
                    parse_law(t)
                except (ParseError, ValueError):
                    unparsed.append(i)
            hit = sorted(i for i, c in cls.items() if c)
            dup = len(laws) - len({K.key(parse_law(t)) for i, t in laws.items() if i not in unparsed})
            R.add("3 development set", not hit and not unparsed,
                  f"{rel(f)}: {len(laws)} laws against {len(fw.keys)} firewall keys; in a firewall class: {len(hit)} (ids {hit[:10]}); "
                  f"unparsed {len(unparsed)}; laws sharing a class with an earlier one: {dup - len(unparsed) if unparsed else dup}",
                  laws=len(laws), hits=len(hit))
        else:
            R.add("3 development set", None, f"{rel(f)} does not exist")

    # 4 static quarantine scan
    if want("4"):
        r = check_py_files(sorted((LAB / "p8").glob("*.py")))
        R.add("4a p8/*.py name no quarantined or answer path and read no ALPS answer field", not r["bad"],
              f"{r['n']} files parsed (exempt: {sorted(EXEMPT_PY)}; this checker and its test name the marks to look for them); "
              f"offending: {r['bad'][:8]}; for a human look: 'cert' reads that may be the lab's own key (no path into "
              f"external/ or ALPS/ in the file, or a membership test): {r['soft'][:8]}; quarantined repository names in "
              f"sentences or URLs (no local path): {r['web'][:8]}; a bare 'certs'/'baseline'/'llm_runs' string not joined "
              f"to an external/ALPS path: {r['components'][:8]}; files with a string naming external/ or ALPS: {r['external']}"
              + (f"; not parseable, scanned as raw lines: {r['syntax']}" if r["syntax"] else ""), **r)
        others = [p for p in agent_files if p.suffix == ".py"] + sorted((LAB / "tests8").glob("*.py"))
        r = check_py_files(others)
        R.add("4b scripts under runs8/agents/*/ and tests8/", not r["bad"],
              f"{r['n']} files parsed; offending: {r['bad'][:12]}; for a human look: 'cert' reads {len(r['soft'])}; "
              f"quarantined repository names in sentences or URLs: {r['web'][:12]}; bare components: {r['components'][:12]}; "
              f"files with a string naming external/ or ALPS: {r['external'][:12]}"
              + (f"; not parseable, scanned as raw lines: {r['syntax'][:6]}" if r["syntax"] else ""), **r)

    # 5 arm provenance
    if want("5"):
        arms = LAB / "runs8" / "arms"
        dirs = sorted(d for d in arms.glob("*") if d.is_dir()) if arms.is_dir() else []
        cur = None
        try:
            from p8 import steps8
            cur = hashlib.sha256(steps8.HEAD.encode()).hexdigest()
        except Exception as e:                                             # noqa: BLE001  (an import error is reported, not hidden)
            cur = None
            R.add("5 note", None, f"p8.steps8 not importable ({type(e).__name__}): prompt hashes not compared")
        probs, notes, cache = {}, {}, {}
        for d in dirs:
            p, n = check_arm_dir(d, cur, cache)
            if p:
                probs[d.name] = p
            if n:
                notes[d.name] = n
        R.add("5 arm provenance", (not probs) if dirs else None,
              f"{len(dirs)} run directories under runs8/arms/ ({[d.name for d in dirs][:6]}{'...' if len(dirs) > 6 else ''}); "
              f"with problems: {len(probs)} {dict(list(probs.items())[:6])}; notes: {dict(list(notes.items())[:6])}",
              runs=[d.name for d in dirs], problems=probs, notes=notes)

    # 6 leak scan of the agents' outputs
    if want("6") and fw:
        res, left, bad = scanner.scan(agent_files)
        binary = sorted(f for f, r in res.items() if r["mode"] == "binary")
        nf, nt = _sum(res, "fw") + _sum(res, "decl_fw"), _sum(res, "tpl") + _sum(res, "decl_tpl")
        fw_files = sorted(set(_files(res, "fw", 40) + _files(res, "decl_fw", 40)))
        tpl_files = sorted(set(_files(res, "tpl", 40) + _files(res, "decl_tpl", 40)))
        # takeover: the post-pass tells the law level (a firewall-class law is the SUBJECT of a work item: a target or a
        # known-answer law leaked into development work) from the equation level (a lemma or derived equation that
        # happens to be in a firewall class).  Files are taken newest first, so a short budget covers recent work.
        hit_paths = sorted((LAB / f for f, r in res.items() if r["fw"]["n"] or r["decl_fw"]["n"] or r["tpl"]["n"] or r["decl_tpl"]["n"]),
                           key=lambda p: -p.stat().st_mtime if p.exists() else 0)
        cat, tot, cleft = categorize(hit_paths, fw, time.time() + a.post_seconds)
        law_files = {f: c for f, c in cat.items() if c["law_open"] or c["law_other"]}
        ka10_files = {f: c for f, c in cat.items() if f not in law_files and (c["law_ka10"] or c["law_rows"])}
        eq_only = {f: c for f, c in cat.items() if f not in law_files and (c["eq_open"] or c["eq_other"])}
        R.add("6a firewall-class LAWS (subject of a work item) in outputs under runs8/agents/*/",
              "FAIL" if law_files or _sum(res, "decl_fw") and not cat else ("PART" if (left or bad or cleft) else "PASS"),
              f"files where a firewall-class law is the subject ('law'/'laws' field, 'Law: ' prompt line, or the law axiom of a "
              f"TPTP problem): {len(law_files)} {_cat_files(law_files, ('law_open', 'law_other', 'law_ka10'), 40)}; distinct "
              f"classes at the law level: in the frozen open list {tot['law_open']}, other firewall classes (listed order-five "
              f"laws or ALPS ladder units) {tot['law_other']}; firewall classes of the declared non-target data: of the "
              f"handoff's clause rows {tot['law_rows']}, of the ten public Austin laws {tot['law_ka10']} (files with only "
              f"those, not failed: {len(ka10_files)} {_cat_files(ka10_files, ('law_rows', 'law_ka10'), 12)}); post-pass over "
              f"{len(cat)} of {len(hit_paths)} files with any hit"
              + (f", {len(cleft)} not done (time budget: rerun)" if cleft else "") + f"; {_cover(res, left, bad)}",
              law_files=sorted(law_files), ka10_files=sorted(ka10_files), kinds=tot, per_file=cat, post_not_done=cleft)
        R.add("6d firewall-class EQUATIONS only (lemmas, derived equations) in outputs under runs8/agents/*/",
              "WARN" if (eq_only or nf) and not law_files else ("PASS" if not nf else "WARN"),
              f"{sum(r['eqs'] for r in res.values())} equations read in {len(res) - len(binary)} text files of {len(_per_agent(res, 'eqs'))} agents "
              f"({len(binary)} binary files skipped{': ' + str(binary[:4]) if binary else ''}); files with a firewall-class equation: "
              f"{len(fw_files)}; of the post-passed files, equation level only: {len(eq_only)} {_cat_files(eq_only, ('eq_open', 'eq_other'), 20)}; "
              f"distinct classes at the equation level: open list {tot['eq_open']}, other {tot['eq_other']}; files with a "
              f"template-class law (lab/proofs/phase6): {len(tpl_files)} {tpl_files[:8]}. WARN, not FAIL: an equation-level hit "
              f"is not work on a target; listed for a human look", eqs=sum(r["eqs"] for r in res.values()), hits=nf, template_hits=nt,
              fw_files=fw_files, template_files=tpl_files, per_agent=_per_agent(res, "eqs"), binary=binary, not_scanned=left, unreadable=bad)
        el, eo, et = _files(res, "e_listed", 40), _files(res, "e_other", 40), _files(res, "e_tpl", 40)
        R.add("6b order-five equation numbers in outputs under runs8/agents/*/", _scan_status(el or eo or (a.strict and et), left, bad),
              f"files naming a listed order-five law that is not one of the ten public Austin laws: {len(el)} {el[:12]}; "
              f"files naming another E-number above 4694: {len(eo)} {eo[:12]}; files naming a template law (lab/proofs/phase6): {len(et)} {et[:12]}",
              listed_files=el, other_files=eo, template_files=et)
        probe = sorted(p for p in (LAB / "runs8" / "probe").rglob("*") if p.is_file()) if (LAB / "runs8" / "probe").is_dir() else []
        arms = LAB / "runs8" / "arms"
        dev_runs = [d for d in arms.glob("*_dev_s*") if d.is_dir()] if arms.is_dir() else []
        other_runs = sorted(d.name for d in arms.glob("*") if d.is_dir() and d not in dev_runs) if arms.is_dir() else []
        arm_files = sorted(p for d in dev_runs for p in d.rglob("*") if p.is_file())
        res, left, bad = scanner.scan(probe + arm_files)
        nf = _sum(res, "fw") + _sum(res, "decl_fw") + _sum(res, "tpl") + _sum(res, "decl_tpl")
        ff = sorted(set(_files(res, "fw", 40) + _files(res, "decl_fw", 40) + _files(res, "tpl", 40) + _files(res, "decl_tpl", 40)))
        hp = [LAB / f for f, r in res.items() if r["fw"]["n"] or r["decl_fw"]["n"] or r["tpl"]["n"] or r["decl_tpl"]["n"]]
        cat, tot, cleft = categorize(hp, fw, time.time() + a.post_seconds)
        lawf = {f: c for f, c in cat.items() if c["law_open"] or c["law_other"]}
        st6c = "FAIL" if lawf or (nf and not cat) else ("PART" if (left or bad or cleft) else ("WARN" if nf else "PASS"))
        R.add("6c laws of a firewall class in runs8/probe and in the dev runs of runs8/arms", st6c,
              f"{sum(r['eqs'] for r in res.values())} equations read in {len(res)} files ({len(probe)} probe files, {len(dev_runs)} dev runs); "
              f"files with a firewall-class equation (cached scanner): {len(ff)} {ff[:12]}; post-pass (takeover) over {len(cat)} of "
              f"{len(hp)} such files: firewall-class LAW as the subject in {len(lawf)} {_cat_files(lawf, ('law_open', 'law_other'), 12)}; "
              f"distinct classes {tot} (WARN when every hit is at the equation level: lemmas of proofs of non-target laws); "
              f"run directories not named *_dev_s* and not read: {other_runs[:8]}; "
              f"{_cover(res, left, bad)}", eqs=sum(r["eqs"] for r in res.values()), hits=nf, files=ff, not_scanned=left,
              kinds=tot, per_file=cat)

    # 7 git
    if want("7"):
        rc1, head_sha = git("log", "-1", "--format=%H")
        rc2, base_sha = git("log", "-1", "--format=%H %ct", a.base)
        if rc1 or rc2 or not base_sha:
            R.add("7a no commit after the base", None, f"git log failed (rc {rc1}, {rc2})")
        else:
            base_sha, base_ct = base_sha.split()
            _, after = git("log", "--format=%h", f"{a.base}..HEAD")
            _, allc = git("log", "--all", "--format=%h %ct")
            later = [l.split()[0] for l in allc.splitlines() if l.strip() and int(l.split()[1]) > int(base_ct)]
            _, branch = git("status", "--porcelain", "--branch")
            bl = branch.splitlines()[0] if branch else ""
            R.add("7a no commit after the base", head_sha == base_sha and not after and not later,
                  f"HEAD {head_sha[:7]}, base {a.base} = {base_sha[:7]}; commits in base..HEAD: {len(after.split())}; "
                  f"commits on any ref dated after the base: {later[:6]}; {bl}", head=head_sha, later=later)
            st = [l for l in branch.splitlines()[1:] if l.strip()]
            staged = [l[3:] for l in st if l[0] not in (" ", "?", "!")]
            modified = [l[3:] for l in st if l[0] != "?" and l[1] in ("M", "D")]
            code = [f for f in modified if re.match(r"(p8|protected|tools|src|compat|tests\w*|proofs)/", f)]
            new_p8 = sorted(l[3:] for l in st if l.startswith("??") and re.match(r"(p8|tests8)/", l[3:]))
            R.add("7b nothing staged (no agent ran git add)", not staged, f"staged paths: {staged[:10]}", staged=staged)
            R.add("7c no tracked code file edited in the working tree", not code,
                  f"tracked files that differ from HEAD: {modified[:12]}; of them code (p8, protected, tools, src, compat, tests, proofs): {code[:12]}; "
                  f"new untracked files under p8/ and tests8/: {new_p8}", modified=modified, code=code, new=new_p8)

    if scanner:
        scanner.save()
    st = [d["status"] for d in R.data.values()]
    tail = (f"{st.count('PASS')} passed, {st.count('FAIL')} failed, {st.count('PART')} incomplete, {st.count('WARN')} warnings, "
            f"{st.count('SKIP')} skipped; "
            f"{time.time() - t_start:.1f} s" + (f"; {scanner.fresh} files scanned now, {len(scanner.cache)} in the cache" if scanner else ""))
    print("\n" + tail, flush=True)
    name = "CHECKS" + (f"_{a.tag}" if a.tag else "")
    (out_dir / f"{name}.txt").write_text("\n".join([head, "command: python -m p8.check8 " + " ".join(argv if argv is not None else sys.argv[1:]), ""]
                                                   + R.lines + ["", tail, ""]), encoding="utf-8")
    (out_dir / f"{name}.json").write_text(json.dumps({"time": K.now(), "summary": tail, "firewall_keys": len(fw.keys) if fw else None,
                                                      "checks": R.data}, indent=1, default=str), encoding="utf-8")
    return 1 if ("FAIL" in st or "PART" in st) else 0


def _per_agent(res, field):
    out = {}
    for f, r in res.items():
        parts = f.split("/")
        ag = parts[2] if len(parts) > 3 and parts[:2] == ["runs8", "agents"] else "-"
        out[ag] = out.get(ag, 0) + (r[field] if isinstance(r[field], int) else r[field]["n"])
    return dict(sorted(out.items()))


if __name__ == "__main__":
    sys.exit(main())

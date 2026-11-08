#!/usr/bin/env python
r"""make_p12_artifacts.py -- phase-1/2 empirical artifacts for paper v2, computed only from stored result files.

Run from lab/ (CPU only; never imports torch or src/):

    C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe -B paper_tools\make_p12_artifacts.py [--test-compile]

Reads (never writes): protected/ledger*/*, protected/*_config.json, protected/metric.py (imported with bytecode
writing disabled), bursts/results/*.json, bursts/specs/*.json, runs/{B006,F011,F012,F013}/loss_RB.json and
state.json (baselines_R_B only).  Which result lives where: paper_tools/RESULTS_MAP_P12.md.

Writes only ../paper_v2/latex/gen/ (p12_numbers.tex, p12_sources.json, tab_p12_*.tex, p12_README.md,
_test/test.tex) and ../paper_v2/latex/fig/ (p12_*.pdf).  Deterministic and idempotent: fixed bootstrap seeds, no
timestamps, PDF dates stripped, files rewritten only when their bytes change.

No number in any output is typed in this file.  The only literal numbers below are analysis parameters given by
the user (2000 resamples, seed 0, 95% intervals), plot styling, and -- in MAP_CLAIMS -- values quoted from
RESULTS_MAP_P12.md that are used ONLY to cross-check the map against the stored files (mismatches -> "problems").
"""
from __future__ import annotations

import sys

sys.dont_write_bytecode = True   # importing protected/metric.py must not create lab/protected/__pycache__

import argparse                                                     # noqa: E402
import hashlib                                                      # noqa: E402
import importlib.util                                               # noqa: E402
import io                                                           # noqa: E402
import json                                                         # noqa: E402
import logging                                                      # noqa: E402
import math                                                         # noqa: E402
import re                                                           # noqa: E402
import subprocess                                                   # noqa: E402
from decimal import ROUND_HALF_UP, Decimal                          # noqa: E402
from pathlib import Path                                            # noqa: E402
from statistics import NormalDist                                   # noqa: E402

import numpy as np                                                  # noqa: E402
import matplotlib                                                   # noqa: E402

matplotlib.use("Agg")
logging.getLogger("fontTools").setLevel(logging.ERROR)   # cmr10 (BaKoMa) head timestamps trigger harmless warnings
import matplotlib.pyplot as plt                                     # noqa: E402
from matplotlib.ticker import LogLocator, NullFormatter, ScalarFormatter   # noqa: E402

LAB = Path(__file__).resolve().parents[1]
LATEX = LAB.parent / "paper_v2" / "latex"
GEN, FIG = LATEX / "gen", LATEX / "fig"
TEST = GEN / "_test"
TECTONIC = Path(r"C:\Users\dimen\mdtools\tectonic\tectonic.exe")
SELF = "lab/paper_tools/make_p12_artifacts.py"
L1P = "protected/ledger/fresh_results.jsonl"
L2P = "protected/ledger2/fresh_results.jsonl"
N_BOOT, BOOT_SEED, CI_LEVEL = 2000, 0, 0.95   # phase-2 re-bootstrap (user specification = pairwise_T2_* convention)

# ======================================================================================= registries
PROBLEMS: list = []
CHECKS: list = []
INPUTS: dict = {}
MACROS: dict = {}
TABLES: dict = {}
FIGDATA: dict = {}
_JSON: dict = {}
MISSING = object()


def problem(kind, where, detail, **extra):
    entry = {"kind": kind, "where": where, "detail": detail, **extra}
    if entry not in PROBLEMS:
        PROBLEMS.append(entry)


def check(name, ok, detail="", kind="check_failed"):
    CHECKS.append({"check": name, "ok": bool(ok), "detail": detail})
    if not ok:
        problem(kind, name, detail)
    return bool(ok)


def _read(relpath):
    try:
        raw = (LAB / relpath).read_bytes()
    except OSError as e:
        problem("missing_file", relpath, f"file named in the map/spec cannot be read ({e.__class__.__name__})")
        return None
    INPUTS[relpath] = hashlib.sha256(raw).hexdigest()
    return raw.decode("utf-8-sig")           # several result copies were written by PowerShell with a BOM


def load_json(relpath):
    if relpath not in _JSON:
        s = _read(relpath)
        _JSON[relpath] = None if s is None else json.loads(s)
    return _JSON[relpath]


def load_jsonl(relpath):
    if relpath not in _JSON:
        s = _read(relpath)
        _JSON[relpath] = [] if s is None else [json.loads(x) for x in s.splitlines() if x.strip()]
    return _JSON[relpath]


def dig(obj, keys):
    for k in keys:
        if isinstance(obj, dict) and k in obj:
            obj = obj[k]
        elif isinstance(obj, list) and isinstance(k, int) and -len(obj) <= k < len(obj):
            obj = obj[k]
        else:
            return MISSING
    return obj


def keystr(keys):
    out = ""
    for k in keys:
        if isinstance(k, int):
            out += f"[{k}]"
        elif re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", k):
            out += "." + k
        else:
            out += "[" + json.dumps(k) + "]"
    return out


# ======================================================================================= numbers
def _dec(x) -> Decimal:
    return Decimal(repr(float(x)))           # the shortest repr = the decimal text stored in the JSON


def _q(x, nd: int) -> Decimal:
    d = _dec(x).quantize(Decimal(1).scaleb(-nd), rounding=ROUND_HALF_UP)
    return abs(d) if d == 0 else d


def fmt(x, kind):
    """-> (latex, plain).  Rounding: half-up on the stored decimal value, never on an already rounded copy."""
    if x is None:
        return "n/a", "n/a"
    if kind == "txt":
        return str(x), str(x)
    if kind == "int":
        xf = float(x)
        if abs(xf - round(xf)) > 1e-6:
            raise ValueError(f"non-integral value {x!r} formatted as an integer")
        return str(int(round(xf))), str(int(round(xf)))
    if kind == "auto":                       # retention drifts: scientific below 0.01, else 3 decimals
        kind = "sci" if 0 < abs(float(x)) < 0.01 else "f3"
    if kind == "sci":
        d = _dec(x)
        e = d.adjusted()
        m = d.scaleb(-e).quantize(Decimal("0.1"), rounding=ROUND_HALF_UP)
        if abs(m) >= 10:
            e += 1
            m = d.scaleb(-e).quantize(Decimal("0.1"), rounding=ROUND_HALF_UP)
        return rf"\ensuremath{{{m}\times10^{{{e}}}}}", f"{m}e{e}"
    if kind.startswith("pct"):
        nd = int(kind[3:])
        d = (_dec(x) * 100).quantize(Decimal(1).scaleb(-nd), rounding=ROUND_HALF_UP)
        return f"{d}\\%", f"{d}%"
    m = re.fullmatch(r"([fs])(\d)", kind)
    if not m:
        raise ValueError(kind)
    d = _q(x, int(m.group(2)))
    s = format(d, "f")
    if s.startswith("-"):
        return r"\ensuremath{-" + s[1:] + "}", s
    if m.group(1) == "s" and d > 0:
        return r"\ensuremath{+" + s + "}", "+" + s
    return s, s


class V:
    """A number (or short text) with provenance: inputs = [(source file, key path)], how = derivation."""
    __slots__ = ("x", "inputs", "how", "kind")

    def __init__(self, x, inputs, how=None, kind="f3"):
        if isinstance(x, (np.floating, np.integer, np.bool_)):
            x = x.item()
        self.x, self.inputs, self.how, self.kind = x, list(inputs), how, kind

    def k(self, kind):
        return V(self.x, self.inputs, self.how, kind)

    def tex(self):
        return fmt(self.x, self.kind)[0]

    def plain(self):
        return fmt(self.x, self.kind)[1]

    def prov(self):
        d = {"inputs": [{"source": s, "key": k} for s, k in self.inputs]}
        if self.how:
            d["derivation"] = self.how
        return d


def derive(fn, vs, how, kind="f3"):
    x = None if any(v.x is None for v in vs) else fn(*[v.x for v in vs])
    inputs, seen = [], set()
    for v in vs:
        for i in v.inputs:
            if i not in seen:
                seen.add(i)
                inputs.append(i)
    sub = [v.how for v in vs if v.how]
    if sub:
        how += "  {inputs derived as: " + " | ".join(dict.fromkeys(sub)) + "}"
    return V(x, inputs, how, kind)


def txt(s, src=None, key=None, how=None):
    return V(s, [(src, key)] if src else [], how, "txt")


class Src:
    """A loaded JSON object; .v(*keys) returns a V carrying file + key path (missing -> 'problems')."""

    def __init__(self, relpath, obj, label=""):
        self.rel, self.obj, self.label = relpath, obj, label

    def v(self, *keys, kind="f3"):
        key = self.label + keystr(keys)
        x = MISSING if self.obj is None else dig(self.obj, keys)
        if x is MISSING or x is None:
            problem("missing_key", f"{self.rel} {key}", "file/key named in the map or spec is missing")
            return V(None, [(self.rel, key)], None, kind)
        return V(x, [(self.rel, key)], None, kind)

    def get(self, *keys, default=None):
        x = MISSING if self.obj is None else dig(self.obj, keys)
        return default if x is MISSING else x


def BR(bid):
    return Src(f"bursts/results/{bid}.json", load_json(f"bursts/results/{bid}.json"))


def SPEC(bid):
    return Src(f"bursts/specs/{bid}.json", load_json(f"bursts/specs/{bid}.json"))


def ledger_rec(path, track, s):
    recs = [r for r in load_jsonl(path) if r.get("track") == track and r.get("set") == s]
    if len(recs) != 1:
        problem("ledger", f"{path} track={track} set={s}", f"expected exactly one record, found {len(recs)}")
    return Src(path, recs[0] if recs else None, f"[track={track},set={s}]")


def macro(name, v, kind=None):
    if not re.fullmatch(r"p[A-Za-z]+", name):
        raise ValueError(f"macro name must be letters only: {name}")
    if name in MACROS:
        raise ValueError(f"duplicate macro {name}")
    MACROS[name] = v if kind is None else v.k(kind)
    return MACROS[name]


_ONES = ("Zero One Two Three Four Five Six Seven Eight Nine Ten Eleven Twelve Thirteen Fourteen Fifteen Sixteen "
         "Seventeen Eighteen Nineteen").split()
_TENS = {2: "Twenty", 3: "Thirty", 4: "Forty", 5: "Fifty", 6: "Sixty", 7: "Seventy", 8: "Eighty", 9: "Ninety"}


def W(n) -> str:
    n = int(n)
    if n < 20:
        return _ONES[n]
    if n < 100:
        t, o = divmod(n, 10)
        return _TENS[t] + ("" if o == 0 else _ONES[o])
    raise ValueError(n)


def word(s: str) -> str:
    """'PART16' -> 'PartSixteen', 'R2:B' -> 'RTwoB' (letters-only macro fragments)."""
    return "".join(W(int(p)) if p.isdigit() else p[:1].upper() + p[1:].lower()
                   for p in re.findall(r"[A-Za-z]+|\d+", s))


def burst_step(bid):
    """Global training step of the proposer scored by burst <bid> (eval-only bursts: their adapter's burst)."""
    r = BR(bid)
    if r.get("train", "global_step_end") is not None:
        return r.v("train", "global_step_end", kind="int")
    sp = SPEC(bid)
    m = re.fullmatch(r"runs/([^/]+)/adapter", str(sp.get("adapter") or ""))
    if not m:
        problem("missing_key", f"bursts/specs/{bid}.json .adapter", "eval-only burst without an adapter link")
        return V(None, [(sp.rel, ".adapter")], None, "int")
    a = m.group(1)
    return derive(lambda _, x: x, [sp.v("adapter", kind="txt"), BR(a).v("train", "global_step_end", kind="int")],
                  f"eval-only burst {bid} scores adapter runs/{a}: step = {a}.train.global_step_end", "int")


# ======================================================================================= tables
class Table:
    def __init__(self, fname, colspec, ncols, ragged=()):
        """ragged: indices of p{} columns typeset ragged-right; rows of such tables end with \\tabularnewline
        (core LaTeX), because \\raggedright redefines \\\\ inside a cell."""
        self.fname, self.colspec, self.ncols, self.ragged = fname, colspec, ncols, set(ragged)
        self.lines, self.cells, self.cols = [], [], [f"col{i}" for i in range(ncols)]
        TABLES[fname] = self

    def _cell(self, rid, col, c):
        if isinstance(c, V):
            self.cells.append({"row": rid, "col": col, "value": c.plain(), **c.prov()})
            return c.tex()
        if isinstance(c, tuple):                       # (template with @0@, @1@ ..., [V, ...])
            tpl, vs = c
            for j, v in enumerate(vs):
                self.cells.append({"row": rid, "col": f"{col} #{j}", "value": v.plain(), **v.prov()})
                tpl = tpl.replace(f"@{j}@", v.tex())
            return tpl
        return str(c)

    def rule(self, kind):
        self.lines.append(f"\\{kind}rule")

    def raw(self, line):                               # pure layout text (e.g. a grouped header), no numbers
        self.lines.append(line)

    def head(self, cells, cols):
        assert len(cells) == len(cols) == self.ncols, (self.fname, cells)
        self.cols = list(cols)
        self.lines.append(" & ".join(self._cell("header", c, x) for c, x in zip(self.cols, cells)) + r" \\")

    def row(self, rid, cells, cols=None):
        cols = cols or self.cols
        assert len(cells) == len(cols), (self.fname, rid, len(cells), len(cols))
        out = [self._cell(rid, c, x) for c, x in zip(cols, cells)]
        if self.ragged and len(cells) == self.ncols:
            out = [r"\raggedright " + s if i in self.ragged and s not in ("", "--") else s for i, s in enumerate(out)]
            self.lines.append(" & ".join(out) + r" \tabularnewline")
        else:
            self.lines.append(" & ".join(out) + r" \\")

    def span(self, rid, content):
        self.lines.append(f"\\multicolumn{{{self.ncols}}}{{@{{}}l}}{{{self._cell(rid, 'span', content)}}} \\\\")

    def tex(self):
        return (f"% {self.fname} -- GENERATED by {SELF}; do not edit. Provenance of every cell: p12_sources.json\n"
                f"\\begin{{tabular}}{{{self.colspec}}}\n" + "\n".join(self.lines) + "\n\\end{tabular}\n")


# ======================================================================================= protected metric
def import_metric():
    spec = importlib.util.spec_from_file_location("p12_protected_metric", LAB / "protected" / "metric.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    _read("protected/metric.py")             # record its hash among the inputs
    return mod


def p2boot(metric, ip, L, cl, base, cand, mask=None, fam="all"):
    """protected.metric.cluster_paired_bootstrap(base, cand) plus the 2.5/97.5 percentiles of the SAME resamples.
    The protected function returns q10/q90 only, so its resampling is replayed here and verified to reproduce its
    gain, frac_pos, q10 and q90 exactly; if not, the interval is withheld (n/a) and a problem is recorded."""
    b, c, k = L[base], L[cand], np.asarray(cl)
    if mask is not None:
        b, c, k = b[mask], c[mask], k[mask]
    off = metric.cluster_paired_bootstrap(b, c, list(k), N_BOOT, BOOT_SEED)
    d = np.asarray(b, dtype=np.float64) - np.asarray(c, dtype=np.float64)
    _, inv = np.unique(k, return_inverse=True)
    S = np.bincount(inv, weights=d)
    N = np.bincount(inv).astype(np.float64)
    idx = np.random.default_rng(BOOT_SEED).integers(0, len(S), size=(N_BOOT, len(S)))
    boots = S[idx].sum(1) / N[idx].sum(1)
    rep = {"gain": float(d.mean()), "frac_pos": float((boots > 0).mean()),
           "q10": float(np.quantile(boots, 0.10)), "q90": float(np.quantile(boots, 0.90))}
    same = check(f"replica of cluster_paired_bootstrap identical ({ip}: {cand} vs {base}, {fam})",
                 all(rep[x] == off[x] for x in rep), f"replica {rep} vs protected {off}")
    a = (1 - CI_LEVEL) / 2
    lo, hi = (float(np.quantile(boots, a)), float(np.quantile(boots, 1 - a))) if same else (None, None)
    key = f"losses[{base!r}] - losses[{cand!r}]" + ("" if mask is None else f" over items of cluster family {fam}")
    how = (f"protected.metric.cluster_paired_bootstrap(base={base}, cand={cand}, clusters, n_boot={N_BOOT}, "
           f"seed={BOOT_SEED}); gain > 0: {cand} better")
    inp = [(ip, key)]
    pct = f"{100 * a:g}th and {100 * (1 - a):g}th percentiles of the same {N_BOOT} cluster resamples (replica verified " \
          "identical to the protected function)"
    return {"gain": V(off["gain"], inp, how, "s3"), "pr": V(off["frac_pos"], inp, how + "; Pr = share of resamples with gain > 0"),
            "q10": V(off["q10"], inp, how, "s3"), "q90": V(off["q90"], inp, how, "s3"),
            "lo": V(lo, inp, how + "; " + pct, "s3"), "hi": V(hi, inp, how + "; " + pct, "s3"),
            "n": V(off["n_items"], inp, None, "int"), "ncl": V(off["n_clusters"], inp, None, "int"), "raw": off}


# ======================================================================================= (a)(b)(c) phase-1 fresh
NEG = "negative: shuffled labels"
L1_DESIGN = {   # (new system, macro word, role, [(arm key, label, macro word, role)])  -- roles: RESULTS_MAP_P12.md
    ("R", 0): ("C1", "Cone", "new", [("control:P0", "P0", "Pzero", "previous incumbent"),
                                     ("control:Z0H", "Z0H", "Zzeroh", "control: zero-shot LLM + T6.4"),
                                     ("control:N1s3", "N1", "Coneshuf", NEG)]),
    ("R", 1): ("K1", "Kone", "new", [("control:B006f3", "C1", "Cone", "previous incumbent"),
                                     ("control:K001n", "K1-shuf", "Koneshuf", NEG),
                                     ("control:P0", "P0", "Pzero", "reference")]),
    ("R", 2): ("K2", "Ktwo", "new", [("control:K001f", "K1", "Kone", "previous incumbent"),
                                     ("control:K006n", "K2-shuf", "Ktwoshuf", NEG),
                                     ("control:P0", "P0", "Pzero", "reference")]),
    ("R", 3): ("K2", "Ktwo", "replication", [("control:K001f", "K1", "Kone", "previous incumbent"),
                                             ("control:K006n", "K2-shuf", "Ktwoshuf", NEG),
                                             ("control:P0", "P0", "Pzero", "reference"),
                                             ("control:K010f", "K3", "Kthree", "exploratory (failed select gate)")]),
}
for _s, _role in ((0, "new"), (1, "replication"), (2, "replication")):
    L1_DESIGN[("T", _s)] = ("C1", "Cone", _role, [("control:P0", "P0", "Pzero", "previous incumbent"),
                                                  ("control:Z0H", "Z0H", "Zzeroh", "control: zero-shot LLM + T6.4"),
                                                  ("control:N1s3", "N1", "Coneshuf", NEG)])
for _s, _role in ((0, "new"), (1, "replication")):
    L1_DESIGN[("F", _s)] = ("F1", "Fone", _role, [("control:Z0", "Z0", "Zzero", "previous incumbent (zero-shot)"),
                                                  ("control:N2s3", "N2", "Foneshuf", NEG)])


def part_config():
    g = Src("protected/gate_config.json", load_json("protected/gate_config.json"))
    g2 = Src("protected/gate2_config.json", load_json("protected/gate2_config.json"))
    return {"bar": {t: macro(f"pGateBar{t}", g.v("tracks", t, "bar", kind="f2")) for t in ("R", "T", "F")},
            "fp": macro("pGatePrMin", g.v("frac_pos", kind="f2")),
            "bar2": {t: macro(f"pGateTwoBar{word(t)}", g2.v("tracks", t, "bar", kind="f2")) for t in ("R2", "T2")},
            "fp2": macro("pGateTwoPrMin", g2.v("frac_pos", kind="f2")),
            "seed2": g2.v("seed", kind="int"), "nboot2": g2.v("n_boot", kind="int"), "g2": g2}


def part_l1(cfg):
    verdicts = []
    for track, fname, sets in (("R", "tab_p12_r_fresh.tex", (0, 1, 2, 3)), ("T", "tab_p12_t_fresh.tex", (0, 1, 2)),
                               ("F", "tab_p12_f_fresh.tex", (0, 1))):
        rep = track != "F"
        q = "MLR" if rep else "Err"
        cols = ["System", "Role", "MLR" if rep else "Error"] + (["p@1"] if rep else []) + \
               ["Gain", "q10", "q90", "Pr[arm better]", "Accept"]
        head = ["System", "Role", "MLR" if rep else "Error"] + (["$p@1$"] if rep else []) + \
               ["Gain", "$q_{10}$", "$q_{90}$", r"$\Pr[\mbox{arm better}]$", "Accept"]
        tab = Table(fname, "@{}ll" + "r" * (len(cols) - 3) + "l@{}", len(cols))
        tab.rule("top")
        tab.head(head, cols)
        tab.rule("mid")
        prev = []
        for i, s in enumerate(sets):
            if i:
                tab.rule("mid")
            rec = ledger_rec(L1P, track, s)
            new_lab, new_w, new_role, arms = L1_DESIGN[(track, s)]
            P = f"p{track}Set{W(s)}"
            inc, cand = rec.get("arms", "incumbent"), rec.get("arms", "candidate")
            check(f"L1 {track}/{s}: 'candidate' duplicates 'incumbent' (= the new system; erratum 00:35)",
                  isinstance(inc, dict) and isinstance(cand, dict) and all(cand.get(k) == x for k, x in inc.items()))
            verdicts.append(rec.get("verdict"))
            ni = macro(P + "NItems", rec.v("n_items", kind="int"))
            nc = macro(P + "NClusters", rec.v("n_clusters", kind="int"))
            tab.span(f"{track} set {s}", (r"\emph{Fresh set @0@ (@1@ items, @2@ clusters)}",
                                          [rec.v("set", kind="int"), ni, nc]))
            cells = [new_lab, new_role, macro(P + new_w + q, rec.v("arms", "incumbent", "mean_loss"))]
            if rep:
                cells.append(macro(P + new_w + "PAtOne", rec.v("arms", "incumbent", "p@1")))
            else:
                macro(P + new_w + "Acc", derive(lambda e: 1 - e, [MACROS[P + new_w + q]], "accuracy = 1 - error"))
            tab.row(f"{track} set {s} / {new_lab}", cells + ["--"] * 5)
            for key, lab, w, role in arms:
                cells = [lab, role, macro(P + w + q, rec.v("arms", key, "mean_loss"))]
                if rep:
                    cells.append(macro(P + w + "PAtOne", rec.v("arms", key, "p@1")))
                G = P + "Gain" + new_w + "Over" + w
                g = macro(G, derive(lambda x: -x, [rec.v("arms", key, "vs_inc_gain")],
                                     f"gain of {new_lab} over {lab} = -vs_inc_gain (L1 stores mean(incumbent - arm) and its "
                                     f"'incumbent' arm is the new system {new_lab}, erratum 00:35); > 0: {new_lab} better",
                                     "s3"))
                lo = macro(G + "QTen", derive(lambda x: -x, [rec.v("arms", key, "vs_inc_q90")],
                                              "10th percentile of the gain = -vs_inc_q90 (stored q10/q90 are in the "
                                              "incumbent-minus-arm orientation, so they swap under the sign flip)", "s3"))
                hi = macro(G + "QNinety", derive(lambda x: -x, [rec.v("arms", key, "vs_inc_q10")],
                                                 "90th percentile of the gain = -vs_inc_q10", "s3"))
                pr = macro(P + "Pr" + w + "Better", rec.v("arms", key, "vs_inc_frac_pos"))
                acc = "--"
                if role.startswith("previous incumbent"):
                    acc = macro(P + "Accept", derive(
                        lambda gg, pp, b, f: "yes" if (gg >= b - 1e-12 and pp <= 1 - f + 1e-12) else "no",
                        [g, pr, cfg["bar"][track], cfg["fp"]],
                        "recomputed acceptance: gain >= bar AND Pr[previous incumbent better] <= 1 - frac_pos_min, i.e. "
                        "Pr[new better] >= frac_pos_min (bar, frac_pos_min from protected/gate_config.json); the stored "
                        "L1 verdict field is unusable (erratum 00:35)", "txt"))
                    prev.append((g, lo, hi, pr))
                tab.row(f"{track} set {s} / {lab}", cells + [g, lo, hi, pr, acc])
        if track == "T":
            pooled(tab, prev, sets)
        tab.rule("bottom")
    if verdicts and all(v == "NOT CONFIRMED" for v in verdicts):
        problem("known_erratum", f"{L1P} .verdict",
                f"all {len(verdicts)} L1 records read 'NOT CONFIRMED' (00:35 ordering bug: the new candidate is stored "
                "as 'incumbent'); acceptance is recomputed from the previous incumbent's control arm (macros p*Accept)")
    r3 = ledger_rec(L1P, "R", 3)
    macro("pRSetThreeGainKthreeOverKtwo", derive(lambda x: x, [r3.v("arms", "control:K010f", "vs_inc_gain")],
                                                 "exploratory K3 arm: stored vs_inc_gain = mean(K2 - K3) > 0: K3 better",
                                                 "s3"))
    macro("pRSetTwoEffortRatioKtwoOverPzero",
          derive(lambda g: math.exp(g), [MACROS["pRSetTwoGainKtwoOverPzero"]],
                 "exp(gain of K2 over P0 in mean ln rank) = ratio of geometric-mean kernel checks P0 : K2", "f1"))


def pooled(tab, prev, sets):
    z = NormalDist().inv_cdf(0.9)
    k = len(prev)
    vs = [p[0] for p in prev] + [p[1] for p in prev] + [p[2] for p in prev]

    def calc(*xs):
        g, lo, hi = xs[:k], xs[k:2 * k], xs[2 * k:]
        w = [((h - l) / (2 * z)) ** -2 for l, h in zip(lo, hi)]
        mu = sum(a * b for a, b in zip(w, g)) / sum(w)
        return mu, sum(w) ** -0.5, sum(a * (b - mu) ** 2 for a, b in zip(w, g))
    how = (f"inverse-variance pooling of the gains of C1 over P0 on T fresh sets {', '.join(map(str, sets))}: "
           f"SE_i = (q90_i - q10_i) / (2 z), z = Phi^-1(0.9) = {z:.6f}; w_i = SE_i^-2; pooled = sum w_i g_i / sum w_i; "
           "SE = (sum w_i)^(-1/2); Q = sum w_i (g_i - pooled)^2 (Cochran)")
    mu = macro("pTPooledGain", derive(lambda *x: calc(*x)[0], vs, how, "s3"))
    se = macro("pTPooledSE", derive(lambda *x: calc(*x)[1], vs, how, "f3"))
    Q = macro("pTPooledQ", derive(lambda *x: calc(*x)[2], vs, how, "f2"))
    df = macro("pTPooledDf", derive(lambda *g: len(g) - 1, [p[0] for p in prev], "number of pooled sets - 1", "int"))
    tab.rule("mid")
    tab.span("T pooled", (r"\emph{Pooled gain of C1 over P0, sets " + f"{sets[0]}--{sets[-1]}" +
                          r" (inverse-variance): @0@ $\pm$ @1@ (SE); Cochran's $Q=@2@$, df $=@3@$}", [mu, se, Q, df]))


# ======================================================================================= (c) FDE slices
def part_f_slices():
    f7, f17, cf = BR("F007"), BR("F017"), BR("F007_crossfit")
    pd = Src("bursts/results/probe_depth.json", load_json("bursts/results/probe_depth.json"))
    E = ("eval", "F:B")
    check("F007 F:B comparison is against zero-shot Z0", f7.get(*E, "vs_incumbent", "incumbent") == "Z0")
    check("F017 F:B comparison is against F1", f17.get(*E, "vs_incumbent", "incumbent") == "F1")
    s1 = macro("pFoneSteps", f7.v("train", "global_step_end", kind="int"))
    md = macro("pFoneMaxTrainDepth", f7.v("train_cfg", "fde_max_depth", kind="int"))
    s2 = macro("pFtwoSteps", f17.v("train", "global_step_end", kind="int"))
    check("F017 trains on all depths (fde_max_depth null)", f17.get("train_cfg", "fde_max_depth", default=0) is None)
    n = macro("pFSearchBN", f7.v(*E, "n", kind="int"))
    check("F007 and F017 F:B sizes equal", f17.get(*E, "n") == n.x)
    a1 = macro("pFSearchBFoneAcc", f7.v(*E, "acc"))
    a2 = macro("pFSearchBFtwoAcc", f17.v(*E, "acc"))
    zerr = derive(lambda e, g: e + g, [f7.v(*E, "err"), f7.v(*E, "vs_incumbent", "gain")],
                  "zero-shot F:B error = F007 error + gain of F007 over Z0 (same F:B items)")
    za = macro("pFSearchBZzeroAcc", derive(lambda e: 1 - e, [zerr], "zero-shot F:B accuracy = 1 - zero-shot error"))
    for b in ("F001", "F002", "F006"):
        e, gg = BR(b).get(*E, "err"), BR(b).get(*E, "vs_incumbent", "gain")
        check(f"zero-shot F:B error reproduced from {b} (err + gain)",
              None not in (e, gg, zerr.x) and abs(e + gg - zerr.x) < 1e-9, f"{b}: {e} + {gg} vs F007: {zerr.x}")

    tab = Table("tab_p12_f_slices.tex", "@{}lrrrr@{}", 5)
    cols = ["Item", "n", "F1", "F2", "Zero-shot"]
    tab.rule("top")
    tab.head(["Item", "$n$", "F1", "F2", "Zero-shot (Z0)"], cols)
    tab.rule("mid")
    tab.span("F:B header", (r"\emph{Search fold B (F:B), not fresh. F1: @0@ steps on depth $\le @1@$; "
                            r"F2: @2@ steps on all depths}", [s1, md, s2]))
    tab.row("F:B all", ["Accuracy, all items", n, a1, a2, ("@0@$^\\dagger$", [za])])
    fig = {"maxd": md, "fb": [], "probe": [], "zprobe": []}
    for key, label, w in (("explosion", "Explosion probes, correct", "Explosion"),
                          ("entail_nonclassical", "Non-classical entailments, correct", "Nonclassical")):
        nv = macro(f"pFSearchB{w}N", f7.v(*E, "n_by_slice", key, kind="int"))
        check(f"F:B slice '{key}' has the same n for F1 and F2", f17.get(*E, "n_by_slice", key) == nv.x)
        cnt = []
        for r, sw in ((f7, "Fone"), (f17, "Ftwo")):
            av = macro(f"pFSearchB{sw}{w}Acc", r.v(*E, "acc_by_slice", key))
            c = derive(lambda a, m: round(a * m), [av, nv], "correct = accuracy x n (integral)", "int")
            check(f"{r.rel} slice {key}: accuracy x n is integral",
                  av.x is not None and nv.x is not None and abs(av.x * nv.x - round(av.x * nv.x)) < 1e-6)
            cnt.append(macro(f"pFSearchB{sw}{w}Correct", c))
        tab.row(f"F:B {key}", [label, nv, ("@0@/@1@", [cnt[0], nv]), ("@0@/@1@", [cnt[1], nv]), "--"])
    depths = sorted(int(m.group(1)) for k in (f7.get(*E, "acc_by_slice") or {})
                    for m in [re.fullmatch(r"eval_d(\d+)", k)] if m)
    for d in depths:
        key = f"eval_d{d}"
        dv = V(d, [(f7.rel, f'eval["F:B"].acc_by_slice key "{key}"')], "depth parsed from the slice key", "int")
        nv = macro(f"pFSearchBDepth{W(d)}N", f7.v(*E, "n_by_slice", key, kind="int"))
        v1 = macro(f"pFSearchBFoneDepth{W(d)}Acc", f7.v(*E, "acc_by_slice", key))
        v2 = macro(f"pFSearchBFtwoDepth{W(d)}Acc", f17.v(*E, "acc_by_slice", key))
        tab.row(f"F:B depth {d}", [("Value evaluation, depth @0@", [dv]), nv, v1, v2, "--"])
        fig["fb"].append((dv, v1))
    tab.rule("mid")
    pn = macro("pFProbeN", pd.v("n", kind="int"))
    tab.span("probe header", (r"\emph{Depth probe: @0@ items generated outside the protected stream "
                              r"(neither fresh nor F:B)}", [pn]))
    pdepths = sorted(int(m.group(1)) for k in (pd.get("F1") or {}) for m in [re.fullmatch(r"eval_d(\d+)", k)] if m)
    for d in pdepths:
        dv = V(d, [(pd.rel, f'F1 key "eval_d{d}"')], "depth parsed from the probe key", "int")
        v1 = macro(f"pFProbeFoneDepth{W(d)}Acc", pd.v("F1", f"eval_d{d}"))
        vz = macro(f"pFProbeZzeroDepth{W(d)}Acc", pd.v("Z0", f"eval_d{d}"))
        tab.row(f"probe depth {d}", [("Value evaluation, depth @0@", [dv]), "--", v1, "--", vz])
        fig["probe"].append((dv, v1))
        fig["zprobe"].append((dv, vz))
    tab.rule("mid")
    tab.span("cross-fit header", r"\emph{Cross-fit on the search folds: accuracy gain of F1 over zero-shot "
                                 r"($q_{10}$; $\Pr[\mbox{F1 better}]$)}")
    # (rows below: the label column stays short so the 5-column table fits a 7 in text width at \small)
    for fk, lab, w in (("fold_A_to_B", "Train fold A, evaluate fold B", "AToB"),
                       ("fold_B_to_A", "Train fold B, evaluate fold A", "BToA")):
        g = macro(f"pFCrossfit{w}Gain", cf.v(fk, "gain", kind="s3"))
        qq = macro(f"pFCrossfit{w}QTen", cf.v(fk, "q10", kind="s3"))
        p = macro(f"pFCrossfit{w}Pr", cf.v(fk, "frac_pos"))
        tab.row(f"cross-fit {fk}", [lab, "--", ("@0@ (@1@; @2@)", [g, qq, p]), "--", "--"])
    tab.rule("mid")
    tab.span("F2 header", r"\emph{F2 vs F1 on F:B: accuracy gain ($q_{10}$, $q_{90}$; $\Pr[\mbox{F2 better}]$)}")
    g = macro("pFtwoGainOverFone", f17.v(*E, "vs_incumbent", "gain", kind="s3"))
    lo = macro("pFtwoGainOverFoneQTen", f17.v(*E, "vs_incumbent", "q10", kind="s3"))
    hi = macro("pFtwoGainOverFoneQNinety", f17.v(*E, "vs_incumbent", "q90", kind="s3"))
    p = macro("pFtwoPrBetter", f17.v(*E, "vs_incumbent", "frac_pos"))
    tab.row("F2 vs F1", ["Gain of F2 over F1", n, "--", ("@0@ (@1@, @2@; @3@)", [g, lo, hi, p]), "--"])
    tab.rule("bottom")
    return fig


# ======================================================================================= (d)(e) retention, consolidation
RET = [("Plain", "F008"), ("NullTwo", "F009"), ("NullEight", "F010"), ("NullTwoBf", "F004")]


def part_retention():
    tab = Table("tab_p12_retention.tex", "@{}llrrrrrrr@{}", 9)
    cols = ["Arm", "Precision", "Steps", "X_old max", "Held-out n", "Held-out max", "Held-out mean max",
            "T11.9 certified", "FDE acc (n)"]
    tab.rule("top")
    tab.raw(r" & & & Protected & \multicolumn{4}{c}{Held-out repair prompts} & FDE \\")
    tab.head(["Arm", "Prec.", "Steps", r"max$|\Delta|$", "$n$", r"max$|\Delta|$", r"mean max$|\Delta|$",
              "T11.9 cert.", r"acc.\ ($n$)"], cols)
    tab.rule("mid")
    R = ("train", "retention")
    out = []
    for w, bid in RET:
        r, sp = BR(bid), SPEC(bid)
        ns = r.get("train_cfg", "nullspace")
        dt = sp.get("train", "dtype")
        prec = V(dt or "bf16", [(sp.rel, ".train.dtype")],
                 None if dt else "absent in the spec -> runner default 'bf16' (src/burst.py)", "txt")
        macro(f"pRet{w}Precision", prec)
        tg = sp.get("train", "targets")
        tgt = "/".join(t.replace("_proj", "") for t in tg).replace("_", r"\_") if tg else ""
        steps = macro(f"pRet{w}Steps", r.v("train", "steps_done", kind="int"))
        nold = macro(f"pRet{w}NOld", r.v("train_cfg", "nullspace", "n_old", kind="int")) if ns else None
        if nold is None:
            lab = "plain LoRA"
        elif tgt:
            lab = (r"\shortstack[l]{null-space, @0@ prompts\\" + tgt + " only}", [nold])
        else:
            lab = ("null-space, @0@ prompts", [nold])
        if ns:
            macro(f"pRet{w}Tol", r.v("train_cfg", "nullspace", "tol", kind="sci"))
        has_x = r.get(*R, "in_Xold") is not None
        xmax = macro(f"pRet{w}XoldMax", r.v(*R, "in_Xold", "max_abs_dlogit", kind="auto")) if has_x else None
        if has_x:
            xn = macro(f"pRet{w}XoldN", r.v(*R, "in_Xold", "n", kind="int"))
            check(f"{bid}: retention X_old size equals n_old", nold is not None and xn.x == nold.x)
            macro(f"pRet{w}XoldCertified", r.v(*R, "in_Xold", "T11.9_margin_certified", kind="pct1"))
        hn = macro(f"pRet{w}HeldN", r.v(*R, "held_out", "n", kind="int"))
        hmax = macro(f"pRet{w}HeldMax", r.v(*R, "held_out", "max_abs_dlogit", kind="auto"))
        hmean = macro(f"pRet{w}HeldMeanMax", r.v(*R, "held_out", "mean_max_abs_dlogit", kind="auto"))
        cert = macro(f"pRet{w}Certified", r.v(*R, "held_out", "T11.9_margin_certified", kind="pct1"))
        macro(f"pRet{w}ArgmaxKept", r.v(*R, "held_out", "argmax_same", kind="pct1"))
        fa = macro(f"pRet{w}FdeAcc", r.v("eval", "F:B", "acc"))
        fn = macro(f"pRet{w}FdeN", r.v("eval", "F:B", "n", kind="int"))
        tab.row(f"retention {bid}", [lab, prec, steps, xmax or "--", hn, hmax, hmean, cert, ("@0@ (@1@)", [fa, fn])])
        if r.get("train", "hit_time_cap"):
            problem("note", f"bursts/results/{bid}.json .train",
                    f"{bid} hit its time cap after {r.get('train', 'steps_done')} of {r.get('train_cfg', 'steps')} "
                    "planned steps (reported steps are the steps actually done)")
        out.append({"w": w, "bid": bid, "nold": nold, "prec": prec, "tgt": tgt, "x": xmax, "hmax": hmax,
                    "hmean": hmean})
    tab.rule("bottom")
    return out


def _arm_label(a):
    s = "plain" if a["nold"] is None else f"null-space, {a['nold'].plain()} prompts"
    return s + "\n" + a["prec"].plain() + (f", {a['tgt']} only" if a["tgt"] else "")


def _arm_cell(a):
    """Table-cell version of _arm_label: numbers enter through V objects (provenance kept)."""
    if a["nold"] is None:
        return ("plain LoRA, @0@", [a["prec"]])
    return ("null-space, @0@ prompts, @1@" + (f", {a['tgt']} only" if a["tgt"] else ""), [a["nold"], a["prec"]])


CONS = [("NullTwo", "F011", "F009"), ("NullEight", "F013", "F010"), ("Plain", "F012", "F008")]


def part_consolidation(ret):
    names = {a["w"]: a for a in ret}
    b6p = "runs/B006/loss_RB.json"
    b6 = load_json(b6p) or {}
    files = {bid: load_json(f"runs/{bid}/loss_RB.json") or {} for _, bid, _ in CONS}
    ids = sorted(files["F011"])
    check("consolidation arms F011-F013 scored the same R:B task ids",
          all(sorted(f) == ids for f in files.values()))
    miss = [i for i in ids if i not in b6]
    check("every consolidation task id is in runs/B006/loss_RB.json", not miss, f"{len(miss)} ids missing")
    th0 = V(math.fsum(b6[i] for i in ids if i in b6) / max(1, len(ids) - len(miss)) if ids else None,
            [(b6p, "values at the task ids of runs/F011/loss_RB.json"), ("runs/F011/loss_RB.json", "keys")],
            "theta_0 MLR = mean ln-rank of the C1 fold-A proposer (B006) restricted to the R:B task ids scored for "
            "theta_1 (identical id sets for F011-F013)", "f4")
    macro("pConsThetaZeroMLR", th0)
    n = macro("pConsN", V(len(ids), [("runs/F011/loss_RB.json", "number of task ids")], None, "int"))
    check("consolidation n equals F011 eval R:B n", BR("F011").get("eval", "R:B", "n") == n.x)
    fdn = macro("pConsFdeN", BR("F011").v("eval", "F:B", "n", kind="int"))
    base = SPEC("F011").get("base_adapter")
    mb = re.fullmatch(r"runs/([^/]+)/adapter", str(base or ""))
    tab = Table("tab_p12_consolidation.tex", "@{}llrrr@{}", 5)
    cols = ["Proposer", "Adapter", "R:B MLR", "Delta", "FDE acc"]
    tab.rule("top")
    tab.head([r"Proposer ($\theta_1=\theta_0+{}$FDE adapter)", "FDE adapter", "R:B MLR",
              r"$\Delta=\mathrm{MLR}(\theta_0)-\mathrm{MLR}(\theta_1)$", "FDE acc."], cols)
    tab.rule("mid")
    tab.span("consolidation header", (r"\emph{R:B: @0@ held-out repair tasks (T6.4 hybrid); F:B: @1@ FDE items}",
                                      [n, fdn]))
    tab.row("theta0", [(r"$\theta_0$: C1 fold-A proposer @0@, no FDE adapter",
                        [txt(mb.group(1) if mb else None, "bursts/specs/F011.json", ".base_adapter")]),
                       "--", th0, "--", "--"])
    for w, bid, rbid in CONS:
        r, sp = BR(bid), SPEC(bid)
        m = re.fullmatch(r"runs/([^/]+)/adapter", str(sp.get("adapter") or ""))
        check(f"{bid} scores the {rbid} adapter", bool(m) and m.group(1) == rbid, str(sp.get("adapter")))
        t1 = macro(f"pCons{w}MLR", r.v("eval", "R:B", "MLR", kind="f4"))
        f = files[bid]
        check(f"{bid}: stored R:B MLR equals the mean of runs/{bid}/loss_RB.json",
              bool(f) and t1.x is not None and abs(math.fsum(f.values()) / len(f) - t1.x) < 1e-12)
        dl = macro(f"pCons{w}Delta", derive(lambda a, b: a - b, [th0, t1],
                                            "Delta = MLR(theta_0) - MLR(theta_1) on the same tasks (> 0: theta_1 better, "
                                            "no forgetting)", "s4"))
        fa = macro(f"pCons{w}FdeAcc", r.v("eval", "F:B", "acc"))
        a = names.get(w)
        lab = _arm_cell(a) if a else w
        tab.row(f"consolidation {bid}", [lab, ("@0@", [txt(rbid, sp.rel, ".adapter")]), t1, dl, fa])
    tab.rule("bottom")


# ======================================================================================= (f) phase 2
P2_ROWS = {   # first row = P0 (incumbent in confirm mode, baseline in replicate mode; RESULTS_MAP_P12.md)
    ("R2", 0): [("incumbent", "P0", "Pzero", "incumbent"), ("candidate", "K2-p2", "Ktwo", "candidate"),
                ("control:K1p2", "K1-p2", "Kone", "control"), ("negative:K201n", "K2-p2-shuf", "Ktwoshuf", NEG)],
    ("R2", 1): [("baseline", "P0", "Pzero", "baseline"), ("incumbent", "K2-p2", "Ktwo", "incumbent (promoted)"),
                ("control:K1p2", "K1-p2", "Kone", "control"), ("negative:K201n", "K2-p2-shuf", "Ktwoshuf", NEG)],
    ("T2", 0): [("incumbent", "P0", "Pzero", "incumbent"), ("candidate", "D1", "Done", "candidate"),
                ("control:B006f3", "C1", "Cone", "control"),
                ("control:Z0H", "Z0H", "Zzeroh", "control: untrained LLM + T6.4"),
                ("negative:N1s3", "N1", "Coneshuf", NEG)],
    ("T2", 1): [("baseline", "P0", "Pzero", "baseline"), ("incumbent", "D1", "Done", "incumbent (promoted)"),
                ("control:B006f3", "C1", "Cone", "control"),
                ("control:Z0H", "Z0H", "Zzeroh", "control: untrained LLM + T6.4"),
                ("negative:N1s3", "N1", "Coneshuf", NEG)],
}
P2_MODE = {0: "confirm", 1: "replicate"}
P2_PAIRS = {0: [("candidate", "control:Z0H"), ("candidate", "control:B006f3"), ("control:Z0H", "control:B006f3")],
            1: [("incumbent", "control:Z0H"), ("incumbent", "control:B006f3")]}   # = the keys of pairwise_T2_<s>.json
P2_DESC = {"R2": "R2 (in-family)", "T2": "T2 (held-out families)"}


def part_phase2(cfg, metric):
    tab = Table("tab_p12_phase2.tex", "@{}llrrrrr@{}", 7)
    cols = ["Arm", "Role", "MLR", "p@1", "Gain vs P0", "95% CI", "Pr[better than P0]"]
    tab.rule("top")
    tab.head(["Arm", "Role", "MLR", "$p@1$", r"Gain vs.\ P0", r"95\% CI", r"\shortstack[r]{$\Pr[\mbox{arm better}$\\"
              r"$\mbox{than P0}]$}"], cols)
    tab.rule("mid")
    per_family, data = {}, {}
    seed7, nb7 = cfg["seed2"].x, cfg["nboot2"].x
    for i, (tr, s) in enumerate(P2_ROWS):
        if i:
            tab.rule("mid")
        rec = ledger_rec(L2P, tr, s)
        ip = f"protected/ledger2/fresh_items_{tr}_{s}.json"
        it = load_json(ip) or {}
        P = f"p{word(tr)}Set{W(s)}"
        rep = P2_MODE[s] == "replicate"
        check(f"L2 {tr}/{s} mode is {P2_MODE[s]}", rec.get("mode") == P2_MODE[s], str(rec.get("mode")))
        L = {k: np.asarray(v, dtype=np.float64) for k, v in it.get("losses", {}).items()}
        cl = list(it.get("clusters", []))
        fam = np.array([c.split("|")[0] for c in cl])
        rows = P2_ROWS[(tr, s)]
        ok_items = check(f"{ip}: every arm has one loss per item",
                         bool(L) and all(k in L and len(L[k]) == len(cl) for k, *_ in rows) and len(cl) == rec.get("n_items")
                         and len(set(cl)) == rec.get("n_clusters"))
        # identity of the promoted / replicated model
        pool = cfg["g2"].get("tracks", tr, "fresh_pool")
        uses = [u for u in load_jsonl("protected/ledger2/fresh_uses.jsonl") if u.get("pool") == pool and u.get("set_id") == s]
        cid = uses[0].get("candidate") if len(uses) == 1 else None
        if rep:
            inc = load_json(f"protected/ledger2/incumbent_{tr}.json") or {}
            check(f"L2 {tr}/{s}: replicated incumbent is the fresh-use candidate", inc.get("id") == cid and cid is not None,
                  f"{inc.get('id')} vs {cid}")
        else:
            check(f"L2 {tr}/{s}: promoted model is the fresh-use candidate", rec.get("promoted") == cid and cid is not None,
                  f"{rec.get('promoted')} vs {cid}")
        if ok_items:
            for key, *_ in rows:
                check(f"L2 {tr}/{s} {key}: stored MLR and p@1 reproduce from per-item losses",
                      abs(rec.get("arms", key, "MLR") - L[key].mean()) < 1e-12
                      and abs(rec.get("arms", key, "p@1") - float(np.mean(L[key] == 0))) < 1e-12)
                st = rec.get("arms", key, "vs_incumbent")
                if st:
                    b = metric.cluster_paired_bootstrap(L["incumbent"], L[key], cl, nb7, seed7)
                    check(f"L2 {tr}/{s} {key}: stored bootstrap (seed {seed7}) reproduces exactly",
                          all(b[x] == st[x] for x in b), f"{b} vs {st}")
            ref, oth = ("baseline", "incumbent") if rep else ("incumbent", "candidate")
            bp = metric.cluster_paired_bootstrap(L[ref], L[oth], cl, nb7, seed7)
            check(f"L2 {tr}/{s}: stored primary reproduces exactly",
                  all(bp[x] == rec.get("primary", x) for x in bp), f"{bp} vs {rec.get('primary')}")
            bar, fp = cfg["bar2"][tr].x, cfg["fp2"].x

            def passes(b):
                return b["gain"] >= bar and b["frac_pos"] >= fp
            negs = [k for k in L if k.startswith("negative:")]
            ok = passes(bp) and not any(passes(metric.cluster_paired_bootstrap(L[ref], L[k], cl, nb7, seed7))
                                        for k in negs)
            vre = ("REPLICATED" if ok else "NOT REPLICATED") if rep else ("CONFIRMED" if ok else "NOT CONFIRMED")
            check(f"L2 {tr}/{s}: stored verdict equals the verdict recomputed from per-item losses",
                  vre == rec.get("verdict"), f"{rec.get('verdict')} vs {vre}")
        ni = macro(P + "NItems", rec.v("n_items", kind="int"))
        nc = macro(P + "NClusters", rec.v("n_clusters", kind="int"))
        vd = macro(P + "Verdict", rec.v("verdict", kind="txt"))
        macro(P + "PrimaryGain", rec.v("primary", "gain", kind="s3"))
        macro(P + "PrimaryQTen", rec.v("primary", "q10", kind="s3"))
        macro(P + "PrimaryQNinety", rec.v("primary", "q90", kind="s3"))
        macro(P + "PrimaryPr", rec.v("primary", "frac_pos"))
        tab.span(f"{tr} set {s}", (r"\emph{@0@, fresh set @1@ (@2@): @3@ items, @4@ clusters; verdict @5@}",
                                   [txt(P2_DESC[tr]), rec.v("set", kind="int"), rec.v("mode", kind="txt"), ni, nc, vd]))
        ref_key = rows[0][0]
        data[(tr, s)] = {"rec": rec, "ip": ip, "L": L, "cl": cl, "fam": fam, "ok": ok_items}
        for key, lab, w, role in rows:
            mlr = macro(P + w + "MLR", rec.v("arms", key, "MLR"))
            p1 = macro(P + w + "PAtOne", rec.v("arms", key, "p@1"))
            if key == ref_key or not ok_items:
                tab.row(f"{tr} set {s} / {lab}", [lab, role, mlr, p1, "--", "--", "--"])
                continue
            res = p2boot(metric, ip, L, cl, ref_key, key)
            g = macro(P + "Gain" + w + "OverPzero", res["gain"])
            lo = macro(P + "Gain" + w + "OverPzeroLo", res["lo"])
            hi = macro(P + "Gain" + w + "OverPzeroHi", res["hi"])
            pr = macro(P + "Pr" + w + "BetterThanPzero", res["pr"])
            tab.row(f"{tr} set {s} / {lab}", [lab, role, mlr, p1, g, ("[@0@, @1@]", [lo, hi]), pr])
        if ok_items:
            for f in sorted(set(fam.tolist())):
                m = fam == f
                inp = [(ip, f"items with cluster family {f}")]
                macro(P + word(f) + "NItems", V(int(m.sum()), inp, None, "int"))
                macro(P + word(f) + "NClusters", V(len(set(np.asarray(cl)[m].tolist())), inp, None, "int"))
                for key, lab, w, role in rows:
                    v = V(float(L[key][m].mean()), [(ip, f"mean of losses[{key!r}] over items of cluster family {f}")],
                          "per-family MLR from the stored per-item ln-rank losses")
                    per_family[(tr, s, w, f)] = macro(P + w + word(f) + "MLR", v)
    tab.rule("bottom")
    # the gate-seed (7) lower decile of D1 over Z0H on set 1 (pre-registered endpoint, as stored in L2)
    r1 = ledger_rec(L2P, "T2", 1)
    macro("pTTwoSetOneGateDoneOverZzerohQTen",
          derive(lambda x: -x, [r1.v("arms", "control:Z0H", "vs_incumbent", "q90")],
                 "L2 stores Z0H vs incumbent (= D1) with the gate seed; 10th percentile of D1 over Z0H = -q90", "s3"))
    pairwise(metric, data)
    return per_family


def pairwise(metric, data):
    tab = Table("tab_p12_phase2_pairwise.tex", "@{}llrrrrrl@{}", 8)
    cols = ["Comparison", "Family", "Items", "Clusters", "Gain", "95% CI", "Pr[first better]", "Endpoint"]
    tab.rule("top")
    tab.head(["Comparison", "Family", "Items", "Clusters", "Gain", r"95\% CI", r"$\Pr[\mbox{first better}]$",
              "Endpoint"], cols)
    lab = {k: (l, w) for (tr, s), rows in P2_ROWS.items() if tr == "T2" for k, l, w, _ in rows}
    for s in (0, 1):
        d = data.get(("T2", s))
        if not d or not d["ok"]:
            continue
        rec, ip, L, cl, fam = d["rec"], d["ip"], d["L"], d["cl"], d["fam"]
        pw = Src(f"bursts/results/pairwise_T2_{s}.json", load_json(f"bursts/results/pairwise_T2_{s}.json"))
        purpose = rec.get("purpose") or ""
        tab.rule("mid")
        tab.span(f"pairwise set {s}", (r"\emph{T2 fresh set @0@ (@1@): @2@ items, @3@ clusters}",
                                       [rec.v("set", kind="int"), rec.v("mode", kind="txt"),
                                        rec.v("n_items", kind="int"), rec.v("n_clusters", kind="int")]))
        for a, b in P2_PAIRS[s]:
            (la, wa), (lb, wb) = lab[a], lab[b]
            prereg = "PRE-REGISTERED" in purpose and a == "incumbent" and b == "control:Z0H"
            status = txt("pre-registered" if prereg else "post hoc", L2P, f"[track=T2,set={s}].purpose",
                         "from the ledger purpose string (pre-registered secondary endpoint: D1 vs Z0H on set 1)")
            for f in ["all"] + sorted(set(fam.tolist())):
                m = None if f == "all" else (fam == f)
                res = p2boot(metric, ip, L, cl, b, a, m, f)
                fw = "All" if f == "all" else word(f)
                Pn = f"pTTwoSet{W(s)}Pair{wa}Over{wb}{fw}"
                g = macro(Pn + "Gain", res["gain"])
                lo, hi = macro(Pn + "Lo", res["lo"]), macro(Pn + "Hi", res["hi"])
                pr = macro(Pn + "Pr", res["pr"])
                macro(Pn + "QTen", res["q10"])
                macro(Pn + "QNinety", res["q90"])
                n, ncl = macro(Pn + "NItems", res["n"]), macro(Pn + "NClusters", res["ncl"])
                st = pw.get(f"{a} better than {b}", f)
                if st is None:
                    problem("missing_key", f"{pw.rel} [\"{a} better than {b}\"].{f}", "stored pairwise result missing")
                else:
                    raw = res["raw"]
                    check(f"pairwise_T2_{s} '{a} better than {b}' {f}: stored 4-decimal values reproduce (seed {BOOT_SEED})",
                          all(abs(raw[k] - st[k]) <= 0.5e-4 + 1e-12 for k in ("gain", "frac_pos", "q10", "q90"))
                          and raw["n_items"] == st["n_items"] and raw["n_clusters"] == st["n_clusters"], f"{raw} vs {st}")
                tab.row(f"pairwise set {s} {la} vs {lb} {f}",
                        [f"{la} vs.\\ {lb}" if f == "all" else "", f, n, ncl, g, ("[@0@, @1@]", [lo, hi]), pr,
                         status if f == "all" else ""])
    tab.rule("bottom")


# ======================================================================================= (g) family diversity
def part_famdiv():
    n1 = derive(lambda d: len(d), [BR("B006").v("eval", "R:B", "MLR_by_family", kind="txt")],
                "number of phase-1 in-family families (keys of B006 eval R:B MLR_by_family)", "int")
    n12 = derive(lambda a, b: len(a) + len(b), [BR("B006").v("eval", "R:B", "MLR_by_family", kind="txt"),
                                               BR("K201").v("eval", "R2:B", "MLR_by_family", kind="txt")],
                 "phase-1 + phase-2 in-family families (keys of B006 R:B and K201 R2:B MLR_by_family); the 8-family "
                 "recipe distils from cache/teacher_p12_A.json (train_cfg.distill.path)", "int")
    macro("pFamNPhaseOne", n1)
    macro("pFamNPhaseOneTwo", n12)
    for b, tp in (("D204", "teacher_p12"), ("D2c4", "teacher_p12"), ("D2c4x7", "teacher_p12"), ("D1c4", "teacher_A")):
        check(f"{b} distillation teacher is {tp}", tp in str(BR(b).get("train_cfg", "distill", "path")))
    t201 = BR("T201")
    fams = sorted((t201.get("eval", "T2", "MLR_by_family") or {}).keys())
    tab = Table("tab_p12_famdiv.tex", "@{}ll" + "r" * (5 + len(fams)) + "@{}", 7 + len(fams))
    cols = ["Fold", "Steps", "D1", "D2", "Delta all"] + [f"Delta {f}" for f in fams] + ["Pr", "q10,q90"]
    tab.rule("top")
    tab.head(["Fold", "Steps", ("D1, @0@ fam.", [n1]), ("D2, @0@ fam.", [n12]), r"$\Delta$ all"] +
             [rf"$\Delta$ {f}" for f in fams] + [r"$\Pr[\mbox{D2 better}]$", r"[$q_{10}$, $q_{90}$]"], cols)
    tab.rule("mid")
    rows = [("AEqual", "T201", "D204", "D204"), ("ALong", "D1c4", "D2c4", None), ("B", "T201x", "D2c4x7", None)]
    for w, a, b, stored in rows:
        ra, rb = BR(a), BR(b)
        fold = "B" if w == "B" else "A"
        sa, sb = burst_step(a), burst_step(b)
        macro(f"pFam{w}PhaseOneSteps", sa)
        macro(f"pFam{w}PhaseOneTwoSteps", sb)
        ma = macro(f"pFam{w}PhaseOneMLR", ra.v("eval", "T2", "MLR"))
        mb = macro(f"pFam{w}PhaseOneTwoMLR", rb.v("eval", "T2", "MLR"))
        how = "Delta = MLR(D1 recipe, phase-1 families) - MLR(D2 recipe, phase-1+2 families) on the T2 search " \
              "split (difference of means; > 0: more families better)"
        dl = macro(f"pFam{w}Delta", derive(lambda x, y: x - y, [ma, mb], how, "s3"))
        dfs = []
        for f in fams:
            dfs.append(macro(f"pFam{w}Delta{word(f)}", derive(lambda x, y: x - y, [ra.v("eval", "T2", "MLR_by_family", f),
                                                                                   rb.v("eval", "T2", "MLR_by_family", f)],
                                                              how + f"; family {f}", "s3")))
        prc, qq = "--", "--"
        if stored:
            rs = BR(stored)
            ref = derive(lambda m, g: m + g, [rs.v("eval", "T2", "MLR"), rs.v("eval", "T2", "vs_incumbent", "gain")],
                         "reference MLR of the stored comparison = MLR + gain")
            check(f"{stored}: stored vs_incumbent reference is the fold-{fold} D1 adapter ({a})",
                  ref.x is not None and ma.x is not None and abs(ref.x - ma.x) < 1e-9, f"{ref.x} vs {ma.x}")
            prc = macro(f"pFam{w}StoredPr", rs.v("eval", "T2", "vs_incumbent", "frac_pos"))
            q1 = macro(f"pFam{w}StoredQTen", rs.v("eval", "T2", "vs_incumbent", "q10", kind="s3"))
            q9 = macro(f"pFam{w}StoredQNinety", rs.v("eval", "T2", "vs_incumbent", "q90", kind="s3"))
            macro(f"pFam{w}StoredGain", rs.v("eval", "T2", "vs_incumbent", "gain", kind="s3"))
            qq = ("[@0@, @1@]", [q1, q9])
        tab.row(f"famdiv {w}", [fold, ("@0@ / @1@", [sa, sb]), ma, mb, dl] + dfs + [prc, qq])
    # as-run fold-B cross-fit compared D2 (fold B) with the fold-A D1 adapter (erratum 04:06)
    cf, x7 = BR("D2c4_crossfit"), BR("D2c4x7")
    g = macro("pFamBAsRunGain", cf.v("fold_B_to_A", "gain", kind="s3"))
    q1 = macro("pFamBAsRunQTen", cf.v("fold_B_to_A", "q10", kind="s3"))
    p = macro("pFamBAsRunPr", cf.v("fold_B_to_A", "frac_pos"))
    check("D2c4_crossfit fold_B_to_A equals D2c4x7 eval T2 vs_incumbent gain",
          cf.get("fold_B_to_A", "gain") == x7.get("eval", "T2", "vs_incumbent", "gain"))
    wrong_fold("D2c4x7", "T2", "T201", "T201x", "family-diversity fold-B cross-fit (D2c4_crossfit.fold_B_to_A)",
               "pFamBDelta")
    tab.rule("mid")
    tab.span("famdiv as-run", (r"\emph{As run, fold B was compared with the fold-A D1 adapter (wrong fold): gain @0@, "
                               r"$q_{10}$ @1@, $\Pr[\mbox{D2 better}]$ @2@}", [g, q1, p]))
    tab.rule("bottom")
    macro("pFamDoneFoldSpread", derive(lambda a, b: a - b, [MACROS["pFamAEqualPhaseOneMLR"], MACROS["pFamBPhaseOneMLR"]],
                                      "MLR(D1 fold-A adapter, T201) - MLR(D1 fold-B adapter, T201x) on the T2 search split",
                                      "s3"))


def wrong_fold(xbid, es, asrun_ref, right_ref, what, macro_name):
    x = BR(xbid)
    ref = derive(lambda m, g: m + g, [x.v("eval", es, "MLR"), x.v("eval", es, "vs_incumbent", "gain")], "MLR + gain")
    a, b = BR(asrun_ref).get("eval", es, "MLR"), BR(right_ref).get("eval", es, "MLR")
    if None not in (ref.x, a, b) and abs(ref.x - a) < 1e-9:
        problem("known_erratum", f"bursts/results/{xbid}.json eval.{es}.vs_incumbent",
                f"{what}: the as-run reference (MLR + gain = {ref.x:.4f}) is {asrun_ref}, the other fold's adapter; the "
                f"same-fold reference is {right_ref} ({b:.4f}). Erratum 04:06 per the map; the same-fold difference of "
                f"means is macro \\{macro_name}")
    elif None not in (ref.x, a):
        problem("check_failed", f"{xbid} reference", f"as-run reference {ref.x} is not {asrun_ref} ({a})")


# ======================================================================================= (h) scaling, GP, RL / cf
def part_scaling():
    s9 = BR("S009")
    rows = s9.get("rows") or []
    tab = Table("tab_p12_scaling.tex", "@{}rrrrr@{}", 5)
    cols = ["Fraction", "Clusters", "Tasks", "K1", "K2"]
    tab.rule("top")
    tab.head(["Fraction of fold-A clusters", "Clusters", "Certified tasks $n$", "K1 MLR", "K2 MLR"], cols)
    tab.rule("mid")
    pts = []
    for i in range(len(rows)):
        R = f"pScaleRow{W(i + 1)}"
        fr = macro(R + "Frac", s9.v("rows", i, "frac", kind="f2"))
        nc = macro(R + "NClusters", s9.v("rows", i, "n_clusters", kind="int"))
        nt = macro(R + "NTasks", s9.v("rows", i, "n_tasks", kind="int"))
        k1 = macro(R + "KoneMLR", s9.v("rows", i, "K1_MLR"))
        k2 = macro(R + "KtwoMLR", s9.v("rows", i, "K2_MLR"))
        tab.row(f"scaling row {i + 1}", [fr, nc, nt, k1, k2])
        pts.append((nt, k1, k2))
    tab.rule("mid")
    tab.span("law", r"\emph{Least-squares fit $\mathrm{MLR}(n)=a+b\,n^{-c}$ (src/scaling.py): fails validation, "
                    r"no law is claimed}")
    last = pts[-1][0] if pts else V(None, [], None, "int")
    for K in ("K1", "K2"):
        check(f"S009 {K} law: actual_last equals the last row", s9.get(f"{K}_MLR_law", "actual_last") == s9.get("rows", -1, f"{K}_MLR"))
    mc = "@{}l"
    kw = {"K1": "Kone", "K2": "Ktwo"}
    for lab, key, kind, nm in ((r"Fitted asymptote $a$", "a", "f3", "A"), (r"Fitted exponent $c$", "c", "f3", "C"),
                               (r"RMSE of the fit", "rmse", "f3", "Rmse"),
                               (r"Prediction at $n=@0@$ from the other points", "pred_last_from_rest", "f3", "Pred"),
                               (r"Observed at $n=@0@$", "actual_last", "f3", "Actual")):
        vals = [macro(f"pScale{kw[K]}Law{nm}", s9.v(f"{K}_MLR_law", key, kind=kind)) for K in ("K1", "K2")]
        label = (rf"\multicolumn{{3}}{{{mc}}}{{{lab}}}", [last]) if "@0@" in lab else rf"\multicolumn{{3}}{{{mc}}}{{{lab}}}"
        tab.row(f"law {key}", [label] + vals, ["label", "K1", "K2"])
    errs = [macro(f"pScale{kw[K]}LawLooErr",
                  derive(lambda a, p: a - p, [s9.v(f"{K}_MLR_law", "actual_last"), s9.v(f"{K}_MLR_law", "pred_last_from_rest")],
                         "leave-last-point-out error = observed - predicted at the largest n", "s3")) for K in ("K1", "K2")]
    tab.row("law error", [rf"\multicolumn{{3}}{{{mc}}}{{Error (observed $-$ predicted)}}"] + errs, ["label", "K1", "K2"])
    tab.rule("bottom")
    return pts


def part_gp():
    s5, s6 = BR("S005"), BR("S006")
    tab = Table("tab_p12_gp.tex", "@{}lllrrrrr@{}", 8)
    cols = ["Run", "Selected on", "Evaluated on", "GP", "K1", "Gain", "Pr", "q10"]
    tab.rule("top")
    tab.head(["Run", r"\shortstack[l]{Expression\\selected on}", "Evaluated on", r"\shortstack[r]{GP\\MLR}",
              r"\shortstack[r]{K1\\MLR}", r"\shortstack[r]{Gain\\(K1${}-{}$GP)}",
              r"\shortstack[r]{$\Pr[\mbox{GP}$\\$\mbox{better}]$}", "$q_{10}$"], cols)
    tab.rule("mid")
    how = "gain = MLR(K1) - MLR(GP scorer) on the same tasks (> 0: GP better)"
    sel6 = s6.v("select_fold", kind="txt")
    rows = [("S005", "Sel", s5, "MLR_B_fitA", "K1_MLR_B", "fold B (counts from A)", "fold B (selection)"),
            ("S005", "Held", s5, "MLR_A_fitB", "K1_MLR_A", "fold B (counts from A)", "fold A (counts from B)"),
            ("S006", "RevSel", s6, "MLR_select", "K1_MLR_select", ("fold @0@", [sel6]), ("fold @0@ (selection)", [sel6]))]
    for run, w, s, gk, kk, selon, evon in rows:
        gp = macro(f"pGP{w}MLR", s.v(gk))
        k1 = macro(f"pGP{w}KoneMLR", s.v(kk))
        g = macro(f"pGP{w}Gain", derive(lambda a, b: a - b, [k1, gp], how, "s3"))
        tab.row(f"GP {run} {w}", [run, selon, evon, gp, k1, g, "--", "--"])
    gp = macro("pGPRevHeldMLR", s6.v("held_out", "MLR"))
    k1 = macro("pGPRevHeldKoneMLR", s6.v("held_out", "K1_MLR"))
    g = macro("pGPRevHeldGain", s6.v("held_out", "gain", kind="s3"))
    check("S006 held_out.gain = K1_MLR - MLR", None not in (g.x, k1.x, gp.x) and abs(k1.x - gp.x - g.x) < 1e-12)
    p = macro("pGPRevHeldPr", s6.v("held_out", "frac_pos"))
    q = macro("pGPRevHeldQTen", s6.v("held_out", "q10", kind="s3"))
    other = derive(lambda f: "B" if f == "A" else "A" if f == "B" else None, [sel6], "the other search fold", "txt")
    tab.row("GP S006 held", ["S006", ("fold @0@", [sel6]), ("fold @0@ (held out)", [other]), gp, k1, g, p, q])
    tab.rule("bottom")
    for run, s in (("", s5), ("Rev", s6)):
        macro(f"pGP{run}Size", s.v("size", kind="int"))
        macro(f"pGP{run}Gens", s.v("gens", kind="int"))


def part_rlcf():
    tab = Table("tab_p12_rlcf.tex", "@{}lrrrrrrl@{}", 8)
    tab.rule("top")
    tab.span("RL header", r"\emph{(a) Verifier verdicts only: REINFORCE with kernel reward on $k$ samples per task "
                          r"(R:B, T6.4 hybrid)}")
    c1 = ["Run", "k", "Steps", "MLR", "p@1", "Kernel calls", "Cert rate", "-"]
    tab.head([r"Run", "$k$", "Steps", "MLR", "$p@1$", r"\shortstack[r]{Kernel calls\\(cumulative)}",
              r"\shortstack[r]{Certified\\rate}", ""], c1)
    tab.rule("mid")
    for chain in (("B034", "B035"), ("B040", "B041")):
        cum, kw = None, None
        for j, bid in enumerate(chain):
            r = BR(bid)
            k = SPEC(bid).v("train", "rl_k", kind="int")
            if j:
                check(f"{bid} continues {chain[j - 1]}", r.get("parent") == chain[j - 1] and k.x == kprev)
            kprev = k.x
            kw = f"pRLk{W(k.x)}" if k.x is not None else "pRLkUnknown"
            sfx = "Short" if j == 0 else ""
            calls = r.v("train", "rl", "kernel_calls", kind="int")
            cum = calls if cum is None else derive(lambda a, b: a + b, [cum, calls],
                                                   "cumulative kernel calls of the chain (parent + this segment)", "int")
            if j == len(chain) - 1:
                macro(kw + "K", k)
            st = macro(kw + sfx + "Steps", burst_step(bid))
            mlr = macro(kw + sfx + "MLR", r.v("eval", "R:B", "MLR"))
            p1 = macro(kw + sfx + "PAtOne", r.v("eval", "R:B", "p@1"))
            cc = macro(kw + sfx + "Calls", cum)
            cr = macro(kw + sfx + "CertRate", r.v("train", "rl", "certified_rate"))
            tab.row(f"RL {bid}", [f"{bid} (REINFORCE)", k, st, mlr, p1, cc, cr, ""])
    for bid, sfx in (("B002", "Short"), ("B004", "")):
        r = BR(bid)
        st = macro(f"pRLRef{sfx}Steps", burst_step(bid))
        mlr = macro(f"pRLRef{sfx}MLR", r.v("eval", "R:B", "MLR"))
        p1 = macro(f"pRLRef{sfx}PAtOne", r.v("eval", "R:B", "p@1"))
        tab.row(f"RL ref {bid}", [rf"{bid} ($\ell_V$, C1 chain)", "--", st, mlr, p1, "--", "--", ""])
    tab.rule("mid")
    tab.span("CF header", r"\emph{(b) Counterfactual objective at equal steps (R:B pairs: same $P,Q$, disjoint "
                          r"certified sets)}")
    c2 = ["Run", "Pairs", "Steps", "MLR", "Sens", "PairAcc", "BothCorrect", "T12.4 holds"]
    tab.head(["Run", "Pairs", "Steps", "MLR", "Sens", "PairAcc", "BothCorrect", r"\shortstack[l]{T12.4\\holds}"], c2)
    tab.rule("mid")
    C = ("eval", "R:B", "counterfactual")
    for bid, lab, w in (("B043", r"$\ell_V+\ell_{\mathrm{cf}}$", "Lcf"), ("B004", r"$\ell_V$, C1 chain", "Cone")):
        r = BR(bid)
        cells = [f"{bid} ({lab})", macro(f"pCF{w}NPairs", r.v(*C, "n_pairs", kind="int")),
                 macro(f"pCF{w}Steps", burst_step(bid)), macro(f"pCF{w}MLR", r.v("eval", "R:B", "MLR")),
                 macro(f"pCF{w}Sens", r.v(*C, "Sens")), macro(f"pCF{w}PairAcc", r.v(*C, "PairAcc")),
                 macro(f"pCF{w}BothCorrect", r.v(*C, "BothCorrect")),
                 derive(lambda b: "yes" if b is True else "no", [r.v(*C, "T12.4_holds", kind="txt")],
                        "stored T12.4 check (PairAcc <= 1/2 + Sens/2 and BothCorrect <= Sens)", "txt")]
        tab.row(f"CF {bid}", cells, c2)
    check("B043 trains with the counterfactual term (cf_weight > 0)", (BR("B043").get("train_cfg", "cf_weight") or 0) > 0)
    tab.rule("mid")
    tab.span("probe header", r"\emph{(c) Does training rediscover Theorem 6.4? R:B, plain scoring without pruning}")
    c3 = ["Proposer", "-", "-", "Plain MLR", "Top-1 excluded", "Mass excluded", "Uniform mass", "-"]
    tab.head(["Proposer", "", "", r"\shortstack[r]{Plain\\MLR}", r"\shortstack[r]{Top-1\\T6.4-excluded}",
              r"\shortstack[r]{Mass on\\T6.4-excluded}", r"\shortstack[r]{Uniform\\mass}", ""], c3)
    tab.rule("mid")
    pt = Src("bursts/results/probe_t64.json", load_json("bursts/results/probe_t64.json"))
    for key, w in (("zero-shot", "Zeroshot"), ("C1 fold-A (B006)", "Cone"), ("D1 distilled (B039)", "Done")):
        tab.row(f"probe {key}", [key, "", "", macro(f"pProbe{w}PlainMLR", pt.v(key, "plain_MLR")),
                                 macro(f"pProbe{w}TopExcluded", pt.v(key, "top1_is_T64_excluded")),
                                 macro(f"pProbe{w}MassExcluded", pt.v(key, "mass_on_T64_excluded")),
                                 pt.v(key, "uniform_reference_mass"), ""], c3)
    macro("pProbeUniformMass", pt.v("zero-shot", "uniform_reference_mass"))
    tab.rule("bottom")


# ======================================================================================= other cited numbers
BASE2_MODELS = {"random": "Random", "P0 (T6.4 + random)": "Pzero", "Z0H zero-shot LLM + T6.4": "Zzeroh",
                "C1 phase-1 LoRA + T6.4 (zero-shot on new families)": "Cone", "D1 phase-1 distilled LoRA + T6.4": "Done",
                "K1 count, fit p2 fold A": "Kone", "K2 stack, fit p2 fold A": "Ktwo",
                "K2 stack, fit p1+p2 fold A": "KtwoPOneTwo"}


def part_extras():
    st = Src("state.json", load_json("state.json"))
    for key, w in (("random", "Random"), ("Z0_zero_shot", "Zzero"), ("Z0_cm_profile_prompt", "ZzeroProfile"),
                   ("Z0_plus_T64_hard_prune", "Zzeroh"), ("P0_T64_random", "Pzero")):
        macro(f"pBaseRB{w}MLR", st.v("baselines_R_B", key))
    b6 = BR("B006")
    p0 = derive(lambda m, g: m + g, [b6.v("eval", "R:B", "MLR"), b6.v("eval", "R:B", "vs_incumbent", "gain")],
                "P0 MLR on R:B = B006 MLR + gain of B006 over P0 (same 1979 tasks)")
    check("state.json P0 baseline (3 decimals) agrees with B006 MLR + gain over P0",
          b6.get("eval", "R:B", "vs_incumbent", "incumbent") == "P0" and p0.x is not None
          and abs(round(p0.x, 3) - MACROS["pBaseRBPzeroMLR"].x) < 1e-9, f"{p0.x}")
    b2 = Src("bursts/results/baselines2.json", load_json("bursts/results/baselines2.json"))
    for mk, mw in BASE2_MODELS.items():
        if b2.get(mk) is None:
            problem("missing_key", f"{b2.rel} [{mk!r}]", "phase-2 baseline model missing")
            continue
        for sk in b2.get(mk):
            macro(f"pBaseTwo{mw}{word(sk)}MLR", b2.v(mk, sk, "MLR"))
            macro(f"pBaseTwo{mw}{word(sk)}PAtOne", b2.v(mk, sk, "p@1"))
    for mk in (b2.get() or {}):
        if mk not in BASE2_MODELS:
            problem("unmapped", f"{b2.rel} [{mk!r}]", "baseline model without a macro name")
    for sk in (b2.get("random") or {}):
        macro(f"pBaseTwo{word(sk)}N", b2.v("random", sk, "n", kind="int"))
        macro(f"pBaseTwo{word(sk)}Clusters", b2.v("random", sk, "clusters", kind="int"))
        check(f"baselines2 {sk}: every model scored the same items",
              all(b2.get(m, sk, "n") in (None, b2.get("random", sk, "n")) for m in BASE2_MODELS))
    # countermodel memory, phase 1 (K007 = fit fold A / evaluate fold B; reverse direction; K008 online)
    k7, k8 = BR("K007"), BR("K008")
    for arm, w in (("P0", "Pzero"), ("K1", "Kone"), ("K2", "Ktwo")):
        F = ("fitA_evalB", arm)
        macro(f"pMem{w}MLR", k7.v(*F, "MLR"))
        macro(f"pMem{w}MLRMem", k7.v(*F, "MLR_with_memory"))
        macro(f"pMem{w}PAtOneMem", k7.v(*F, "p@1_with_memory"))
        macro(f"pMem{w}Gain", k7.v(*F, "gain", kind="s3"))
        macro(f"pMem{w}Pr", k7.v(*F, "frac_pos"))
        macro(f"pMem{w}QTen", k7.v(*F, "q10", kind="s3"))
        macro(f"pMemRev{w}MLR", k7.v("fitB_evalA", arm, "MLR"))
        macro(f"pMemRev{w}MLRMem", k7.v("fitB_evalA", arm, "MLR_with_memory"))
        macro(f"pMemRev{w}Gain", k7.v("fitB_evalA", arm, "gain", kind="s3"))
        macro(f"pMemOnline{w}MLR", k8.v(*F, "MLR_online"))
        macro(f"pMemOnline{w}Gain", k8.v(*F, "gain_online", kind="s3"))
        check(f"K007 and K008 agree on the offline memory result for {arm}",
              all(k7.get(*F, x) == k8.get(*F, x) for x in ("MLR", "MLR_with_memory", "gain", "q10")))
    macro("pMemUnsoundAB", k7.v("fitA_evalB", "unsound_prunes", kind="int"))
    macro("pMemUnsoundBA", k7.v("fitB_evalA", "unsound_prunes", kind="int"))
    macro("pMemOnlineUnsound", derive(lambda *u: sum(u), [k8.v(f, a, "unsound_online", kind="int")
                                                         for f in ("fitA_evalB", "fitB_evalA") for a in ("P0", "K1", "K2")],
                                      "unsound prunes of the online memory, summed over both folds and base proposers",
                                      "int"))
    macro("pMemFracRefuted", k7.v("fitA_evalB", "frac_invalid_T64_survivors_refuted"))
    # K3 cross-fit at full precision from the burst files (K010_crossfit.json rounds to 4 decimals)
    cf = BR("K010_crossfit")
    for fk, w, bid, es in (("fold_A_to_B", "AToB", "K010", "R:B"), ("fold_B_to_A", "BToA", "K010x", "R:A")):
        r = BR(bid)
        check(f"K010_crossfit {fk} names run {bid}", cf.get(fk, "run") == bid)
        g = macro(f"pKthreeCrossfit{w}Gain", r.v("eval", es, "vs_incumbent", "gain", kind="s3"))
        macro(f"pKthreeCrossfit{w}QTen", r.v("eval", es, "vs_incumbent", "q10", kind="s3"))
        macro(f"pKthreeCrossfit{w}Pr", r.v("eval", es, "vs_incumbent", "frac_pos"))
        check(f"K010_crossfit {fk}: 4-decimal gain agrees with {bid}",
              None not in (g.x, cf.get(fk, "gain")) and abs(round(g.x, 4) - cf.get(fk, "gain")) < 1e-9)
    macro("pCrossfitBarGain", cf.v("bar", "gain", kind="f2"))
    macro("pCrossfitBarPr", cf.v("bar", "frac_pos", kind="f2"))
    # D1 vs C1 on the search splits; transfer cross-fits and the wrong-fold erratum
    b39, b7, b8, x3 = BR("B039"), BR("B007"), BR("B008"), BR("B039x3")
    macro("pDoneRBMLR", b39.v("eval", "R:B", "MLR"))
    macro("pConeRBMLR", b6.v("eval", "R:B", "MLR"))
    macro("pDoneTMLR", b39.v("eval", "T", "MLR"))
    macro("pConeTMLR", b7.v("eval", "T", "MLR"))
    macro("pConeFoldBTMLR", b8.v("eval", "T", "MLR"))
    macro("pDoneFoldBTMLR", x3.v("eval", "T", "MLR"))
    macro("pPzeroTMLR", derive(lambda m, g: m + g, [b7.v("eval", "T", "MLR"), b7.v("eval", "T", "vs_incumbent", "gain")],
                               "P0 MLR on WORD8 t-search = B007 MLR + gain of B007 over P0 (same 1006 tasks)"))
    p0b = (b8.get("eval", "T", "MLR") or 0) + (b8.get("eval", "T", "vs_incumbent", "gain") or 0)
    check("P0 on WORD8 t-search is identical from B007 and B008", abs(MACROS["pPzeroTMLR"].x - p0b) < 1e-9)
    for nm, bid in (("pConeTransferGainFoldA", "B007"), ("pConeTransferGainFoldB", "B008")):
        macro(nm, BR(bid).v("eval", "T", "vs_incumbent", "gain", kind="s3"))
    c39 = BR("B039_crossfit")
    for fk, w in (("fold_A_to_B", "AToB"), ("fold_B_to_A", "BToA")):
        macro(f"pDoneCrossfit{w}Gain", c39.v(fk, "gain", kind="s3"))
        macro(f"pDoneCrossfit{w}QTen", c39.v(fk, "q10", kind="s3"))
        macro(f"pDoneCrossfit{w}Pr", c39.v(fk, "frac_pos"))
    macro("pDoneCrossfitBToASameFoldGain",
          derive(lambda c, d: c - d, [b8.v("eval", "T", "MLR"), x3.v("eval", "T", "MLR")],
                 "same-fold comparison: MLR(C1 fold-B adapter, B008) - MLR(D1 fold-B adapter, B039x3) on WORD8 "
                 "t-search (difference of means; no same-fold paired bootstrap is stored)", "s3"))
    wrong_fold("B039x3", "T", "B007", "B008", "D1 transfer cross-fit (B039_crossfit.fold_B_to_A)",
               "pDoneCrossfitBToASameFoldGain")
    # longer training (C1 continued on fold A) and its cross-fit
    x6, c32 = BR("B032x6"), BR("B032_crossfit")
    macro("pLongTrainFoldBTMLR", x6.v("eval", "T", "MLR"))
    macro("pLongTrainRBMLR", BR("B033").v("eval", "R:B", "MLR"))
    macro("pLongTrainRBSteps", burst_step("B033"))
    for fk, w in (("fold_A_to_B", "AToB"), ("fold_B_to_A", "BToA")):
        macro(f"pLongTrainCrossfit{w}Gain", c32.v(fk, "gain", kind="s3"))
        macro(f"pLongTrainCrossfit{w}QTen", c32.v(fk, "q10", kind="s3"))
    macro("pLongTrainCrossfitBToASameFoldGain",
          derive(lambda c, d: c - d, [b8.v("eval", "T", "MLR"), x6.v("eval", "T", "MLR")],
                 "same-fold comparison: MLR(C1 fold-B adapter, B008) - MLR(fold-B longer training, B032x6) on WORD8 "
                 "t-search (difference of means)", "s3"))
    wrong_fold("B032x6", "T", "B007", "B008", "longer-training transfer cross-fit (B032_crossfit.fold_B_to_A)",
               "pLongTrainCrossfitBToASameFoldGain")
    b29 = BR("B029")
    macro("pZeroShotLargeTMLR", b29.v("eval", "T", "MLR"))
    macro("pZeroShotLargeGainVsCone", b29.v("eval", "T", "vs_incumbent", "gain", kind="s3"))
    macro("pZeroShotLargeModel", SPEC("B029").v("model", kind="txt"))


# ======================================================================================= benchmarks (Section 16)
def import_protected(name):
    """Import a protected module read-only (bytecode writing is disabled).  Used ONLY for generator constants and
    for the universes built by the public build_families*() functions; the task loaders (data.load_repair,
    data2.load_repair2, ...) are never called: they write caches under lab/cache and enumerate every pool, sealed
    included, before filtering."""
    if str(LAB) not in sys.path:
        sys.path.insert(0, str(LAB))
    mod = importlib.import_module(f"protected.{name}")
    _read(f"protected/{name}.py")
    return mod


def tex_text(s):
    """generator text -> LaTeX (only characters that occur in the protected generators' descriptions)."""
    assert "\\" not in s, s
    for a, b in (("{", r"\{"), ("}", r"\}"), ("->", r"$\to$"), ("<=", r"$\le$"), (">=", r"$\ge$"), ("<", "$<$"),
                 (">", "$>$"), ("*", r"$\cdot$"), ("_", r"\_"), ("%", r"\%"), ("&", r"\&"), ("#", r"\#")):
        s = s.replace(a, b)
    return s


def part_bench():
    fam1, fam2 = import_protected("families"), import_protected("families2")
    rt, d1, d2, fde = (import_protected(m) for m in ("repair_tasks", "data", "data2", "fde"))
    rows = [(1, n, "in-family") for n in fam1.TRAIN_FAMILIES] + [(1, n, "held out") for n in fam1.TRANSFER_FAMILIES] + \
           [(2, n, "in-family") for n in fam2.INFAMILY2] + [(2, n, "held out") for n in fam2.TRANSFER2]
    built = {1: fam1.build_families(), 2: fam2.build_families2()}
    src = {1: ("protected/families.py", "build_families()"), 2: ("protected/families2.py", "build_families2()")}
    tab = Table("tab_p12_families.tex", "@{}llp{2.25in}rrp{1.55in}@{}", 6, ragged=(2, 5))
    cols = ["Family", "Role", "Universe", "|U|", "Props", "Theory axiom"]
    tab.rule("top")
    tab.head(["Family", "Role", "Universe (generator text)", "$|U|$", "Props.", "Optional theory axiom"], cols)
    nprops = []
    for i, (ph, name, role) in enumerate(rows):
        if i == 0 or rows[i - 1][0] != ph:
            tab.rule("mid")
            tab.span(f"phase {ph}", (r"\emph{Phase @0@}", [V(ph, [(src[ph][0], "family lists")], None, "int")]))
        f = built[ph].get(name)
        if f is None:
            problem("missing_key", f"{src[ph][0]} {name}", "family named in the in-family/held-out lists is not built")
            continue
        k = f"{src[ph][1]}[{name!r}]"
        size = macro(f"pBench{word(name)}Size", V(len(f.structures), [(src[ph][0], k + ".structures (count)")],
                                                   "number of structures enumerated by the generator", "int"))
        npr = macro(f"pBench{word(name)}Props", V(len(f.props), [(src[ph][0], k + ".props (count)")], None, "int"))
        nprops.append(npr)
        uni = V(tex_text(f.universe_text), [(src[ph][0], k + ".universe_text")], None, "txt")
        ax = "; ".join(tex_text(t) for t, _ in f.axioms.values())
        axv = V(ax, [(src[ph][0], k + ".axioms")], None, "txt")
        tab.row(f"family {name}", [name, role, uni, size, npr, axv])
    tab.rule("bottom")
    check("every family has the same number of properties", len({v.x for v in nprops}) == 1)
    kp = macro("pBenchNProps", nprops[0])
    how = ("menu size K = 2 x (properties - |P| - 1): the candidates are both literals of every property that is "
           "neither in the premise P nor the conclusion's (repair_tasks.enumerate_tasks)")
    macro("pBenchMenuOne", derive(lambda k: 2 * (k - 2), [kp], how + "; |P| = 1", "int"))
    macro("pBenchMenuTwo", derive(lambda k: 2 * (k - 3), [kp], how + "; |P| = 2", "int"))
    macro("pBenchMinValid", V(rt.MIN_VALID, [("protected/repair_tasks.py", "MIN_VALID")], None, "int"))
    macro("pBenchMaxValid", V(rt.MAX_VALID, [("protected/repair_tasks.py", "MAX_VALID")], None, "int"))
    macro("pBenchFreshSetsOne", V(d1.N_FRESH_SETS, [("protected/data.py", "N_FRESH_SETS")], None, "int"))
    macro("pBenchFreshSetsTwo", V(d2.N_FRESH["fresh"], [("protected/data2.py", 'N_FRESH["fresh"]')], None, "int"))
    macro("pBenchTFreshSetsTwo", V(d2.N_FRESH["t-fresh"], [("protected/data2.py", 'N_FRESH["t-fresh"]')], None, "int"))
    S = fde.FDE_STREAM
    fs = ("protected/fde.py", "FDE_STREAM")
    macro("pFdeStreamEval", V(S["n_eval"], [(fs[0], fs[1] + '["n_eval"]')], None, "int"))
    macro("pFdeStreamEntail", V(S["n_entail"], [(fs[0], fs[1] + '["n_entail"]')], None, "int"))
    macro("pFdeExplosionRate", V(S["explosion_rate"], [(fs[0], fs[1] + '["explosion_rate"]')], None, "f1"))
    macro("pFdeEvalMaxDepth", V(max(S["eval_depths"]), [(fs[0], fs[1] + '["eval_depths"] (max)')], None, "int"))
    macro("pFdeEntailMaxDepth", V(S["entail_depth_max"], [(fs[0], fs[1] + '["entail_depth_max"]')], None, "int"))
    macro("pFdeNAtoms", V(len(fde.ATOMS), [("protected/fde.py", "ATOMS (count)")], None, "int"))
    st = Src("state.json", load_json("state.json"))
    m = re.match(r"\s*([\d,]+) exact tasks", str(st.get("phase2", "tasks") or ""))
    macro("pBenchTwoTasksRecorded", V(m.group(1) if m else None, [("state.json", ".phase2.tasks (leading count)")],
                                      "count as recorded in the lab state file (needs private enumeration to recompute)",
                                      "txt"))
    part_splits()


def part_splits():
    """evaluation and fresh-set sizes, all read from stored result/ledger files (no loader is called)."""
    tab = Table("tab_p12_splits.tex", "@{}lllrr@{}", 5)
    cols = ["Pool", "Content", "Use", "Items", "Clusters"]
    tab.rule("top")
    tab.head(["Pool", "Content", "Use", "Items", "Clusters"], cols)
    tab.rule("mid")
    tab.span("phase 1", r"\emph{Phase 1 (free pools: sizes of the stored evaluation sets)}")

    def ev(bid, es, nm):
        r = BR(bid)
        n = macro(f"pSplit{nm}N", r.v("eval", es, "n", kind="int"))
        c = macro(f"pSplit{nm}Clusters", r.v("eval", es, "vs_incumbent", "n_clusters", kind="int"))
        return n, c
    rows = [("search, fold A (R:A)", "repair, in-family", "training, cross-fit", ev("K010x", "R:A", "RA")),
            ("search, fold B (R:B)", "repair, in-family", "burst evaluation", ev("B006", "R:B", "RB")),
            ("t-search (T)", "repair, WORD8", "evaluation only", ev("B007", "T", "T")),
            ("FDE search, fold B (F:B)", "FDE (sample)", "burst evaluation", ev("F007", "F:B", "FB"))]
    for lab, what, use, (n, c) in rows:
        tab.row(f"split {lab}", [lab, what, use, n, c])
    def joined(vs):                                    # "a, b, c" with every number carried as a V
        return (", ".join(f"@{i}@" for i in range(len(vs))), vs)

    def use_text(labs):
        def uniq(xs):
            return [x + ("" if xs.count(x) == 1 else " twice" if xs.count(x) == 2 else " repeatedly")
                    for i, x in enumerate(xs) if x not in xs[:i]]
        conf = uniq([lab for lab, role in labs if role != "replication"])
        rep = uniq([lab for lab, role in labs if role == "replication"])
        return "; ".join(x for x in ("confirm " + ", ".join(conf) if conf else "",
                                     "replicate " + ", ".join(rep) if rep else "") if x)
    for track, sets, what in (("R", (0, 1, 2, 3), "repair"), ("T", (0, 1, 2), "repair, WORD8"), ("F", (0, 1), "FDE")):
        ids = [V(s, [(L1P, f"[track={track},set={s}].set")], None, "int") for s in sets]
        labs = [(L1_DESIGN[(track, s)][0], L1_DESIGN[(track, s)][2]) for s in sets]
        tab.row(f"fresh {track}", [(f"fresh {track}, sets @0@--@1@", [ids[0], ids[-1]]), what, use_text(labs),
                                   joined([MACROS[f"p{track}Set{W(s)}NItems"] for s in sets]),
                                   joined([MACROS[f"p{track}Set{W(s)}NClusters"] for s in sets])])
    tab.rule("mid")
    tab.span("phase 2", (r"\emph{Phase 2 (@0@ tasks in all pools, as recorded in the lab state file)}",
                         [MACROS["pBenchTwoTasksRecorded"]]))
    for key, lab, what, use in (("R2:A", "search, fold A (R2:A)", "repair, in-family", "training, mirror"),
                                ("R2:B", "search, fold B (R2:B)", "repair, in-family", "burst evaluation"),
                                ("T2", "t-search (T2)", "repair, held out", "evaluation only"),
                                ("T2:TERN5", "\\quad of which TERN5", "near family", ""),
                                ("T2:PART16", "\\quad of which PART16", "far family", "")):
        tab.row(f"split {key}", [lab, what, use, MACROS[f"pBaseTwo{word(key)}N"], MACROS[f"pBaseTwo{word(key)}Clusters"]])
    for tr in ("R2", "T2"):
        sets = [s for t, s in P2_ROWS if t == tr]
        recs = [ledger_rec(L2P, tr, s) for s in sets]
        lab = P2_ROWS[(tr, sets[0])][1][1]
        modes = [r.v("mode", kind="txt") for r in recs]
        tab.row(f"fresh {tr}", [(("fresh" if tr == "R2" else "t-fresh") + " " + tr + ", sets @0@--@1@",
                                 [recs[0].v("set", kind="int"), recs[-1].v("set", kind="int")]),
                                "repair" if tr == "R2" else "repair, held out",
                                (", ".join(f"@{i}@" for i in range(len(modes))) + " " + lab, modes),
                                joined([MACROS[f"p{word(tr)}Set{W(s)}NItems"] for s in sets]),
                                joined([MACROS[f"p{word(tr)}Set{W(s)}NClusters"] for s in sets])])
    tab.rule("bottom")


GATE_SYS = {"B006f3": "C1", "K001f": "K1", "F007f3": "F1", "K006f": "K2", "B032f6": "C1 trained longer",
            "B039f3": "D1", "K010f": "K3", "K201f": "K2 (phase-2 fit)", "P0": "P0", "Z0": "Z0 (zero-shot)"}


def part_gates():
    st = Src("state.json", load_json("state.json"))
    tab = Table("tab_p12_gates.tex", "@{}lllll@{}", 5)
    cols = ["Track", "Candidate", "System", "Incumbent", "Result"]
    tab.rule("top")
    tab.head(["Track", "Candidate", "System", "Compared with", "Select gate"], cols)
    for ph, path, used, total in ((1, "protected/ledger/select_queries.jsonl", ("select_budget", "used"), ("select_budget", "total")),
                                  (2, "protected/ledger2/select_queries.jsonl", ("phase2", "select_budget", "used"),
                                   ("phase2", "select_budget", "total"))):
        u = macro(f"pGate{W(ph)}Used", st.v(*used, kind="int"))
        t = macro(f"pGate{W(ph)}Total", st.v(*total, kind="int"))
        recs = load_jsonl(path)
        check(f"select ledger {path}: number of queries equals the recorded budget use", len(recs) == u.x)
        tab.rule("mid")
        tab.span(f"gates phase {ph}", (r"\emph{Phase @0@: @1@ of @2@ select queries used}",
                                       [V(ph, [(path, "phase")], None, "int"), u, t]))
        for j, r in enumerate(recs):
            inp = [(path, f"line {j + 1}")]
            cand, inc = r.get("candidate"), r.get("incumbent")
            if cand not in GATE_SYS or inc not in GATE_SYS:
                problem("unmapped", f"{path} line {j + 1}", f"no system label for {cand} / {inc}")
            tab.row(f"gate {ph}.{j + 1}", [V(r.get("track"), inp, None, "txt"), V(cand, inp, None, "txt"),
                                           GATE_SYS.get(cand, "?"), GATE_SYS.get(inc, inc), V(r.get("result"), inp, None, "txt")])
    tab.rule("bottom")


def part_params():
    """protocol parameters cited in the text (bars, bootstrap settings, budgets, recipe constants)."""
    st = Src("state.json", load_json("state.json"))
    g = Src("protected/gate_config.json", load_json("protected/gate_config.json"))
    for nm, key in (("Burst", "burst_bar"), ("Crossfit", "crossfit_bar"), ("Select", "select_bar")):
        macro(f"pBar{nm}Gain", st.v("tracks", "R", key, "gain", kind="f2"))
        macro(f"pBar{nm}Pr", st.v("tracks", "R", key, "frac_pos", kind="f2"))
        macro(f"pBarF{nm}Gain", st.v("tracks", "F", key, "gain", kind="f3"))
        check(f"{key} identical for tracks R, T, R2, T2",
              all(st.get("tracks", t, key) == st.get("tracks", "R", key) for t in ("T", "R2", "T2")))
    check("select bar of state.json equals gate_config bar and frac_pos",
          st.get("tracks", "R", "select_bar", "gain") == g.get("tracks", "R", "bar")
          and st.get("tracks", "R", "select_bar", "frac_pos") == g.get("frac_pos"))
    macro("pGateNBoot", g.v("n_boot", kind="int"))
    macro("pGateSeed", g.v("seed", kind="int"))
    macro("pBootSeed", V(BOOT_SEED, [(SELF, "BOOT_SEED")], "analysis parameter of this script (user specification; the "
                                                         "convention of bursts/results/pairwise_T2_*.json)", "int"))
    macro("pBootN", V(N_BOOT, [(SELF, "N_BOOT")], "analysis parameter of this script (user specification)", "int"))
    macro("pCILevelPct", V(round(CI_LEVEL * 100), [(SELF, "CI_LEVEL")], "analysis parameter of this script", "int"))
    macro("pFreshOneUsed", derive(lambda u: len(u), [st.v("fresh", "used", kind="txt")], "number of burned phase-1 "
                                  "fresh sets (state.json fresh.used)", "int"))
    macro("pFreshTwoUsed", derive(lambda u: len(u), [st.v("phase2", "fresh_used", kind="txt")], "number of burned "
                                  "phase-2 fresh sets (state.json phase2.fresh_used)", "int"))
    b6 = BR("B006")
    macro("pConeRank", b6.v("train_cfg", "r", kind="int"))
    macro("pConeAlpha", b6.v("train_cfg", "alpha", kind="int"))
    macro("pConeBatch", b6.v("train_cfg", "batch", kind="int"))
    macro("pConeLR", b6.v("train_cfg", "lr", kind="sci"))
    macro("pHybridBeta", SPEC("B006").v("hybrid", "t64_beta", kind="int"))
    b30 = BR("B030")
    macro("pChainCapStepsDone", b30.v("train", "steps_done", kind="int"))
    macro("pChainCapStepsPlanned", b30.v("train_cfg", "steps", kind="int"))
    macro("pRetNullTwoBfStepsPlanned", BR("F004").v("train_cfg", "steps", kind="int"))
    macro("pRetSegmentSteps", BR("F009").v("train_cfg", "steps", kind="int"))
    for k, w in (("fitA_evalB", "AB"), ("fitB_evalA", "BA")):
        prof = BR("K007").get(k, "memory_profiles") or {}
        macro(f"pMemProfiles{w}", V(sum(prof.values()) if prof else None,
                                    [("bursts/results/K007.json", f".{k}.memory_profiles (sum over families)")],
                                    "number of countermodel profiles in the memory", "int"))


# ======================================================================================= errata table (Section 17)
ERRATA_CAUSE_BY_MACRO = {"pCurveTransferSegFiveStep": "B030 stopped at its time cap before its planned steps, so every "
                                                       "later segment of the chain ends earlier than assumed in v1"}
ERRATA_CAUSE = (("other tail", "percentiles swapped: the v1 report printed the 90th percentile as $q_{10}$"),
                ("double rounding", "double rounding (the stored value was first rounded to four decimals)"),
                ("exact tie", "rounding tie of an exact value; this paper rounds half up"))


def part_errata():
    tab = Table("tab_p12_errata.tex", "@{}rp{1.95in}llp{2.35in}@{}", 5, ragged=(1, 4))
    cols = ["#", "Item", "Version 1", "This paper", "Cause"]
    tab.rule("top")
    tab.head([r"\#", "Item", "Version 1", "This paper", "Cause"], cols)
    tab.rule("mid")
    rows = []
    for p in PROBLEMS:
        if p["kind"] == "map_value_disagrees":
            cause = ERRATA_CAUSE_BY_MACRO.get(p["macro"]) or next(
                (c for key, c in ERRATA_CAUSE if key in p["detail"]), "value differs from the stored file")
            v1 = V(p["map_value"], [("lab/paper_tools/RESULTS_MAP_P12.md", p["where"])],
                   "value as printed in the version-1 lab report (quoted by the results map)", "txt")
            rows.append((tex_text(p["where"]), v1, MACROS[p["macro"]], cause))
    xs = {"D2c4x7": ("family-diversity fold-B cross-fit, gain", "pFamBAsRunGain", "pFamBDelta"),
          "B039x3": ("D1 transfer cross-fit, fold B$\\to$A", "pDoneCrossfitBToAGain", "pDoneCrossfitBToASameFoldGain"),
          "B032x6": ("longer-training transfer cross-fit, fold B$\\to$A", "pLongTrainCrossfitBToAGain",
                     "pLongTrainCrossfitBToASameFoldGain")}
    for p in PROBLEMS:
        if p["kind"] == "known_erratum":
            hit = next((v for k, v in xs.items() if k in p["where"]), None)
            if hit:
                rows.append((hit[0], MACROS[hit[1]], MACROS[hit[2]],
                             "as run, compared with the other fold's adapter (cross-fit runner bug, logged in the "
                             "notebook); this paper reports the same-fold difference of means"))
            elif "verdict" in p["where"]:
                rows.append(("phase-1 verdict field (all fresh records)", txt("NOT CONFIRMED", L1P, ".verdict"),
                             "recomputed", "ordering bug of the phase-1 ladder (Definition~\\ref{bp:D15.3})"))
        elif p["kind"] == "note" and "F004" in p["where"]:
            rows.append(("bf16 retention arm F004, training steps", MACROS["pRetNullTwoBfStepsPlanned"],
                         MACROS["pRetNullTwoBfSteps"], "time cap reached; planned steps not done"))
    for i, (item, a, b, cause) in enumerate(rows):          # items are LaTeX already (tex_text or hand-built)
        tab.row(f"erratum {i + 1}", [V(i + 1, [], "row number", "int"), item, a, b, cause])
    tab.rule("bottom")
    macro("pErrataN", V(len(rows), [("p12_sources.json", "problems")], "number of rows of the errata table", "int"))


# ======================================================================================= training curves
CHAINS = {"C1": ["B002", "B004", "B005", "B006"], "D1": ["B036", "B037", "B038", "B039"],
          "T": ["B007", "B030", "B031", "B032", "B033"]}


def part_curves():
    out = {}
    for name, ids in CHAINS.items():
        es = "T" if name == "T" else "R:B"
        mw = {"C1": "Cone", "D1": "Done", "T": "Transfer"}[name]
        pts = []
        for j, bid in enumerate(ids):
            check(f"{bid} is scored with T6.4 hybrid pruning", SPEC(bid).get("hybrid", "t64_beta") is not None)
            r = BR(bid)
            if r.get("parent") and j and r.get("train", "global_step_start") is not None:
                par = BR(r.get("parent")).get("train", "global_step_end")
                check(f"{bid} starts where its parent {r.get('parent')} ended",
                      r.get("train", "global_step_start") == par)
            x = macro(f"pCurve{mw}Seg{W(j + 1)}Step", burst_step(bid))
            y = macro(f"pCurve{mw}Seg{W(j + 1)}MLR", r.v("eval", es, "MLR"))
            pts.append((x, y))
        out[name] = pts
    b30 = BR("B030")
    if b30.get("train", "hit_time_cap"):
        problem("note", "bursts/results/B030.json .train",
                f"B030 hit the time cap after {b30.get('train', 'steps_done')} of {b30.get('train_cfg', 'steps')} steps, "
                f"so the stored global steps of B030-B033 are "
                f"{'/'.join(str(BR(b).get('train', 'global_step_end')) for b in CHAINS['T'][1:])}; the map, NOTEBOOK "
                "(01:58-02:01) and SESSION_REPORT assume full 100-step segments (463-763, '663 steps'); figures and "
                "macros use the stored steps")
    return out


# ======================================================================================= figures
INK, DARK, MID, LIGHT, PALE = "0.0", "0.25", "0.45", "0.70", "0.90"


def mpl_style():
    plt.rcParams.update({
        "font.family": "serif", "font.serif": ["cmr10"], "mathtext.fontset": "cm",
        "axes.formatter.use_mathtext": True, "axes.unicode_minus": True,
        "font.size": 8, "axes.labelsize": 8, "axes.titlesize": 8, "xtick.labelsize": 8, "ytick.labelsize": 8,
        "legend.fontsize": 7, "legend.frameon": False, "legend.handlelength": 2.0, "legend.handletextpad": 0.5,
        "legend.borderaxespad": 0.3, "legend.labelspacing": 0.3, "legend.columnspacing": 1.0,
        "axes.linewidth": 0.6, "axes.edgecolor": INK, "axes.labelcolor": INK, "text.color": INK,
        "xtick.color": INK, "ytick.color": INK, "xtick.major.width": 0.6, "ytick.major.width": 0.6,
        "xtick.minor.width": 0.4, "ytick.minor.width": 0.4, "xtick.major.size": 2.5, "ytick.major.size": 2.5,
        "xtick.minor.size": 1.5, "ytick.minor.size": 1.5, "lines.linewidth": 1.0, "lines.markersize": 3.5,
        "lines.markeredgewidth": 0.8, "axes.spines.top": False, "axes.spines.right": False,
        "axes.titlelocation": "left", "pdf.fonttype": 42, "figure.dpi": 100, "savefig.dpi": 300,
    })


def figpt(fig, series, x, y):
    e = {"series": series}
    for nm, v in (("x", x), ("y", y)):
        if isinstance(v, V):
            e[nm] = v.x
            e[nm + "_provenance"] = v.prov()
        else:
            e[nm] = v
    FIGDATA.setdefault(fig, []).append(e)


def save_fig(fig, name, preview):
    buf = io.BytesIO()
    fig.savefig(buf, format="pdf", metadata={"Creator": None, "Producer": None, "CreationDate": None})
    write_if_changed(FIG / name, buf.getvalue())
    if preview:
        fig.savefig(Path(preview) / (Path(name).stem + ".png"), format="png", dpi=220)
    plt.close(fig)


def fig_curves(cur, preview):
    name = "p12_training_curves.pdf"
    p0rb, p0t = MACROS["pBaseRBPzeroMLR"], MACROS["pPzeroTMLR"]
    fig, (a1, a2) = plt.subplots(2, 1, figsize=(3.3, 3.35), layout="constrained")
    styles = {"C1": dict(color=INK, marker="o", ls="-", label=r"C1: LoRA trained with $\ell_V$"),
              "D1": dict(color=MID, marker="s", ls="--", mfc="white", label=r"D1: $\ell_V$ + K2 distillation")}
    for nm in ("C1", "D1"):
        pts = [(x, y) for x, y in cur[nm] if None not in (x.x, y.x)]
        a1.plot([x.x for x, _ in pts], [y.x for _, y in pts], **styles[nm])
        for x, y in pts:
            figpt(name, f"(a) {nm} chain, R:B", x, y)
    a1.axhline(p0rb.x, color=LIGHT, lw=0.8, zorder=0)
    figpt(name, "(a) P0 reference line", "all", p0rb)
    a1.annotate("P0 (T6.4 + random)", xy=(1, p0rb.x), xycoords=("axes fraction", "data"), xytext=(0, -2),
                textcoords="offset points", ha="right", va="top", fontsize=7, color=DARK)
    a1.set_xticks(sorted({x.x for nm in ("C1", "D1") for x, _ in cur[nm] if x.x is not None}))
    a1.set_xlabel("global training step")
    a1.set_ylabel("MLR on R:B (fold B)")
    a1.set_title("(a) In-family repair, search fold B")
    a1.legend(loc="center right")
    pts = [(x, y) for x, y in cur["T"] if None not in (x.x, y.x)]
    a2.plot([x.x for x, _ in pts], [y.x for _, y in pts], color=INK, marker="o")
    for x, y in pts:
        figpt(name, "(b) C1 continued on fold A, WORD8 t-search", x, y)
    a2.axhline(p0t.x, color=LIGHT, lw=0.8, zorder=0)
    figpt(name, "(b) P0 reference line", "all", p0t)
    a2.annotate("P0 (T6.4 + random)", xy=(1, p0t.x), xycoords=("axes fraction", "data"), xytext=(0, -2),
                textcoords="offset points", ha="right", va="top", fontsize=7, color=DARK)
    a2.set_xticks([x.x for x, _ in pts])
    a2.set_xlabel("global training step")
    a2.set_ylabel("MLR on WORD8")
    a2.set_title("(b) C1 training continued: transfer to held-out WORD8")
    for a in (a1, a2):
        lo, hi = a.get_ylim()
        a.set_ylim(lo, hi + 0.04 * (hi - lo))
    save_fig(fig, name, preview)


def fig_scaling(pts, preview):
    name = "p12_scaling.pdf"
    pts = [p for p in pts if None not in (p[0].x, p[1].x, p[2].x)]
    fig, ax = plt.subplots(figsize=(3.3, 2.2), layout="constrained")
    n = [p[0].x for p in pts]
    ax.plot(n, [p[1].x for p in pts], color=INK, marker="o", label="K1: certification log-odds (count model)")
    ax.plot(n, [p[2].x for p in pts], color=MID, marker="s", ls="--", mfc="white", label=r"K2: stacked, trained with $\ell_V$")
    for p in pts:
        figpt(name, "K1", p[0], p[1])
        figpt(name, "K2", p[0], p[2])
    ax.set_xscale("log")
    ax.xaxis.set_major_locator(LogLocator(base=10, subs=(1.0, 2.0, 5.0)))
    ax.xaxis.set_major_formatter(ScalarFormatter())
    ax.xaxis.set_minor_formatter(NullFormatter())
    ax.set_ylim(bottom=0)
    ax.set_xlabel("certified training tasks (nested subsets of fold A, log scale)")
    ax.set_ylabel("MLR on R:B (fold B)")
    ax.legend(loc="upper right")
    save_fig(fig, name, preview)


def fig_fde(fd, preview):
    name = "p12_fde_depth.pdf"
    fig, ax = plt.subplots(figsize=(3.3, 2.6), layout="constrained")
    md = fd["maxd"].x
    if md is not None:
        ax.axvspan(0.5, md + 0.5, color=PALE, lw=0, zorder=0)
        ax.text((md + 1) / 2, 0.03, "trained\ndepths", ha="center", va="bottom", fontsize=7, color=DARK)
    fb = [(d, v) for d, v in fd["fb"] if v.x is not None]
    pr = [(d, v) for d, v in fd["probe"] if v.x is not None]
    zp = [(d, v) for d, v in fd["zprobe"] if v.x is not None]
    ax.plot([d.x for d, _ in fb], [v.x for _, v in fb], color=INK, marker="o", label="F1 on F:B (search fold B, not fresh)")
    ax.plot([d.x for d, _ in pr], [v.x for _, v in pr], color=INK, marker="o", mfc="white", ls=":",
            label="F1 on the depth probe")
    ax.plot([d.x for d, _ in zp], [v.x for _, v in zp], color=MID, marker="^", mfc="white", ls="none",
            label="zero-shot on the depth probe")
    for ser, lst in (("F1, F:B", fb), ("F1, depth probe", pr), ("zero-shot, depth probe", zp)):
        for d, v in lst:
            figpt(name, ser, d, v)
    if fb and pr:
        ax.axvline((max(d.x for d, _ in fb) + min(d.x for d, _ in pr)) / 2, color=LIGHT, lw=0.6)
    ds = sorted({d.x for d, _ in fb + pr + zp})
    ax.set_xticks(ds)
    ax.set_xlim(min(ds) - 0.5, max(ds) + 0.5)
    ax.set_ylim(0, 1.0)
    ax.set_xlabel("formula depth of value-evaluation items")
    ax.set_ylabel("accuracy")
    fig.legend(loc="outside upper center", ncol=1)
    save_fig(fig, name, preview)


def fig_retention(ret, preview):
    name = "p12_retention.pdf"
    fig, ax = plt.subplots(figsize=(3.3, 2.55), layout="constrained")
    n = len(ret)
    xs = [v.x for a in ret for v in (a["x"], a["hmax"], a["hmean"]) if v is not None and v.x]
    hs = []
    for i, a in enumerate(ret):
        y = n - 1 - i
        vals = [v.x for v in (a["x"], a["hmax"], a["hmean"]) if v is not None and v.x]
        if vals:
            ax.hlines(y, min(vals), max(vals), color=PALE, lw=2.0, zorder=0)
        lab = _arm_label(a).replace("\n", ", ")
        if a["x"] is not None and a["x"].x:
            hs.append(ax.plot(a["x"].x, y, ls="none", marker="o", color=INK, ms=4.5,
                              label=r"protected prompts $X_{\mathrm{old}}$: max") if i == 0 or not hs else
                      ax.plot(a["x"].x, y, ls="none", marker="o", color=INK, ms=4.5))
            figpt(name, f"{lab}: X_old max", "", a["x"])
        else:
            ax.annotate(r"no $X_{\mathrm{old}}$", xy=(min(xs), y), xytext=(0, 3), textcoords="offset points",
                        fontsize=6.5, color=MID, va="bottom")
        ax.plot(a["hmax"].x, y, ls="none", marker="s", mfc="white", mec=INK, ms=4.5)
        ax.plot(a["hmean"].x, y, ls="none", marker="^", mfc=LIGHT, mec=DARK, ms=4.5)
        figpt(name, f"{lab}: held-out max", "", a["hmax"])
        figpt(name, f"{lab}: held-out mean of per-prompt max", "", a["hmean"])
    from matplotlib.lines import Line2D
    handles = [Line2D([], [], ls="none", marker="o", color=INK, ms=4.5, label=r"protected prompts $X_{\mathrm{old}}$ (max)"),
               Line2D([], [], ls="none", marker="s", mfc="white", mec=INK, ms=4.5, label="held-out prompts (max)"),
               Line2D([], [], ls="none", marker="^", mfc=LIGHT, mec=DARK, ms=4.5,
                      label="held-out prompts (mean of per-prompt max)")]
    ax.set_xscale("log")
    if xs:
        ax.set_xlim(min(xs) / 2.5, max(xs) * 2.5)
    ax.set_yticks(range(n))
    ax.set_yticklabels([_arm_label(a) for a in reversed(ret)], fontsize=7)
    ax.set_ylim(-0.6, n - 0.4)
    ax.tick_params(axis="y", length=0)
    ax.spines["left"].set_visible(False)
    ax.set_xlabel(r"$\max\,|\Delta\,\mathrm{logit}|$ of the repair proposer (log scale)")
    fig.legend(handles=handles, loc="outside upper center", ncol=1)
    save_fig(fig, name, preview)


def fig_phase2(per_family, preview):
    name = "p12_phase2_transfer.pdf"
    arms = [("Pzero", "P0 (T6.4 + random)", dict(marker="s", mfc="white", mec=INK, ms=4.0)),
            ("Zzeroh", "untrained LLM + T6.4", dict(marker="^", mfc="white", mec=INK, ms=4.2)),
            ("Cone", "C1", dict(marker="D", mfc=LIGHT, mec=DARK, ms=3.4)),
            ("Done", "D1", dict(marker="o", mfc=INK, mec=INK, ms=4.0)),
            ("Coneshuf", "N1 (shuffled labels)", dict(marker="x", mec=MID, color=MID, ms=4.0))]
    sets = sorted({s for (tr, s, w, f) in per_family if tr == "T2"})
    fams = sorted({f for (tr, s, w, f) in per_family if tr == "T2"})
    fig, ax = plt.subplots(figsize=(3.3, 2.6), layout="constrained")
    offs = np.linspace(-0.28, 0.28, len(arms))
    xt, xl, base, centers = [], [], 0.0, []
    for s in sets:
        xs = [base + j for j in range(len(fams))]
        centers.append((s, (xs[0] + xs[-1]) / 2))
        for j, f in enumerate(fams):
            for (w, lab, sty), o in zip(arms, offs):
                v = per_family.get(("T2", s, w, f))
                if v is None or v.x is None:
                    continue
                ax.plot([xs[j] + o], [v.x], ls="none", **sty, label=lab if (s == sets[0] and j == 0) else None)
                figpt(name, f"set {s}, {lab}", f, v)
            xt.append(xs[j])
            xl.append(f)
        base = xs[-1] + 1.7
        if s != sets[-1]:
            ax.axvline(xs[-1] + 0.85, color=PALE, lw=0.8)
    ax.set_xticks(xt)
    ax.set_xticklabels(xl)
    ax.tick_params(axis="x", length=0)
    rec = {s: ledger_rec(L2P, "T2", s) for s in sets}
    for s, c in centers:
        ax.text(c, -0.16, f"fresh set {s} ({rec[s].get('mode')})", transform=ax.get_xaxis_transform(), ha="center",
                va="top", fontsize=7.5)
    ax.set_xlim(-0.6, base - 1.7 + 0.6)
    ax.set_ylabel("per-family MLR on fresh T2 items")
    fig.legend(loc="outside upper center", ncol=3)
    save_fig(fig, name, preview)


# ======================================================================================= map cross-check
# Values quoted in RESULTS_MAP_P12.md, used ONLY to cross-check the map against the stored files.
# (map row, value as printed, macro (or (count macro, n macro)), flagged as an erratum in the map, macro it may equal)
MAP_CLAIMS = [
    ("R:B baselines", "1.766", "pBaseRBRandomMLR", False, None),
    ("R:B baselines", "1.795", "pBaseRBZzeroMLR", False, None),
    ("R:B baselines", "1.839", "pBaseRBZzeroProfileMLR", False, None),
    ("R:B baselines", "1.228", "pBaseRBZzerohMLR", False, None),
    ("R:B baselines", "1.171", "pBaseRBPzeroMLR", False, None),
    ("C1 fresh R0", "0.550", "pRSetZeroConeMLR", False, None),
    ("C1 fresh R0 p@1", ".540", "pRSetZeroConePAtOne", False, None),
    ("C1 fresh R0 control P0", "1.193", "pRSetZeroPzeroMLR", False, None),
    ("C1 fresh R0 control Z0H", "1.214", "pRSetZeroZzerohMLR", False, None),
    ("C1 fresh R0 control N1", "1.167", "pRSetZeroConeshufMLR", False, None),
    ("C1 vs P0 gain", "0.643", "pRSetZeroGainConeOverPzero", False, None),
    ("C1 vs P0 Pr", "0.00", "pRSetZeroPrPzeroBetter", False, None),
    ("R set 0: lower decile of the gain of C1 over P0", "0.724", "pRSetZeroGainConeOverPzeroQTen", True, "pRSetZeroGainConeOverPzeroQNinety"),
    ("C1 vs P0 true q10 (map)", "0.559", "pRSetZeroGainConeOverPzeroQTen", False, None),
    ("K1 fresh R1", "0.106", "pRSetOneKoneMLR", False, None),
    ("K1 fresh R1 p@1", ".890", "pRSetOneKonePAtOne", False, None),
    ("K1 fresh R1 control C1", "0.455", "pRSetOneConeMLR", False, None),
    ("K1 fresh R1 shuffled", "1.303", "pRSetOneKoneshufMLR", False, None),
    ("K1 fresh R1 P0", "1.292", "pRSetOnePzeroMLR", False, None),
    ("K1 vs C1 gain", ".349", "pRSetOneGainKoneOverCone", False, None),
    ("R set 1: lower decile of the gain of K1 over C1", ".411", "pRSetOneGainKoneOverConeQTen", True, "pRSetOneGainKoneOverConeQNinety"),
    ("K1 vs C1 true q10 (map)", ".288", "pRSetOneGainKoneOverConeQTen", False, None),
    ("K2 fresh R2", "0.033", "pRSetTwoKtwoMLR", False, None),
    ("K2 fresh R2 p@1", ".958", "pRSetTwoKtwoPAtOne", False, None),
    ("K2 fresh R2 control K1", "0.064", "pRSetTwoKoneMLR", False, None),
    ("K2 fresh R2 shuffled", "1.229", "pRSetTwoKtwoshufMLR", False, None),
    ("K2 fresh R2 P0", "1.229", "pRSetTwoPzeroMLR", False, None),
    ("K2 vs K1 gain", ".031", "pRSetTwoGainKtwoOverKone", False, None),
    ("R set 2: lower decile of the gain of K2 over K1", ".043", "pRSetTwoGainKtwoOverKoneQTen", True, "pRSetTwoGainKtwoOverKoneQNinety"),
    ("K2 vs K1 true q10 (map)", ".020", "pRSetTwoGainKtwoOverKoneQTen", False, None),
    ("K2 replication R3", "0.042", "pRSetThreeKtwoMLR", False, None),
    ("K2 replication R3 p@1", ".954", "pRSetThreeKtwoPAtOne", False, None),
    ("K2 replication R3 K1", "0.098", "pRSetThreeKoneMLR", False, None),
    ("K2 replication R3 gain", "+.056", "pRSetThreeGainKtwoOverKone", False, None),
    ("K2 replication R3 K3", ".037", "pRSetThreeKthreeMLR", False, None),
    ("K2 replication R3 K3 gain", "+.005", "pRSetThreeGainKthreeOverKtwo", False, None),
    ("K2 replication R3 K3 Pr", ".73", "pRSetThreePrKthreeBetter", False, None),
    ("C1 transfer T0", ".995", "pTSetZeroConeMLR", False, None),
    ("C1 transfer T0 P0", "1.167", "pTSetZeroPzeroMLR", False, None),
    ("C1 transfer T0 gain", "+.172", "pTSetZeroGainConeOverPzero", False, None),
    ("C1 transfer T0 Pr", ".06", "pTSetZeroPrPzeroBetter", False, None),
    ("C1 transfer T1", "1.081", "pTSetOneConeMLR", False, None),
    ("C1 transfer T1 P0", "1.381", "pTSetOnePzeroMLR", False, None),
    ("C1 transfer T1 gain", "+.300", "pTSetOneGainConeOverPzero", False, None),
    ("C1 transfer T2", "1.264", "pTSetTwoConeMLR", False, None),
    ("C1 transfer T2 P0", "1.277", "pTSetTwoPzeroMLR", False, None),
    ("C1 transfer T2 gain", "+.013", "pTSetTwoGainConeOverPzero", False, None),
    ("C1 transfer T2 Pr", ".42", "pTSetTwoPrPzeroBetter", False, None),
    ("pooled transfer", "0.115", "pTPooledGain", False, None),
    ("pooled transfer SE", "0.052", "pTPooledSE", False, None),
    ("pooled transfer Q", "5.31", "pTPooledQ", False, None),
    ("F1 fresh F0", ".123", "pFSetZeroFoneErr", False, None),
    ("F1 fresh F0 zero-shot", ".649", "pFSetZeroZzeroErr", False, None),
    ("F1 fresh F0 N2", ".740", "pFSetZeroFoneshufErr", False, None),
    ("F1 fresh F1", ".122", "pFSetOneFoneErr", False, None),
    ("F1 fresh F1 zero-shot", ".664", "pFSetOneZzeroErr", False, None),
    ("F1 fresh F1 N2", ".735", "pFSetOneFoneshufErr", False, None),
    ("F1 on F:B acc", ".889", "pFSearchBFoneAcc", False, None),
    ("zero-shot accuracy on F:B (derived)", ".337", "pFSearchBZzeroAcc", False, None),
    ("F1 on F:B explosion", "45/45", ("pFSearchBFoneExplosionCorrect", "pFSearchBExplosionN"), False, None),
    ("F1 on F:B non-classical", "98/98", ("pFSearchBFoneNonclassicalCorrect", "pFSearchBNonclassicalN"), False, None),
    ("F1 on F:B depth 1", ".982", "pFSearchBFoneDepthOneAcc", False, None),
    ("F1 on F:B depth 2", ".896", "pFSearchBFoneDepthTwoAcc", False, None),
    ("F1 on F:B depth 3", ".782", "pFSearchBFoneDepthThreeAcc", False, None),
    ("F1 on F:B depth 4", ".743", "pFSearchBFoneDepthFourAcc", False, None),
    ("depth-5/6 probe d5", ".617", "pFProbeFoneDepthFiveAcc", False, None),
    ("depth-5/6 probe d6", ".585", "pFProbeFoneDepthSixAcc", False, None),
    ("depth-5/6 probe zero-shot", ".295", "pFProbeZzeroDepthFiveAcc", False, None),
    ("F cross-fit A->B", "+.552", "pFCrossfitAToBGain", False, None),
    ("F cross-fit B->A", "+.535", "pFCrossfitBToAGain", False, None),
    ("F2 acc", ".893", "pFSearchBFtwoAcc", False, None),
    ("F2 gain", "+.004", "pFtwoGainOverFone", False, None),
    ("F2 Pr", ".67", "pFtwoPrBetter", False, None),
    ("null-space 2 prompts X_old max", "2.3e-4", "pRetNullTwoXoldMax", False, None),
    ("null-space 2 prompts held-out mean", ".084", "pRetNullTwoHeldMeanMax", False, None),
    ("null-space 2 prompts certified", "95.2%", "pRetNullTwoCertified", False, None),
    ("null-space 2 prompts FDE", ".589", "pRetNullTwoFdeAcc", False, None),
    ("plain arm max (all prompts)", "1.93", "pRetPlainHeldMax", False, None),
    ("plain arm held-out mean", ".881", "pRetPlainHeldMeanMax", False, None),
    ("plain arm certified", "32.8%", "pRetPlainCertified", False, None),
    ("plain arm FDE", ".602", "pRetPlainFdeAcc", False, None),
    ("8-prompt arm X_old max", "1.1e-3", "pRetNullEightXoldMax", False, None),
    ("8-prompt arm held-out mean", ".013", "pRetNullEightHeldMeanMax", False, None),
    ("8-prompt arm certified", "100%", "pRetNullEightCertified", False, None),
    ("8-prompt arm FDE", ".501", "pRetNullEightFdeAcc", False, None),
    ("bf16 arm X_old max", ".104", "pRetNullTwoBfXoldMax", False, None),
    ("held-out n plain", "64", "pRetPlainHeldN", False, None),
    ("held-out n 8-prompt", "56", "pRetNullEightHeldN", False, None),
    ("held-out n bf16", "62", "pRetNullTwoBfHeldN", False, None),
    ("consolidation theta1 null 2", ".4486", "pConsNullTwoMLR", False, None),
    ("consolidation theta1 null 8", ".4534", "pConsNullEightMLR", False, None),
    ("consolidation theta1 plain", ".4800", "pConsPlainMLR", False, None),
    ("consolidation theta0", ".4544", "pConsThetaZeroMLR", False, None),
    ("consolidation delta null 2", "+.006", "pConsNullTwoDelta", False, None),
    ("consolidation delta null 8", "+.001", "pConsNullEightDelta", False, None),
    ("consolidation delta plain", "-.026", "pConsPlainDelta", False, None),
    ("scaling LOO error K1", ".056", "pScaleKoneLawLooErr", False, None),
    ("scaling LOO error K2", ".051", "pScaleKtwoLawLooErr", False, None),
    ("GP scorer held-out", ".1045", "pGPHeldMLR", False, None),
    ("GP scorer held-out K1", ".157", "pGPHeldKoneMLR", False, None),
    ("GP scorer held-out gain", "+.053", "pGPHeldGain", False, None),
    ("GP scorer reverse", "+.027", "pGPRevHeldGain", False, None),
    ("memory P0", "1.171", "pMemPzeroMLR", False, None),
    ("countermodel memory: MLR of P0 with memory", ".850", "pMemPzeroMLRMem", True, None),
    ("memory K2", ".111", "pMemKtwoMLR", False, None),
    ("memory K2 with memory", ".062", "pMemKtwoMLRMem", False, None),
    ("memory K2 gain", "+.049", "pMemKtwoGain", False, None),
    ("memory K2 q10", ".040", "pMemKtwoQTen", False, None),
    ("memory unsound prunes", "0", "pMemUnsoundAB", False, None),
    ("K3 cross-fit A->B", "+.0555", "pKthreeCrossfitAToBGain", False, None),
    ("K3 cross-fit B->A", "+.046", "pKthreeCrossfitBToAGain", False, None),
    ("RL k=4", "1.178", "pRLkFourMLR", False, None),
    ("RL k=16", ".815", "pRLkSixteenMLR", False, None),
    ("RL k=4 kernel calls B034+B035", "5216", "pRLkFourCalls", False, None),
    ("counterfactual Sens", ".952", "pCFLcfSens", False, None),
    ("counterfactual Sens C1", ".524", "pCFConeSens", False, None),
    ("T6.4 probe zero-shot top-1", ".593", "pProbeZeroshotTopExcluded", False, None),
    ("T6.4 probe C1 top-1", ".125", "pProbeConeTopExcluded", False, None),
    ("D1 vs C1 R:B", ".419", "pDoneRBMLR", False, None),
    ("D1 vs C1 R:B (C1)", ".468", "pConeRBMLR", False, None),
    ("D1 vs C1 WORD8", "1.064", "pDoneTMLR", False, None),
    ("D1 vs C1 WORD8 (C1)", "1.119", "pConeTMLR", False, None),
    ("D1 transfer cross-fit A->B", "+.055", "pDoneCrossfitAToBGain", False, None),
    ("D1 transfer cross-fit B->A (as run)", "+.088", "pDoneCrossfitBToAGain", False, None),
    ("D1 transfer cross-fit: same-fold gain (approximate in v1)", "+.098", "pDoneCrossfitBToASameFoldGain", False, None),
    ("longer training best t-search", ".876", "pCurveTransferSegFourMLR", False, None),
    ("longer training fold B", "1.022", "pLongTrainFoldBTMLR", False, None),
    ("zero-shot 1.7B", "1.276", "pZeroShotLargeTMLR", False, None),
    ("R2 fresh 0 K2", ".082", "pRTwoSetZeroKtwoMLR", False, None),
    ("R2 fresh 0 P0", "1.177", "pRTwoSetZeroPzeroMLR", False, None),
    ("R2 fresh 0 gain", "+1.095", "pRTwoSetZeroPrimaryGain", False, None),
    ("R2 fresh 0 q10", "1.046", "pRTwoSetZeroPrimaryQTen", False, None),
    ("R2 fresh 0 K1p2", ".126", "pRTwoSetZeroKoneMLR", False, None),
    ("R2 fresh 1 K2", ".071", "pRTwoSetOneKtwoMLR", False, None),
    ("R2 fresh set 1: MLR of P0", "1.172", "pRTwoSetOnePzeroMLR", True, None),
    ("T2 fresh 0 D1", ".976", "pTTwoSetZeroDoneMLR", False, None),
    ("T2 fresh 0 P0", "1.247", "pTTwoSetZeroPzeroMLR", False, None),
    ("T2 fresh 0 gain", "+.271", "pTTwoSetZeroPrimaryGain", False, None),
    ("T2 fresh 0 q10", ".212", "pTTwoSetZeroPrimaryQTen", False, None),
    ("T2 fresh 0 C1", "1.123", "pTTwoSetZeroConeMLR", False, None),
    ("T2 fresh 0 Z0H", "1.089", "pTTwoSetZeroZzerohMLR", False, None),
    ("T2 fresh 0 N1", "1.462", "pTTwoSetZeroConeshufMLR", False, None),
    ("T2 fresh 1 D1", ".958", "pTTwoSetOneDoneMLR", False, None),
    ("T2 fresh 1 P0", "1.207", "pTTwoSetOnePzeroMLR", False, None),
    ("T2 fresh 1 gain", "+.249", "pTTwoSetOnePrimaryGain", False, None),
    ("T2 fresh 1 Z0H", "1.105", "pTTwoSetOneZzerohMLR", False, None),
    ("T2 fresh 1 C1", "1.107", "pTTwoSetOneConeMLR", False, None),
    ("T2 fresh 1 N1", "1.394", "pTTwoSetOneConeshufMLR", False, None),
    ("D1 vs untrained set 0", "+.113", "pTTwoSetZeroPairDoneOverZzerohAllGain", False, None),
    ("D1 vs untrained set 0 Pr", ".989", "pTTwoSetZeroPairDoneOverZzerohAllPr", False, None),
    ("D1 vs untrained set 0 PART16", "+.158", "pTTwoSetZeroPairDoneOverZzerohPartSixteenGain", False, None),
    ("D1 vs untrained set 0 TERN5", "+.026", "pTTwoSetZeroPairDoneOverZzerohTernFiveGain", False, None),
    ("D1 vs C1 set 0", "+.147", "pTTwoSetZeroPairDoneOverConeAllGain", False, None),
    ("T2 fresh set 1: gain of D1 over the untrained LLM", "+.148", "pTTwoSetOnePairDoneOverZzerohAllGain", False, None),
    ("D1 vs untrained set 1 q10", ".075", "pTTwoSetOnePairDoneOverZzerohAllQTen", False, None),
    ("D1 vs untrained set 1 PART16", "+.167", "pTTwoSetOnePairDoneOverZzerohPartSixteenGain", False, None),
    ("D1 vs untrained set 1 TERN5", "+.124", "pTTwoSetOnePairDoneOverZzerohTernFiveGain", False, None),
    ("D1 vs C1 set 1", "+.150", "pTTwoSetOnePairDoneOverConeAllGain", False, None),
    ("D1 vs untrained set 1, L2 seed-7 q10", ".071", "pTTwoSetOneGateDoneOverZzerohQTen", False, None),
    ("family diversity fold A, 363 steps, 8 fam", "1.187", "pFamAEqualPhaseOneTwoMLR", False, None),
    ("family diversity fold A, 363 steps, D1", "1.059", "pFamAEqualPhaseOneMLR", False, None),
    ("family diversity fold A, 763 steps, 8 fam", ".970", "pFamALongPhaseOneTwoMLR", False, None),
    ("family diversity fold A, 763 steps, D1", "1.021", "pFamALongPhaseOneMLR", False, None),
    ("family diversity fold A, 763 steps, delta", "+.052", "pFamALongDelta", False, None),
    ("family diversity fold A, delta PART16", "+.102", "pFamALongDeltaPartSixteen", False, None),
    ("family diversity fold A, delta TERN5", "-.027", "pFamALongDeltaTernFive", False, None),
    ("family diversity fold B, 8 fam", "1.055", "pFamBPhaseOneTwoMLR", False, None),
    ("family diversity, fold B: MLR of D1 (T201x)", ".942", "pFamBPhaseOneMLR", False, None),
    ("family diversity fold B, delta", "-.114", "pFamBDelta", False, None),
    ("family diversity fold B, as-run", "+.004", "pFamBAsRunGain", False, None),
    ("curves: C1 chain steps", "79", "pCurveConeSegOneStep", False, None),
    ("curves: C1 chain steps", "163", "pCurveConeSegTwoStep", False, None),
    ("curves: C1 chain steps", "263", "pCurveConeSegThreeStep", False, None),
    ("curves: C1 chain steps", "363", "pCurveConeSegFourStep", False, None),
    ("curves: WORD8 transfer chain start", "363", "pCurveTransferSegOneStep", False, None),
    ("WORD8 transfer chain: last global step", "763", "pCurveTransferSegFiveStep", False, None),
]


def check_claims():
    for row, shown, target, flagged, alt in MAP_CLAIMS:
        name = f"map value '{shown}' ({row})"
        if isinstance(target, tuple):
            a, b = (MACROS.get(t) for t in target)
            if a is None or b is None or None in (a.x, b.x):
                problem("map_value_unverifiable", row, f"{shown}: macros {target} missing")
                continue
            stored = f"{a.plain()}/{b.plain()}"
            check(name, stored == shown, f"stored {stored}", kind="map_value_disagrees")
            continue
        v = MACROS.get(target)
        if v is None or v.x is None:
            problem("map_value_unverifiable", row, f"{shown}: macro \\{target} missing or n/a")
            continue
        s = shown.strip()
        if s.endswith("%"):
            ref = Decimal(s[:-1])
            got = (_dec(v.x) * 100).quantize(Decimal(1).scaleb(ref.as_tuple().exponent), rounding=ROUND_HALF_UP)
            ok, got_s = got == ref, f"{got}%"
        elif "e" in s.lower():
            got_s = fmt(v.x, "sci")[1]
            ok = Decimal(got_s) == Decimal(s)
        else:
            ref = Decimal(s)
            nd = max(0, -ref.as_tuple().exponent)
            got = _q(v.x, nd)
            ok, got_s = got == ref, str(got)
        CHECKS.append({"check": name, "ok": ok, "detail": f"stored {v.x!r} -> {got_s}"})
        if ok:
            continue
        detail = f"map shows {shown}; stored {v.x!r} rounds to {got_s} at the map's precision (macro \\{target} = {v.plain()})"
        if not s.endswith("%") and "e" not in s.lower():
            d = _dec(v.x)
            if d == d.quantize(Decimal(1).scaleb(-(nd + 1))) and int(d.scaleb(nd + 1)) % 10 == 5:
                detail += f"; the stored value {d} is an exact tie at {nd} decimals (this script rounds half up)"
            elif _q(float(_q(v.x, nd + 1)), nd) == ref:
                detail += f"; the map value is a double rounding (first to {nd + 1} decimals: {_q(v.x, nd + 1)})"
        if alt and MACROS.get(alt) is not None and MACROS[alt].x is not None and not s.endswith("%"):
            if _q(MACROS[alt].x, nd) == ref:
                detail += f"; it equals \\{alt} ({MACROS[alt].plain()}), i.e. the other tail of the bootstrap"
        problem("map_value_disagrees", row, detail, map_value=shown, stored=v.x, stored_at_map_precision=got_s,
                macro=target, flagged_in_map=flagged)


PROSE_ONLY = [
    {"item": "phase-1 R:B baseline p@1 (random, zero-shot, P0)", "prose": "SESSION_REPORT table",
     "note": "state.json baselines_R_B stores MLR only"},
    {"item": "zero-shot MLR on WORD8", "prose": "1.964"},
    {"item": "FDE zero-shot error quoted in prose", "prose": ".304",
     "note": "no stored file; the zero-shot F:B accuracy IS derivable and is given as macro pFSearchBZzeroAcc"},
    {"item": "zero-shot explosion probes and non-classical entailments", "prose": "0/45 and 0/98",
     "note": "zero-shot per-slice F:B accuracies are not stored"},
    {"item": "Lemma S1/S2 numeric checks", "prose": "300k adversarial distributions with 0 violations; K1 tightness "
     "92.4% exact, mean log-gap 0.09 (paper bound 0.87, 19.5%); C1 tightness 45-64%, log-gap 0.26-0.40 (paper 0.96-1.09)"},
    {"item": "S002.json references_fresh.sharp_full.violations", "prose": "594",
     "note": "pre-fix rounding bug, not a result: do not cite"},
    {"item": "S005 (GP scorer) Pr and q10 on the held-out fold", "prose": "P>0 1.00, q10 +0.041"},
    {"item": "countermodel-memory gain versus training-data size", "prose": "+.124 at 390 tasks -> +.022 at 3,056; "
     "about +.005 on fresh data"},
    {"item": "R2 countermodel-memory results", "prose": "+.073 at 2.9k training tasks, per-family values, power check "
     "about +.025"},
    {"item": "family-diversity Pr / q10 for the fold-A 763-step comparison", "prose": "Pr 0.99 (all), Pr 1.00 (PART16)",
     "note": "no matched paired bootstrap is stored; the table shows means only for that row"},
    {"item": "consolidation q10/q90", "prose": "q10 +0.002 / -0.003 (null-space arms), q90 -0.015 (plain)"},
    {"item": "benchmark sizes and pools", "prose": "12,629 / 21,917 tasks; 50k FDE items; pool splits"},
    {"item": "library versions, steps/s", "prose": "SESSION_REPORT / NOTEBOOK"},
    {"item": "Lean compile status of EffortSharp.lean", "prose": "compiles, no sorry"},
    {"item": "verifier budget of l_V per task", "prose": "about 21 kernel calls per task (NOTEBOOK 02:02)"},
]


# ======================================================================================= outputs
CHANGED: list = []


def write_if_changed(path: Path, data: bytes):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists() and path.read_bytes() == data:
        return False
    path.write_bytes(data)
    CHANGED.append(path.relative_to(LATEX).as_posix())
    return True


def write_text(path: Path, s: str, ascii_only=True):
    if ascii_only and not s.isascii():
        bad = sorted({c for c in s if not c.isascii()})
        raise ValueError(f"{path.name}: non-ASCII characters {bad}")
    return write_if_changed(path, s.encode("utf-8"))


def numbers_tex():
    out = [f"% p12_numbers.tex -- GENERATED by {SELF}; do not edit.",
           "% Every value is read (or derived by a stated formula) from a stored result file; provenance per macro in",
           "% p12_sources.json.  Rounding: half-up from the stored value; gains carry an explicit sign.", ""]
    for nm, v in MACROS.items():
        src = "; ".join(f"{s} {k}" for s, k in v.inputs[:2]) + (" ..." if len(v.inputs) > 2 else "")
        out.append(f"\\newcommand{{\\{nm}}}{{{v.tex()}}}% {src}" if src else f"\\newcommand{{\\{nm}}}{{{v.tex()}}}%")
    return "\n".join(out) + "\n"


def sources_json():
    def mac(v):
        return {"value": v.plain(), "latex": v.tex(), "raw": v.x if not isinstance(v.x, (dict, list)) else None, **v.prov()}
    return {
        "generator": SELF,
        "map": "lab/paper_tools/RESULTS_MAP_P12.md",
        "conventions": {
            "gain": "gain > 0 means the first-named system (the row's system, or 'new over arm') has lower loss",
            "phase1_percentiles": "L1 stores vs_inc_q10/q90 of mean(incumbent - arm) with the NEW system stored as "
                                  "'incumbent' (erratum 00:35); gains are -vs_inc_gain and their 10th/90th percentiles "
                                  "are -vs_inc_q90 / -vs_inc_q10",
            "phase1_acceptance": "recomputed: gain >= bar (gate_config.json tracks.<T>.bar) and Pr[previous incumbent "
                                 "better] <= 1 - frac_pos (gate_config.json frac_pos)",
            "phase2_bootstrap": f"protected.metric.cluster_paired_bootstrap, {N_BOOT} resamples, seed {BOOT_SEED}; 95% "
                                "CI = 2.5/97.5 percentiles of the same resamples (replayed and verified identical); "
                                "L2's own stored values use the gate seed and are reproduced exactly as a check",
            "rounding": "half-up on the stored decimal (repr) value; 3 decimals for MLR, errors, accuracies, gains and "
                        "probabilities; 4 decimals for the consolidation table; retention drifts below 0.01 in "
                        "scientific notation with 2 significant digits; percentages with 1 decimal",
        },
        "inputs_sha256": dict(sorted(INPUTS.items())),
        "macros": {nm: mac(v) for nm, v in MACROS.items()},
        "tables": {fn: t.cells for fn, t in TABLES.items()},
        "figures": FIGDATA,
        "checks": CHECKS,
        "problems": PROBLEMS,
        "prose_only": PROSE_ONLY,
    }


ARTIFACTS = [  # (file, item of the request, content, paper anchor)
    ("gen/tab_p12_families.tex", "Sec. 16", "benchmark families: universe (generator text), |U| and property counts "
     "computed from the public generators, theory axiom", "Section 16 (Def. 6.3 instances)"),
    ("gen/tab_p12_splits.tex", "Sec. 16", "pool/evaluation-set and fresh-set sizes read from stored result files; phase-2 "
     "total as recorded in state.json", "Section 16, Section 15 (splits)"),
    ("gen/tab_p12_gates.tex", "Sec. 17", "every select-gate query of phases 1-2 (PASS/FAIL) from the select ledgers",
     "Section 17, Def. 15.3"),
    ("gen/tab_p12_errata.tex", "Sec. 17", "errata relative to the version-1 lab report (generated from 'problems')",
     "Section 17"),
    ("gen/tab_p12_r_fresh.tex", "(a)", "phase-1 R track: fresh confirmations sets 0-3 with controls, correctly "
     "oriented q10/q90 and recomputed acceptance", "Sec. 6 (Thm. 6.4 hybrid pruning), Sec. 12 (D12.8 l_V, T12.3 effort), "
     "Sec. 10 (fresh-data certification)"),
    ("gen/tab_p12_t_fresh.tex", "(b)", "phase-1 T track (WORD8 transfer) sets 0-2 + inverse-variance pooled gain",
     "Conj. C14.2 (transfer to held-out targets), Sec. 14"),
    ("gen/tab_p12_f_fresh.tex", "(c)", "F track fresh F0/F1 errors with controls and recomputed acceptance",
     "Sec. 5 (Def. 5.1, T5.2)"),
    ("gen/tab_p12_f_slices.tex", "(c)", "F:B slices (search fold B, NOT fresh), depth-5/6 probe, F cross-fit, F2",
     "Sec. 5 (T5.2: no explosion; compositional depth generalisation)"),
    ("gen/tab_p12_retention.tex", "(d)", "retention arms: plain / null-space 2 prompts / 8 prompts / bf16",
     "Sec. 11 (T11.7 exact retention, T11.9 margin certificate), Sec. 13, Conj. C14.4"),
    ("gen/tab_p12_consolidation.tex", "(e)", "consolidation: theta_0 vs theta_1 MLR deltas and FDE accuracy",
     "Sec. 12 (D12.6 consolidation gates), Conj. C14.3/C14.4"),
    ("gen/tab_p12_phase2.tex", "(f)", "phase-2 R2/T2 fresh set 0 (confirm) and set 1 (replicate), all arms, "
     "re-bootstrapped 95% CIs vs P0", "Conj. C14.2, Sec. 10"),
    ("gen/tab_p12_phase2_pairwise.tex", "(f)", "T2 pairwise secondary endpoints (D1 vs untrained LLM, D1 vs C1, per "
     "family), re-bootstrapped", "Conj. C14.2"),
    ("gen/tab_p12_famdiv.tex", "(g)", "family-diversity C2 comparison, fold A and fold B (cross-fit)", "Conj. C14.2"),
    ("gen/tab_p12_scaling.tex", "(h)", "data scaling S009 rows + failed power-law validation",
     "Sec. 12 (T12.3; effort vs certified data), Sec. 14"),
    ("gen/tab_p12_gp.tex", "(h)", "GP-discovered scorer S005/S006 (selection vs held-out folds)", "Sec. 12 (S track)"),
    ("gen/tab_p12_rlcf.tex", "(h)", "RL from verdicts (B034/B035, B040/B041), counterfactual objective (B043 vs B004), "
     "T6.4 probe", "Sec. 12 (D12.8 RL and l_cf objectives, T12.4), Sec. 6 (Thm. 6.4)"),
    ("fig/p12_training_curves.pdf", "(i)", "eval MLR vs global step: C1 and D1 chains on R:B; C1 continued on WORD8",
     "Sec. 12 (D12.8), Conj. C14.2"),
    ("fig/p12_scaling.pdf", "(ii)", "S009 K1/K2 MLR vs certified training tasks (log x)", "Sec. 12 (T12.3), Sec. 14"),
    ("fig/p12_fde_depth.pdf", "(iii)", "FDE accuracy by depth 1-6 (F007 on F:B + depth probe; zero-shot where stored)",
     "Sec. 5"),
    ("fig/p12_retention.pdf", "(iv)", "max |delta logit| per retention arm (log axis)", "Sec. 11 (T11.7, T11.9), Sec. 13"),
    ("fig/p12_phase2_transfer.pdf", "(v)", "per-family MLR on T2 fresh sets 0 and 1 for P0, Z0H, C1, D1, N1",
     "Conj. C14.2"),
    ("gen/p12_numbers.tex", "1", "\\newcommand macros for every number the text may cite", "all"),
    ("gen/p12_sources.json", "2", "provenance of every macro / table cell / plotted point; checks; problems; prose_only",
     "all"),
]


def readme():
    kinds = {}
    for p in PROBLEMS:
        kinds[p["kind"]] = kinds.get(p["kind"], 0) + 1
    L = ["# Phase-1/2 empirical artifacts (generated)", "",
         f"Generated by `{SELF}` from stored result files only (map: `lab/paper_tools/RESULTS_MAP_P12.md`). "
         "Do not edit by hand. Rebuild from `lab/`:", "",
         "    C:\\Users\\dimen\\mdtools\\venv-lab\\Scripts\\python.exe -B paper_tools\\make_p12_artifacts.py --test-compile",
         "", "In the paper: the tables use only `tabular`, `\\multicolumn` and the rule names `\\toprule`/`\\midrule`/"
         "`\\bottomrule` (booktabs names; the paper preamble must define them, e.g. as `\\hline` variants as the test "
         "document does); figures need `graphicx`. `\\input{gen/p12_numbers}`, then `\\input{gen/tab_p12_...}` "
         "inside a `table` float (captions are the author's) and `\\includegraphics{fig/p12_...}` at natural size "
         "(3.3 in wide).", "", "## Artifacts", "", "| File | Request item | Content | Supports (paper anchor) |",
         "|---|---|---|---|"]
    for f, item, what, anchor in ARTIFACTS:
        L.append(f"| `{f}` | {item} | {what} | {anchor} |")
    L += ["", "Also `gen/_test/test.tex`: standalone offline compile test (all tables, figures and macros; plain LaTeX + "
          "graphicx only, booktabs rules mapped to `\\hline`, 7 in text width as in the paper; compiled with "
          "`tectonic -X compile -C`, i.e. cached resources only, no download).", "",
          "## Reading the tables", "",
          "- *Gain*: mean paired loss reduction of the first-named system (phase 1: the new system over the row's arm; "
          "phase 2: the row's arm over P0; pairwise: first over second). Positive = first-named system better.",
          "- Phase 1 (`tab_p12_r/t/f_fresh`): $q_{10}$/$q_{90}$ are the stored cluster-bootstrap percentiles, sign-flipped "
          "into this orientation (the ledger stores incumbent-minus-arm with the new system as 'incumbent'). "
          "$\\Pr[\\text{arm better}]$ is the stored `vs_inc_frac_pos`. *Accept* = gain >= `\\pGateBarR` (T: `\\pGateBarT`, F: "
          "`\\pGateBarF`) and Pr[previous incumbent better] <= 1 - `\\pGatePrMin`, recomputed because the stored verdict is "
          "unusable.",
          "- Phase 2 (`tab_p12_phase2*`): 95% intervals and Pr are recomputed from the stored per-item losses with "
          "`protected.metric.cluster_paired_bootstrap` (2000 resamples, seed 0); the ledger's gate-seed values are "
          "reproduced bit-exactly as a check and are available as `\\p...PrimaryGain/QTen/QNinety`.",
          "- `tab_p12_f_slices`: the dagger marks the derived zero-shot F:B accuracy (1 - (F1 error + F1 gain over Z0)).",
          "- `tab_p12_famdiv`: Delta = MLR(D1 recipe) - MLR(D2, more families); positive favours more families. "
          "Only the equal-step fold-A row has a stored matched bootstrap.",
          "- `tab_p12_consolidation`: 4 decimals because the deltas are of order 0.001.", "",
          "## Macros", "",
          f"{len(MACROS)} macros, letters only: `\\p<Track><Set><System><Quantity>` "
          "(e.g. `\\pRSetZeroConeMLR`, `\\pRSetZeroGainConeOverPzeroQTen`, `\\pTTwoSetOnePairDoneOverZzerohAllGain`). "
          "Systems: Pzero = P0, Zzeroh = zero-shot LLM + T6.4, Zzero = zero-shot (FDE), Cone/Done = C1/D1, "
          "Kone/Ktwo/Kthree = K1/K2/K3, Fone/Ftwo = F1/F2, *shuf = shuffled-label negative control. "
          "Quantities: MLR, Err, Acc, PAtOne, Gain, QTen, QNinety, Lo/Hi (95% CI), Pr, NItems, NClusters. "
          "Each macro's source file, key path and derivation: `p12_sources.json[\"macros\"]`.", "",
          "## Problems and prose-only values", "",
          f"`p12_sources.json[\"problems\"]`: {len(PROBLEMS)} entries ("
          + ", ".join(f"{k}: {n}" for k, n in sorted(kinds.items())) + "). "
          f"`p12_sources.json[\"prose_only\"]`: {len(PROSE_ONLY)} values that exist only in prose (not used in any table).",
          ""]
    for p in PROBLEMS:
        L.append(f"- **{p['kind']}** ({p['where']}): {p['detail']}")
    return "\n".join(L) + "\n"


def test_tex():
    # Offline compile test: Tectonic must not download anything, and booktabs is not in its cache, so only graphicx
    # is loaded and the booktabs rule names fall back to \hline (the paper preamble defines them itself).
    L = [r"\documentclass[10pt]{article}", r"\usepackage{graphicx}",
         r"\providecommand{\toprule}{\hline}\providecommand{\midrule}{\hline}\providecommand{\bottomrule}{\hline}",
         r"\setlength{\textwidth}{7in}\setlength{\oddsidemargin}{-0.25in}\setlength{\evensidemargin}{-0.25in}",
         r"\setlength{\textheight}{9in}\setlength{\topmargin}{-0.5in}",
         r"\begin{document}", r"\input{../p12_numbers.tex}", r"\section*{Tables}"]
    for fn in TABLES:
        L += [r"\noindent\texttt{" + fn.replace("_", r"\_") + r"}\par\smallskip",
              r"\noindent{\small\input{../" + fn + r"}}\par\bigskip"]
    L.append(r"\clearpage\section*{Figures}")
    for f in sorted(FIG.glob("p12_*.pdf")):
        L += [r"\noindent\texttt{" + f.name.replace("_", r"\_") + r"}\par",
              r"\noindent\includegraphics{../../fig/" + f.name + r"}\par\bigskip"]
    L.append(r"\clearpage\section*{Macros}{\raggedright")   # 10 pt: lmmono9 is not in the offline font cache
    L += [r"\texttt{\string\%s}: \%s;\quad" % (nm, nm) for nm in MACROS]
    L += [r"\par}", r"\end{document}"]
    return "\n".join(L) + "\n"


def run_tectonic():
    if not TECTONIC.exists():
        print(f"Tectonic not found at {TECTONIC}; skipped test compile")
        return False
    # -C (--only-cached): never download; a resource missing from the local cache is an error, not a fetch
    p = subprocess.run([str(TECTONIC), "-X", "compile", "-C", "--keep-logs", "test.tex"], cwd=TEST,
                       capture_output=True, text=True, encoding="utf-8", errors="replace")
    print(p.stdout[-3000:])
    print(p.stderr[-3000:])
    print("test compile:", "OK" if p.returncode == 0 else f"FAILED ({p.returncode})")
    return p.returncode == 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--test-compile", action="store_true", help="compile gen/_test/test.tex with Tectonic afterwards")
    ap.add_argument("--png-preview", metavar="DIR", help="also write PNG renderings of the figures into DIR")
    a = ap.parse_args(argv)
    for d in (GEN, FIG, TEST):
        d.mkdir(parents=True, exist_ok=True)
    metric = import_metric()
    cfg = part_config()
    part_l1(cfg)
    fde = part_f_slices()
    ret = part_retention()
    part_consolidation(ret)
    per_family = part_phase2(cfg, metric)
    part_famdiv()
    spts = part_scaling()
    part_gp()
    part_rlcf()
    part_extras()
    cur = part_curves()
    part_bench()
    part_gates()
    part_params()
    mpl_style()
    fig_curves(cur, a.png_preview)
    fig_scaling(spts, a.png_preview)
    fig_fde(fde, a.png_preview)
    fig_retention(ret, a.png_preview)
    fig_phase2(per_family, a.png_preview)
    check_claims()
    part_errata()
    for fn, t in TABLES.items():
        write_text(GEN / fn, t.tex())
    write_text(GEN / "p12_numbers.tex", numbers_tex())
    write_text(GEN / "p12_sources.json", json.dumps(sources_json(), indent=1, ensure_ascii=False) + "\n", False)
    write_text(GEN / "p12_README.md", readme(), False)
    write_text(TEST / "test.tex", test_tex())
    changed = CHANGED
    expected = [GEN / f for f in TABLES] + [GEN / "p12_numbers.tex", GEN / "p12_sources.json", GEN / "p12_README.md",
                                           TEST / "test.tex"] + [LATEX / f for f, *_ in ARTIFACTS]
    missing = [str(p) for p in expected if not p.exists()]
    print(f"macros {len(MACROS)}, tables {len(TABLES)}, figures {len(FIGDATA)}, checks {len(CHECKS)} "
          f"({sum(not c['ok'] for c in CHECKS)} failed), problems {len(PROBLEMS)}, prose_only {len(PROSE_ONLY)}")
    print("rewritten:", ", ".join(changed) if changed else "nothing (outputs unchanged)")
    if missing:
        print("MISSING OUTPUTS:", missing)
        return 1
    if a.test_compile:
        return 0 if run_tectonic() else 2
    return 0


if __name__ == "__main__":
    sys.exit(main())

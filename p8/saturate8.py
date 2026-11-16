"""Phase 8: ALPS's construction channel, reproduced through p8.tptp.run_batch.

ALPS (external/ALPS/judge/llm_construct.py, function certify) accepts a set of equations E as a certificate that the
law L is Austin when two Vampire calls succeed:
  (A) correctness   E |- L                       vampire --mode casc            -> SZS status Theorem
  (B) non-vacuity   E + (exists u != v)          vampire -sa otter --show_active on
                                                 -> SZS status Satisfiable, and no 'incomplete strategy' in the output
(B) is the saturation call of external/ALPS/generator/prove_status.py (prove_nontrivial_model).  A complete strategy
that saturates without a refutation shows that E has a model with two distinct elements; since E |- L, that model
satisfies L.  It settles L as AUSTIN only together with 'L has no nontrivial finite model', which ALPS certified for
its laws separately; this module does not check that part.

  check(E, L)            -> {"proves_law", "saturates", "certified", ...}       one proposal
  check_many(items, out) -> {id: the same record}                                a batch, resumable through `out`
  extra_equations(L)     -> [(name, equation)]                                   at most 40 small candidate equations
  python -m p8.saturate8 selftest | pilot-a | pilot-b | pilot-report            the pilot of 2026-11-13

Differences from ALPS's judge, all forced by p8/wsl_vampire.py (which this module may not change):
  * the driver keeps the SZS status word and the last 300 characters of a non-refutation output, so the test for
    'incomplete strategy' sees only that tail.  Vampire prints 'SZS status Satisfiable' only when the strategy kept
    completeness (it prints 'Refutation not found, incomplete strategy' otherwise), so the status word is the test.
  * the function symbol is m and the variables are X0, X1, ... (ALPS: its own emitter); the axioms are named e0, e1, ...
  * ALPS's default time limit is 30 s; the pilot used 2 s."""
from __future__ import annotations

import argparse
import hashlib
import json
import time
from pathlib import Path

from protected.phase5.terms5 import canon, is_var, parse_law, show, show_law, size, var_list
from p8.tptp import eq2tptp, run_batch

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "agents" / "extra-axiom"

A_ARGS = ["--mode", "casc"]                              # llm_construct.certify, query (A)
B_ARGS = ["-sa", "otter", "--show_active", "on"]        # llm_construct.certify, query (B)
NONTRIVIAL = "fof(nt,axiom,?[U,V]: U != V)."
PROVED = ("Theorem", "Unsatisfiable")                    # ALPS's _theorem
SATISFIABLE = ("Satisfiable", "CounterSatisfiable")      # ALPS's _satisfiable
REFUTED = ("Theorem", "Unsatisfiable", "ContradictoryAxioms")


def as_eq(e):
    """'lhs = rhs' text, or a pair of terms -> the canonical pair of terms."""
    return parse_law(e) if isinstance(e, str) else canon(e[0], e[1])


def same_eq(e, f) -> bool:
    """the same equation up to renaming of variables and exchange of the two sides."""
    e, f = as_eq(e), as_eq(f)
    return e == f or canon(e[1], e[0]) == f


def problems(E, L):
    """the two TPTP problems of ALPS's certify: (A) E |- L and (B) E + two distinct elements."""
    E = [as_eq(e) for e in E]
    if not E:
        raise ValueError("E is empty")
    ax = "\n".join(f"fof(e{i},axiom,{eq2tptp(e)})." for i, e in enumerate(E))
    return f"{ax}\nfof(goal,conjecture,{eq2tptp(as_eq(L))}).\n", f"{ax}\n{NONTRIVIAL}\n"


def saturated(rec: dict) -> bool:
    """ALPS's _satisfiable on a record of p8/wsl_vampire.py."""
    return rec.get("status") in SATISFIABLE and "incomplete strategy" not in (rec.get("tail") or "")


def verdict(E, L, a: dict, b: dict) -> dict:
    """a, b: the driver's records of queries (A) and (B); a = {"status": "member"} when L is literally in E and the
    caller skipped query (A)."""
    proves = a.get("status") in PROVED or a.get("status") == "member"
    sat = saturated(b)
    return {"law": show_law(as_eq(L)), "E": [show_law(as_eq(e)) for e in E],
            "proves_law": proves, "saturates": sat, "certified": proves and sat,
            "collapses": b.get("status") in REFUTED,          # E |- x = y: no model with two elements
            "a_status": a.get("status", "missing"), "a_secs": a.get("secs"),
            "b_status": b.get("status", "missing"), "b_secs": b.get("secs")}


def _t(timeout):
    return int(timeout) if float(timeout).is_integer() else float(timeout)


def _law_shaped(eq):
    """the equation as a law 'x = T' (variable on the left) when one side is a variable, else None."""
    if is_var(eq[0]) and not is_var(eq[1]):
        return eq
    if is_var(eq[1]) and not is_var(eq[0]):
        return canon(eq[1], eq[0])
    return None


def dev_excluded(eqs) -> bool:
    """True when some equation of eqs has the shape of a law whose duality class is excluded from development runs
    (p8.common.firewall_keys() or an ALPS NO_FINITE_MODEL / OPEN class; p8.finmodel.excluded_keys).  Key comparison
    only.  Review fix 2026-11-16: the stopped builder's generalisation pilot gave the prover two laws of firewalled
    classes; this guard now sits in front of every prover call of this module."""
    from p8.finmodel import is_excluded
    for e in eqs:
        law = _law_shaped(as_eq(e))
        if law is not None and is_excluded(law):
            return True
    return False


SKIPPED = {"status": "skipped (excluded class)"}


def check_many(items, out_path, timeout=2.0, workers: int = 2, member_shortcut: bool = False, log=print,
               exclude=dev_excluded) -> dict:
    """items: [(id, E, L)], E a list of equations (texts or term pairs), L the law.  Two prover jobs per item, ids
    '<id>|A' and '<id>|B', through p8.tptp.run_batch (resumable through out_path, a jsonl file).
    member_shortcut: when L is literally one of E, query (A) is not run and proves_law is True by membership.
    exclude(E + [L]) -> True drops the item BEFORE any prover call (default: dev_excluded, the development
    firewall); its verdict then has 'skipped': True and nothing is certified.  A later run on targets must pass its
    own guard explicitly (exclude=None disables it).
    Returns {id: verdict}."""
    jobs, meta = [], {}
    for i, E, L in items:
        if i in meta:
            raise ValueError(f"duplicate id {i!r}")
        Ec, Lc = [as_eq(e) for e in E], as_eq(L)
        if exclude is not None and exclude(Ec + [Lc]):
            meta[i] = (Ec, Lc, "skip")
            continue
        pa, pb = problems(Ec, Lc)
        member = member_shortcut and any(same_eq(e, Lc) for e in Ec)
        if not member:
            jobs.append({"id": f"{i}|A", "tptp": pa, "args": A_ARGS, "timeout": _t(timeout)})
        jobs.append({"id": f"{i}|B", "tptp": pb, "args": B_ARGS, "timeout": _t(timeout)})
        meta[i] = (Ec, Lc, member)
    res = run_batch(jobs, Path(out_path), workers, log) if jobs else {}
    out = {}
    for i, (Ec, Lc, member) in meta.items():
        if member == "skip":           # no law text in the record: callers must not write an excluded law anywhere
            out[i] = {"skipped": True, "law": None, "E": None, "proves_law": False, "saturates": False,
                      "certified": False, "collapses": False, "a_status": SKIPPED["status"], "a_secs": None,
                      "b_status": SKIPPED["status"], "b_secs": None}
        else:
            out[i] = verdict(Ec, Lc, {"status": "member", "secs": 0.0} if member else res.get(f"{i}|A", {}),
                             res.get(f"{i}|B", {}))
    return out


def check(E, L, out_path=None, timeout=2.0, log=lambda *a: None) -> dict:
    """ALPS's two checks on one proposal.  Returns {"proves_law", "saturates", "certified", "collapses", ...}.
    The raw prover records go to out_path (default: a file under runs8/agents/extra-axiom/check/ named by the hash of
    the proposal and the time limit, so that a repeated call reads the stored records)."""
    Ec, Lc = [as_eq(e) for e in E], as_eq(L)
    if out_path is None:
        key = json.dumps([[show_law(e) for e in Ec], show_law(Lc), _t(timeout), A_ARGS, B_ARGS])
        out_path = OUT / "check" / (hashlib.sha1(key.encode()).hexdigest()[:16] + ".jsonl")
    return check_many([("c", Ec, Lc)], out_path, timeout, 2, False, log)["c"]


# ------------------------------------------------------------------ candidate extra equations
FIXED = [
    ("idem", "x*x = x"),
    ("lproj", "x*y = x"),
    ("rproj", "x*y = y"),
    ("left-only", "x*y = x*z"),
    ("right-only", "x*y = z*y"),
    ("comm", "x*y = y*x"),
    ("assoc", "(x*y)*z = x*(y*z)"),
    ("sq-const", "x*x = y*y"),
    ("l-inv", "x*(x*y) = y"),
    ("r-inv", "(x*y)*y = x"),
    ("l-semisym", "x*(y*x) = y"),
    ("r-semisym", "(x*y)*x = y"),
    ("x(xx)=x", "x*(x*x) = x"),
    ("(xx)x=x", "(x*x)*x = x"),
    ("x(xx)=xx", "x*(x*x) = x*x"),
    ("(xx)x=xx", "(x*x)*x = x*x"),
    ("sq-l-id", "(x*x)*y = y"),
    ("sq-r-id", "x*(y*y) = x"),
    ("sq-l-zero", "(x*x)*y = x*x"),
    ("sq-r-zero", "x*(y*y) = y*y"),
    ("x(yz)=xy", "x*(y*z) = x*y"),
    ("(xy)z=yz", "(x*y)*z = y*z"),
    ("x(yz)=yz", "x*(y*z) = y*z"),
    ("(xy)z=xy", "(x*y)*z = x*y"),
    ("x(xy)=xy", "x*(x*y) = x*y"),
    ("(xy)y=xy", "(x*y)*y = x*y"),
    ("x(yx)=x", "x*(y*x) = x"),
    ("(xy)x=x", "(x*y)*x = x"),
]


def proper_subterms(t) -> list:
    """the distinct non-variable proper subterms of t, smallest first (ties: order of occurrence, left to right)."""
    out = []

    def walk(s, top):
        if is_var(s):
            return
        if not top and s not in out:
            out.append(s)
        walk(s[0], False)
        walk(s[1], False)
    walk(t, True)
    return sorted(out, key=size)


def extra_equations(law, cap: int = 40, law_cap: int = 12) -> list:
    """[(name, canonical equation)]: the fixed list (idempotence, projections, 'x*y = x*z', 'x*y = z*y', ...) and then
    at most law_cap equations 'S = v' for the smallest proper subterms S of the law's right-hand side and each
    variable v of S.  No equation occurs twice (up to renaming and exchange of sides); the law itself is left out."""
    law = as_eq(law)
    out = []

    def add(name, eq):
        eq = as_eq(eq)
        if len(out) < cap and not same_eq(eq, law) and not any(same_eq(eq, f) for _, f in out):
            out.append((name, eq))
    for name, text in FIXED:
        add(name, text)
    n0 = len(out)
    for S in proper_subterms(law[1]):
        for v in var_list(S):
            if len(out) - n0 < law_cap:
                add(f"sub:{show(S)}={show(v)}", (S, v))
    return out


def _replace(t, S, w):
    """t with every occurrence of the subterm S replaced by the variable w."""
    if t == S:
        return w
    return t if is_var(t) else (_replace(t[0], S, w), _replace(t[1], S, w))


def _var_positions(t, p=()):
    if is_var(t):
        yield p, t
    else:
        yield from _var_positions(t[0], p + (0,))
        yield from _var_positions(t[1], p + (1,))


def _put(t, p, w):
    if not p:
        return w
    return (_put(t[0], p[1:], w), t[1]) if p[0] == 0 else (t[0], _put(t[1], p[1:], w))


def generalisations(law, cap: int = 40) -> list:
    """[(name, canonical equation G)]: the one-step generalisations of the law L: x = T, that is laws G: x = T' with
    L = G sigma for a substitution sigma, so that G |- L and E = [G] (or [L, G]) passes query (A):
      'gen:S'    every occurrence of a proper non-variable subterm S of T replaced by one fresh variable;
      'lin:v@k'  the k-th variable occurrence of T (a variable that occurs at least twice in the law) replaced by a
                 fresh variable.
    A generalisation whose right-hand side lost x (it gives x = y at once) is left out; no law occurs twice."""
    law = as_eq(law)
    x, T = law
    if not is_var(x) or is_var(T):
        raise ValueError("the law must have the form x = T")
    occ = list(_var_positions(T))
    fresh = 1 + max([x] + [v for _, v in occ])
    out = []

    def add(name, T2):
        G = canon(x, T2)
        if 0 in {v for _, v in _var_positions(G[1])} and G != law and all(G != f for _, f in out) and len(out) < cap:
            out.append((name, G))
    for S in proper_subterms(T):
        add(f"gen:{show(S)}", _replace(T, S, fresh))
    count = {x: 1}
    for _, v in occ:
        count[v] = count.get(v, 0) + 1
    for k, (p, v) in enumerate(occ):
        if count[v] >= 2:
            add(f"lin:{show(v)}@{k}", _put(T, p, fresh))
    return out


def shape(law) -> dict:
    """coarse features of a law x = T, for the question 'which equation helps which shape'."""
    law = as_eq(law)
    T = law[1]
    leaves = []

    def walk(s, d):
        if is_var(s):
            leaves.append((s, d))
        else:
            walk(s[0], d + 1)
            walk(s[1], d + 1)
    walk(T, 0)
    x = law[0] if is_var(law[0]) else None
    sk = show(T)
    for ch in "xyzwuv":
        sk = sk.replace(ch, ".")
    spine = ("L" if is_var(T[1]) else "R" if is_var(T[0]) else "B") if not is_var(T) else "V"
    return {"order": len(leaves) - 1, "nvars": len({v for v, _ in leaves}), "skeleton": sk, "root": spine,
            "x_count": sum(1 for v, _ in leaves if v == x), "x_first": leaves[0][0] == x, "x_last": leaves[-1][0] == x,
            "x_depth": min((d for v, d in leaves if v == x), default=None)}


# ------------------------------------------------------------------ the pilot (non-target laws only)
def pilot_laws(n_dev: int = 8) -> list:
    """[(id, law text)]: the ten public Austin laws of protected.phase5.record5.KNOWN_AUSTIN_10 and n_dev development
    laws with a certified mask program (runs8/probe/triv_masks.json), chosen by the order of sha1(law text); a law
    that is in runs8/sets/dev.json with an id of L0300 or above is never chosen."""
    from protected.phase5.record5 import KNOWN_AUSTIN_10
    laws = [(f"K{n}", t) for n, t in KNOWN_AUSTIN_10.items()]
    masks = json.loads((LAB / "runs8" / "probe" / "triv_masks.json").read_text(encoding="utf-8"))
    dev = json.loads((LAB / "runs8" / "sets" / "dev.json").read_text(encoding="utf-8"))
    dev_id = {}
    for i, text in dev.get("laws", {}).items():          # {id: law text}
        dev_id[show_law(parse_law(text))] = i
    known = {show_law(parse_law(t)) for _, t in laws}
    from p8.finmodel import is_excluded
    pool = []
    for text, m in masks.items():
        k = show_law(parse_law(text))
        if m is None or k in known or dev_id.get(k, "L0000") >= "L0300":
            continue
        if is_excluded(k):                                  # review fix 2026-11-16: firewall + ALPS NO_FINITE_MODEL/OPEN
            continue
        pool.append((hashlib.sha1(k.encode()).hexdigest(), k, dev_id.get(k)))
    pool.sort()
    for h, k, i in pool[:n_dev]:
        laws.append((f"M{h[:6]}" + (f"/{i}" if i else ""), k))
    return laws


def _write(path: Path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=1, ensure_ascii=False), encoding="utf-8")


def _now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def pilot_a(timeout=2.0):
    """(a) does the law alone pass ALPS's judge (E = [L]) within the time limit?"""
    laws = pilot_laws()
    t0 = time.time()
    res = check_many([(i, [t], t) for i, t in laws], OUT / "pilot_a.jsonl", timeout, 2)
    rows = [dict(id=i, **res[i], shape=shape(t)) for i, t in laws if not res[i].get("skipped")]
    _write(OUT / "pilot_a.json", {"written": _now(), "timeout": timeout, "a_args": A_ARGS, "b_args": B_ARGS,
                                  "wall_secs": round(time.time() - t0, 1), "rows": rows})
    for r in rows:
        print(f"{r['id']:16} A={r['a_status']:10} B={r['b_status']:14} {r['b_secs']!s:>6}s  {r['law']}")
    print(f"law alone saturates: {sum(r['saturates'] for r in rows)} of {len(rows)}")


def pilot_a2(timeout=2.0, n=52):
    """(a) on more development laws with a certified mask program: the next n after the 8 of the pilot.  Query (B)
    only (E = [L], so query (A) holds by membership); one batch of at most 60 problems."""
    first = {i for i, _ in pilot_laws()}
    laws = [(i, t) for i, t in pilot_laws(8 + n) if i not in first]
    t0 = time.time()
    res = check_many([(i, [t], t) for i, t in laws], OUT / "pilot_a2.jsonl", timeout, 2, member_shortcut=True)
    rows = [dict(id=i, **res[i], shape=shape(t)) for i, t in laws if not res[i].get("skipped")]
    _write(OUT / "pilot_a2.json", {"written": _now(), "timeout": timeout, "wall_secs": round(time.time() - t0, 1), "rows": rows})
    print(f"law alone saturates: {sum(r['saturates'] for r in rows)} of {len(rows)} further mask laws, {time.time() - t0:.0f} s")


def _pairs(which="fail", fam="extra"):
    """the (law, equation) problems, equation-major (the fixed list first, in its order).  which = 'fail': the laws
    that did not saturate alone (part b); 'ok': the laws that did (the control, part c)."""
    if which == "fail2":                                 # the further mask laws that did not saturate alone
        todo = [r for r in json.loads((OUT / "pilot_a2.json").read_text(encoding="utf-8"))["rows"] if not r["saturates"]]
    else:
        a = json.loads((OUT / "pilot_a.json").read_text(encoding="utf-8"))
        todo = [r for r in a["rows"] if r["saturates"] == (which == "ok")]
    per = {r["id"]: (generalisations if fam == "gen" else extra_equations)(r["law"]) for r in todo}
    names = []
    for r in todo:
        for k, (name, _) in enumerate(per[r["id"]]):
            if (k, name) not in names:
                names.append((k, name))
    names.sort(key=lambda kn: kn[0])
    out = []
    for k, name in names:
        for r in todo:
            eqs = per[r["id"]]
            if k < len(eqs) and eqs[k][0] == name:
                out.append((f"{r['id']}#{k}", r["id"], r["law"], name, show_law(eqs[k][1])))
    return out


def pilot_b(batch: int, timeout=2.0, size_=60, which="fail", prefix="pilot_b", fam="extra"):
    """(b) E = [L, e] for the laws that did not saturate alone; one batch of at most 60 saturation problems.
    (c) the same for the laws that did saturate alone (which='ok', prefix='pilot_c'): a control.
    (g) e = a one-step generalisation G of L (fam='gen'); which='fail2': the further mask laws of pilot-a2."""
    pairs = _pairs(which, fam)
    part = pairs[batch * size_:(batch + 1) * size_]
    if not part:
        print(f"no batch {batch}: {len(pairs)} problems in {-(-len(pairs) // size_)} batches")
        return
    t0 = time.time()
    res = check_many([(pid, [law, e], law) for pid, _, law, _, e in part], OUT / f"{prefix}_{batch:02d}.jsonl", timeout, 2,
                     member_shortcut=True)
    rows = [dict(id=pid, law_id=lid, eq_name=name, eq=e, **res[pid]) for pid, lid, law, name, e in part
            if not res[pid].get("skipped")]
    skipped = [pid for pid, *_ in part if res[pid].get("skipped")]          # ids only, never the excluded law
    _write(OUT / f"{prefix}_{batch:02d}.json", {"written": _now(), "timeout": timeout, "batch": batch,
                                                "problems_total": len(pairs), "wall_secs": round(time.time() - t0, 1),
                                                "skipped_excluded": skipped, "rows": rows})
    n = len(rows)
    print(f"batch {batch}: {n} problems, {sum(r['saturates'] for r in rows)} saturate with two distinct elements, "
          f"{sum(r['collapses'] for r in rows)} collapse, {n - sum(r['saturates'] or r['collapses'] for r in rows)} "
          f"undecided, {time.time() - t0:.0f} s; {len(pairs)} problems in all")


def _rows(prefix):
    rows = []
    for f in sorted(OUT.glob(f"{prefix}_[0-9][0-9].json")):
        rows += json.loads(f.read_text(encoding="utf-8"))["rows"]
    return rows


def pilot_b5(timeout=5.0):
    """the (law, equation) pairs of part (b) that were undecided at 2 s, once more at 5 s (one batch, at most 60)."""
    und = [r for r in _rows("pilot_b") if not r["saturates"] and not r["collapses"]][:60]
    t0 = time.time()
    res = check_many([(r["id"], [r["law"], r["eq"]], r["law"]) for r in und], OUT / "pilot_b5.jsonl", timeout, 2,
                     member_shortcut=True)
    rows = [dict(id=r["id"], law_id=r["law_id"], eq_name=r["eq_name"], eq=r["eq"], **res[r["id"]]) for r in und
            if not res[r["id"]].get("skipped")]
    _write(OUT / "pilot_b5.json", {"written": _now(), "timeout": timeout, "wall_secs": round(time.time() - t0, 1), "rows": rows})
    print(f"{len(rows)} pairs at {timeout} s: {sum(r['saturates'] for r in rows)} saturate, "
          f"{sum(r['collapses'] for r in rows)} collapse, "
          f"{sum(not r['saturates'] and not r['collapses'] for r in rows)} undecided, {time.time() - t0:.0f} s")


SUB = "sub: S = v (law's own subterms)"
FAMILY = {"gen:": "gen: subterm -> fresh variable", "lin:": "lin: variable occurrence -> fresh"}


def _tally(rows):
    """per law and per equation (the law-derived equations as one family): tried, sat, collapse, undecided."""
    fixed = {n for n, _ in FIXED}
    by_law, by_eq = {}, {}
    for r in rows:
        fam = r["eq_name"] if r["eq_name"] in fixed else FAMILY.get(r["eq_name"][:4], SUB)
        L = by_law.setdefault(r["law_id"], {"law": r["law"], "tried": 0, "sat": [], "collapse": 0, "undecided": []})
        Q = by_eq.setdefault(fam, {"eq": r["eq"] if fam != SUB else "-", "tried": 0, "sat": [], "collapse": 0, "undecided": []})
        L["tried"] += 1
        Q["tried"] += 1
        if r["saturates"]:
            L["sat"].append(r["eq_name"])
            Q["sat"].append(r["law_id"])
        elif r["collapses"]:
            L["collapse"] += 1
            Q["collapse"] += 1
        else:
            L["undecided"].append(r["eq_name"])
            Q["undecided"].append(r["law_id"])
    tot = {"problems_run": len(rows), "sat": sum(r["saturates"] for r in rows), "collapse": sum(r["collapses"] for r in rows),
           "undecided": sum(not r["saturates"] and not r["collapses"] for r in rows), "laws_tried": len(by_law),
           "laws_with_a_saturating_equation": sum(1 for d in by_law.values() if d["sat"]),
           "sat_secs_max": max((r["b_secs"] for r in rows if r["saturates"]), default=None),
           "collapse_secs_max": max((r["b_secs"] for r in rows if r["collapses"]), default=None)}
    return tot, by_law, by_eq


def pilot_report():
    """all tables of the pilot, from the stored files; writes pilot_report.json and prints the tables."""
    a = json.loads((OUT / "pilot_a.json").read_text(encoding="utf-8"))
    shapes = {r["id"]: r["shape"] for r in a["rows"]}
    rep = {"written": _now(), "timeout": a["timeout"],
           "a": {"laws": len(a["rows"]), "law_alone_saturates": sum(r["saturates"] for r in a["rows"]),
                 "law_alone_proves_law": sum(r["proves_law"] for r in a["rows"]),
                 "saturating": [r["id"] for r in a["rows"] if r["saturates"]],
                 "not_saturating": [r["id"] for r in a["rows"] if not r["saturates"]]}}
    print("(a) law alone (E = [L]), per law")
    for r in a["rows"]:
        print(f"  {r['id']:8} A={r['a_status']:8} B={r['b_status']:13} {r['b_secs']!s:>5}s  {r['law']}")
    print(" ", json.dumps(rep["a"]))
    f2 = OUT / "pilot_a2.json"
    if f2.exists():
        r2 = json.loads(f2.read_text(encoding="utf-8"))["rows"]
        st = {}
        for r in r2:
            st[r["b_status"]] = st.get(r["b_status"], 0) + 1
        rep["a2"] = {"laws": len(r2), "law_alone_saturates": sum(r["saturates"] for r in r2), "b_status": st,
                     "saturating": [(r["id"], r["law"], r["b_secs"]) for r in r2 if r["saturates"]]}
        print(f"(a2) law alone, {len(r2)} further mask laws (query B only): {json.dumps(rep['a2'])}")
    for part, prefix, which, fam in (("b", "pilot_b", "fail", "extra"), ("c", "pilot_c", "ok", "extra"),
                                     ("g", "pilot_g", "fail", "gen"), ("g2", "pilot_h", "fail2", "gen"),
                                     ("gk", "pilot_k", "ok", "gen")):
        rows = _rows(prefix)
        if not rows:
            continue
        tot, by_law, by_eq = _tally(rows)
        tot["problems_planned"] = len(_pairs(which, fam))
        rep[part] = dict(tot, by_law={k: dict(v, shape=shapes.get(k)) for k, v in by_law.items()}, by_equation=by_eq)
        print(f"\n({part}) E = [L, e]: {json.dumps(tot)}")
        print(f"({part}) per law: tried / sat / collapse / undecided")
        for k, d in by_law.items():
            print(f"  {k:8} {d['tried']:3} {len(d['sat']):3} {d['collapse']:3} {len(d['undecided']):3}  {d['law']}")
            if d["sat"]:
                print(f"           sat: {d['sat']}")
            if d["undecided"]:
                print(f"           undecided: {d['undecided']}")
        print(f"({part}) per equation: laws tried / sat / collapse / undecided")
        for k, d in by_eq.items():
            print(f"  {k:32} {d['eq']:20} {d['tried']:3} {len(d['sat']):3} {d['collapse']:3} {len(d['undecided']):3}"
                  + (f"  sat: {d['sat']}" if d["sat"] else ""))
    f5 = OUT / "pilot_b5.json"
    if f5.exists():
        r5 = json.loads(f5.read_text(encoding="utf-8"))["rows"]
        rep["b5"] = {"timeout": 5.0, "pairs": len(r5), "sat": sum(r["saturates"] for r in r5),
                     "collapse": sum(r["collapses"] for r in r5),
                     "undecided": sum(not r["saturates"] and not r["collapses"] for r in r5),
                     "sat_pairs": [(r["law_id"], r["eq_name"]) for r in r5 if r["saturates"]],
                     "collapse_pairs": [(r["law_id"], r["eq_name"]) for r in r5 if r["collapses"]]}
        print(f"\n(b5) the undecided pairs of (b) at 5 s: {json.dumps(rep['b5'])}")
    _write(OUT / "pilot_report.json", rep)


AFFECTED = ("pilot_g",)      # files of the stopped builder in which an excluded law reached the prover: never used


def pilot_report_v2():
    """The review report (2026-11-16): the same tables as pilot_report, from the files that are NOT affected by the
    firewall incident, with every row whose law is in an excluded class dropped (ids only are counted).  Part (g) is
    taken from the rerun with the guard (prefix pilot_gx) when it exists, never from the affected pilot_g files.
    Writes pilot_report_v2.json."""
    from p8.finmodel import is_excluded
    rep = {"written": _now(), "affected_files_not_used": sorted(p.name for a in AFFECTED for p in OUT.glob(f"{a}_[0-9][0-9].json*"))}
    a = json.loads((OUT / "pilot_a.json").read_text(encoding="utf-8"))
    rows_a = [r for r in a["rows"] if not is_excluded(r["law"])]
    rep["timeout"] = a["timeout"]
    rep["a"] = {"laws": len(rows_a), "dropped_excluded": len(a["rows"]) - len(rows_a),
                "law_alone_saturates": sum(r["saturates"] for r in rows_a),
                "law_alone_proves_law": sum(r["proves_law"] for r in rows_a),
                "saturating": [r["id"] for r in rows_a if r["saturates"]],
                "not_saturating": [r["id"] for r in rows_a if not r["saturates"]],
                "b_secs_max_saturating": max((r["b_secs"] for r in rows_a if r["saturates"]), default=None)}
    print("(a) law alone (E = [L]):", json.dumps(rep["a"]))
    f2 = OUT / "pilot_a2.json"
    if f2.exists():
        r2 = json.loads(f2.read_text(encoding="utf-8"))["rows"]
        keep = [r for r in r2 if not is_excluded(r["law"])]
        st = {}
        for r in keep:
            st[r["b_status"]] = st.get(r["b_status"], 0) + 1
        rep["a2"] = {"laws": len(keep), "dropped_excluded": len(r2) - len(keep),
                     "law_alone_saturates": sum(r["saturates"] for r in keep), "b_status": st,
                     "saturating": [(r["id"], r["b_secs"]) for r in keep if r["saturates"]]}
        print("(a2) law alone, further mask laws:", json.dumps(rep["a2"]))
    for part, prefix, which, fam in (("b", "pilot_b", "fail", "extra"), ("c", "pilot_c", "ok", "extra"),
                                     ("g", "pilot_gx", "fail", "gen")):
        rows = [r for r in _rows(prefix) if not is_excluded(r["law"])]
        if not rows:
            rep[part] = None
            print(f"({part}) no unaffected files")
            continue
        tot, by_law, by_eq = _tally(rows)
        rep[part] = dict(tot, by_law=by_law, by_equation=by_eq)
        print(f"({part}) E = [L, e]: {json.dumps(tot)}")
        for k, d in by_eq.items():
            if d["sat"]:
                print(f"    equation {k}: saturates for {sorted(set(d['sat']))}")
    f5 = OUT / "pilot_b5.json"
    if f5.exists():
        r5 = [r for r in json.loads(f5.read_text(encoding="utf-8"))["rows"] if not is_excluded(r["law"])]
        rep["b5"] = {"timeout": 5.0, "pairs": len(r5), "sat": sum(r["saturates"] for r in r5),
                     "collapse": sum(r["collapses"] for r in r5),
                     "undecided": sum(not r["saturates"] and not r["collapses"] for r in r5)}
        print("(b5) undecided pairs of (b) at 5 s:", json.dumps(rep["b5"]))
    _write(OUT / "pilot_report_v2.json", rep)
    return rep


def selftest(timeout=2.0):
    """the three cases of ALPS's own selftest (llm_construct.selftest), on the public Austin law 4916."""
    law = "x = y*(x*(x*(y*(z*z))))"
    cases = [("POS", [law], True), ("NEG", ["x*y = x"], False), ("VAC", ["x = y"], False)]
    res = check_many([(n, E, law) for n, E, _ in cases], OUT / "selftest.jsonl", timeout, 2)
    ok = all(res[n]["certified"] == want for n, _, want in cases)
    _write(OUT / "selftest.json", {"written": _now(), "ok": ok, "rows": [dict(case=n, expect=w, **res[n]) for n, _, w in cases]})
    for n, _, w in cases:
        r = res[n]
        print(f"{n} expect certified={w}: certified={r['certified']} (A={r['a_status']}, B={r['b_status']})")
    print("selftest", "PASSED" if ok else "FAILED")
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("stage", choices=["selftest", "pilot-a", "pilot-a2", "pilot-b", "pilot-b5", "pilot-c", "pilot-g",
                                      "pilot-g2", "pilot-gk", "pilot-gx", "pilot-report", "pilot-report-v2", "list"])
    ap.add_argument("--batch", type=int, default=0)
    ap.add_argument("--timeout", type=float, default=2.0)
    a = ap.parse_args()
    if a.timeout > 5:
        raise SystemExit("Vampire time limit above 5 s is not allowed on the shared machine")
    from p8.common import low_priority
    low_priority()
    if a.stage == "selftest":
        raise SystemExit(0 if selftest(a.timeout) else 1)
    if a.stage == "pilot-a":
        pilot_a(a.timeout)
    elif a.stage == "pilot-b":
        pilot_b(a.batch, a.timeout)
    elif a.stage == "pilot-c":
        pilot_b(a.batch, a.timeout, which="ok", prefix="pilot_c")
    elif a.stage == "pilot-g":
        raise SystemExit("pilot-g wrote the affected files pilot_g_*: use pilot-gx (the rerun with the guard)")
    elif a.stage == "pilot-gx":
        pilot_b(a.batch, a.timeout, which="fail", prefix="pilot_gx", fam="gen")
    elif a.stage == "pilot-g2":
        pilot_b(a.batch, a.timeout, which="fail2", prefix="pilot_h", fam="gen")
    elif a.stage == "pilot-gk":
        pilot_b(a.batch, a.timeout, which="ok", prefix="pilot_k", fam="gen")
    elif a.stage == "pilot-b5":
        pilot_b5()
    elif a.stage == "pilot-a2":
        pilot_a2(a.timeout)
    elif a.stage == "pilot-report":
        pilot_report()
    elif a.stage == "pilot-report-v2":
        pilot_report_v2()
    else:
        for i, t in pilot_laws():
            print(i, t, [n for n, _ in extra_equations(t)][28:])


if __name__ == "__main__":
    main()

"""Phase 8: implication closure between laws (the serendipity channel for laws, INVARIANTS A6).

Facts used (all elementary):
  (T) if law A is TRIVIAL (A |= x = y) and law B implies A, then B is trivial, and a certificate composes:
      the chain for B is [(A, proof of A from B)] + the chain of A (p8.lean_cert chain format).
  (M) if A has a nontrivial model and A implies B, that model is a model of B.
  (I) B implies A whenever A is a substitution instance of B (instance_subst, no prover needed).
  (D) duality: B implies A iff dual(B) implies dual(A); a chain for A mirrors into a chain for dual(A)
      (mirror_chain: every term m(a,b) of the Vampire proof text becomes m(b,a); p8.lean_cert re-derives every
      inference by unification, so the mirrored text is checked like any other proof), and the opposite magma of a
      model of A is a model of dual(A).
Everything else is a prover call (p8.tptp.prove_many, clean strategies), and only for pairs that pass a cheap
prefilter (candidate_pairs: instance pairs, or laws x = T whose right sides share the top-level skeleton).

NOTE (logic, not a measurement): a TRIVIAL law A is equivalent to x = y, so "B implies A" holds exactly when B is
trivial.  transfer_trivial therefore cannot settle a law that is not trivial; what it can add over a direct call
"B |- x = y" is a different goal for the prover (a stepping stone), and certificates that reuse stored chains.

This module is untrusted machinery: the Lean kernel accepts or rejects what it composes.  Human-written.
CLI (each command stays within 2 workers and about 60 s of prover time):
  python -m p8.closure8 selftest
  python -m p8.closure8 pilot --max-calls 60        # resumable: repeat with a larger --max-calls
  python -m p8.closure8 lean  --what pilot --limit 40
  python -m p8.closure8 constructed --n 20
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import time
from pathlib import Path

from protected.phase5.rewrite5 import match, subst
from protected.phase5.terms5 import canon, dual, is_var, mirror, parse_law, show_law, size, variables
from p8 import common as K
from p8 import lean_cert as LC
from p8 import tptp as T

LAB = K.LAB
OUT = LAB / "runs8" / "agents" / "closure"
LEAN = ["C:/Users/dimen/.elan/bin/lean.exe", "+leanprover/lean4:v4.35.0"]
OK_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


# ------------------------------------------------------------------ laws, instances, duality
def as_law(x):
    """law text or (lhs, rhs) -> canonical (lhs, rhs)."""
    return parse_law(x) if isinstance(x, str) else canon(x[0], x[1])


def instance_subst(spec, gen):
    """(sigma, swapped) with gen.sigma == spec as equations (swapped: the sides of spec exchanged), or None.
    When it exists, gen implies spec in every magma."""
    for swapped, tgt in ((False, (spec[0], spec[1])), (True, (spec[1], spec[0]))):
        th = match((gen[0], gen[1]), tgt, {})
        if th is not None:
            return th, swapped
    return None


def is_instance(spec, gen) -> bool:
    return instance_subst(spec, gen) is not None


def apply_subst(law, sigma):
    """the instance law.sigma, canonical (variables missing from sigma stay)."""
    return canon(subst(law[0], sigma), subst(law[1], sigma))


def skeleton(t, depth: int = 2) -> str:
    """shape of a term down to `depth` products: variables 'v', deeper subterms '*'."""
    if is_var(t):
        return "v"
    if depth == 0:
        return "*"
    return "(" + skeleton(t[0], depth - 1) + skeleton(t[1], depth - 1) + ")"


def mirror_text(s: str) -> str:
    """a TPTP text with every term m(a,b) replaced by its mirror image m(b',a').  Raises ValueError if a term
    cannot be read (the caller then has no mirrored proof; nothing wrong is accepted)."""
    n = len(s)

    def ws(i):
        while i < n and s[i] in " \t\r\n":
            i += 1
        return i

    def arg(i):
        i = ws(i)
        if s.startswith("m(", i):
            return term(i)
        j = i
        while j < n and (s[j].isalnum() or s[j] == "_"):
            j += 1
        if j == i:
            raise ValueError("mirror_text: " + s[i:i + 20])
        return s[i:j], ws(j)

    def term(i):
        a, j = arg(i + 2)
        if j >= n or s[j] != ",":
            raise ValueError("mirror_text: " + s[i:i + 30])
        b, k = arg(j + 1)
        if k >= n or s[k] != ")":
            raise ValueError("mirror_text: " + s[i:i + 30])
        return f"m({b},{a})", k + 1

    out, i = [], 0
    while i < n:
        if s.startswith("m(", i) and (i == 0 or not (s[i - 1].isalnum() or s[i - 1] == "_")):
            t, i = term(i)
            out.append(t)
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


def mirror_chain(chain) -> list:
    """the chain of a law A (p8.lean_cert format) turned into a chain of dual(A)."""
    return [(None if g is None else canon(mirror(g[0]), mirror(g[1])), mirror_text(p)) for g, p in chain]


# ------------------------------------------------------------------ prefilter
def _feat(law, depth):
    xiso = is_var(law[0])
    return (skeleton(law[1], depth) if xiso else None, size(law[0]) + size(law[1]),
            len(variables(law[0]) | variables(law[1])))


def candidate_pairs(prem: dict, concl: dict, group_by: str = "prem", k: int = 1, depth: int = 2,
                    shape: bool = True) -> list:
    """Pairs (p, c) for which "prem[p] implies concl[c]" is certain or worth one prover call.
    prem, concl: {id: canonical law}.  Kinds: "same" (equal laws), "instance" (concl[c] is a substitution instance
    of prem[p]: certain), "shape" (both laws are x = T and the right sides share the skeleton down to `depth`
    products; score = 1 + size difference + difference in the number of variables + 2 if the conclusion is the
    smaller law).  For every id of the grouping side ("prem" or "concl") the k best pairs are returned, as
    [{"p", "c", "kind", "score", "rank"}], best first (ties: id order)."""
    fp = {i: _feat(l, depth) for i, l in prem.items()}
    fc = {i: _feat(l, depth) for i, l in concl.items()}
    by_skel = {}
    for i, f in (fc if group_by == "prem" else fp).items():
        by_skel.setdefault(f[0], []).append(i)
    out = []
    groups = prem if group_by == "prem" else concl
    side = concl if group_by == "prem" else prem
    for g in groups:
        found = []
        for o in side:
            p, c = (g, o) if group_by == "prem" else (o, g)
            if prem[p] == concl[c]:
                found.append((0, 0, o, "same"))
            elif is_instance(concl[c], prem[p]):
                found.append((0, 1, o, "instance"))
        if shape:
            fg = fp[g] if group_by == "prem" else fc[g]
            if fg[0] is not None:
                done = {o for _, _, o, _ in found}
                for o in by_skel.get(fg[0], ()):
                    if o in done:
                        continue
                    p, c = (g, o) if group_by == "prem" else (o, g)
                    sp, sc = fp[p], fc[c]
                    score = 1 + abs(sp[1] - sc[1]) + abs(sp[2] - sc[2]) + (2 if sc[1] < sp[1] else 0)
                    found.append((score, 2, o, "shape"))
        found.sort(key=lambda r: (r[0], r[1], str(r[2])))
        for rank, (score, _, o, kind) in enumerate(found[:k]):
            p, c = (g, o) if group_by == "prem" else (o, g)
            out.append({"p": p, "c": c, "kind": kind, "score": score, "rank": rank})
    return out


# ------------------------------------------------------------------ prover
def ask(pairs: list, prem: dict, concl: dict, out_dir, tag: str, timeout: float = 2.0, strategies=("D10",),
        workers: int = 2, batch: int = 60, log=K.log) -> dict:
    """pairs: [(p, c)]; one problem per pair: axiom prem[p], conjecture concl[c].  Batches of at most `batch`
    problems, one jsonl per batch (resumable).  Returns {(p, c): p8.tptp.prove_many record}."""
    res = {}
    for b in range(0, len(pairs), batch):
        chunk = pairs[b:b + batch]
        probs = {f"{p}>{c}": T.problem(prem[p], (), goal=concl[c]) for p, c in chunk}
        r = T.prove_many(probs, Path(out_dir) / f"{tag}_b{b // batch}.jsonl", timeout, strategies, workers, log)
        for p, c in chunk:
            res[(p, c)] = r.get(f"{p}>{c}", {})
    return res


def _ids(laws) -> dict:
    if isinstance(laws, dict):
        return {i: as_law(l) for i, l in laws.items()}
    return {f"O{n:04d}": as_law(l) for n, l in enumerate(laws)}


def _with_duals(laws: dict, use_dual: bool) -> dict:
    """{id: {"law", "dual_of"}}: the given laws and, if use_dual, the duals that are not already present."""
    S, seen = {}, set()
    for i, l in laws.items():
        if show_law(l) not in seen:
            seen.add(show_law(l))
            S[i] = {"law": l, "dual_of": None}
    if use_dual:
        for i in list(S):
            d = dual(S[i]["law"])
            if show_law(d) not in seen:
                seen.add(show_law(d))
                S[f"{i}~"] = {"law": d, "dual_of": i}
    return S


# ------------------------------------------------------------------ transfer of triviality
def compose_trivial(law_a, proof_ba, chain_a) -> list:
    """chain for B from a refutation proving A from B and the chain of A (fact T)."""
    return [(law_a, proof_ba)] + list(chain_a)


def transfer_trivial(solved: dict, others, out_dir=OUT, tag: str = "tt", k: int = 1, timeout: float = 2.0,
                     strategies=("D10",), workers: int = 2, batch: int = 60, max_calls: int = 60,
                     use_dual: bool = True, shape: bool = True, depth: int = 2, log=K.log) -> dict:
    """solved: {law (text or pair): chain in p8.lean_cert format}, laws known to be trivial.
    others: {id: law} or a list of laws.  For every other law B the prefilter picks up to k solved laws A (or duals
    of solved laws); the prover is asked for B |- A; the first success settles B.
    Writes {tag}_pairs.json BEFORE any prover call and {tag}_result.json after.  Returns
    {id: {"law", "via", "via_dual", "kind", "score", "secs", "chain"}} for the settled laws; chain is a
    p8.lean_cert chain for B (None if the mirrored chain could not be built)."""
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    sid, chains = {}, {}
    for n, (a, ch) in enumerate(solved.items()):
        sid[f"A{n:04d}"] = as_law(a)
        chains[f"A{n:04d}"] = ch
    S = _with_duals(sid, use_dual)
    O = _ids(others)

    def chain_of(a):
        if a not in chains:
            try:
                chains[a] = mirror_chain(chains[S[a]["dual_of"]])
            except ValueError:
                chains[a] = None
        return chains[a]

    pairs = candidate_pairs(O, {i: e["law"] for i, e in S.items()}, "prem", k, depth, shape)
    counts = {}
    for r in pairs:
        if r["rank"] == 0:
            counts[r["kind"]] = counts.get(r["kind"], 0) + 1
    (out_dir / f"{tag}_pairs.json").write_text(json.dumps({
        "written": K.now(), "solved": len(sid), "solved_with_duals": len(S), "others": len(O), "k": k,
        "depth": depth, "shape": shape, "timeout": timeout, "strategies": list(strategies), "max_calls": max_calls,
        "others_with_a_pair": len({r["p"] for r in pairs}), "best_pair_kinds": counts,
        "pairs": [dict(r, law=show_law(O[r["p"]]), via=show_law(S[r["c"]]["law"])) for r in pairs]}, indent=0))
    out, calls = {}, 0
    for r in pairs:                                               # equal laws: no prover call
        if r["kind"] == "same" and r["p"] not in out:
            out[r["p"]] = {"law": show_law(O[r["p"]]), "via": show_law(S[r["c"]]["law"]),
                           "via_dual": S[r["c"]]["dual_of"] is not None, "kind": "same", "score": 0, "secs": 0.0,
                           "chain": chain_of(r["c"])}
    asked = []
    for rank in range(k):
        todo = [r for r in pairs if r["rank"] == rank and r["kind"] != "same" and r["p"] not in out]
        todo.sort(key=lambda r: r["kind"] != "instance")         # certain pairs first (stable: then id order)
        todo = todo[:max(0, max_calls - calls)]
        if not todo:
            continue
        calls += len(todo)
        res = ask([(r["p"], r["c"]) for r in todo], O, {i: e["law"] for i, e in S.items()}, out_dir,
                  f"{tag}_r{rank}", timeout, strategies, workers, batch, log)
        for r in todo:
            rec = res.get((r["p"], r["c"]), {})
            asked.append({"p": r["p"], "c": r["c"], "kind": r["kind"], "score": r["score"],
                          "status": rec.get("status"), "secs": rec.get("secs")})
            if rec.get("status") == "Theorem" and r["p"] not in out:
                ch = chain_of(r["c"])
                out[r["p"]] = {"law": show_law(O[r["p"]]), "via": show_law(S[r["c"]]["law"]),
                               "via_dual": S[r["c"]]["dual_of"] is not None, "kind": r["kind"], "score": r["score"],
                               "secs": rec.get("secs"),
                               "chain": None if ch is None else compose_trivial(S[r["c"]]["law"], rec["proof"], ch)}
    (out_dir / f"{tag}_result.json").write_text(json.dumps({
        "written": K.now(), "others": len(O), "prover_calls": calls, "asked": asked,
        "settled": {i: {x: y for x, y in e.items() if x != "chain"} | {"links": None if e["chain"] is None else len(e["chain"])}
                    for i, e in out.items()}}, indent=0))
    return out


# ------------------------------------------------------------------ transfer of models
def transfer_model(model_laws, others, out_dir=OUT, tag: str = "tm", k: int = 1, timeout: float = 2.0,
                   strategies=("D10",), workers: int = 2, batch: int = 60, max_calls: int = 60,
                   use_dual: bool = True, shape: bool = True, depth: int = 2, log=K.log) -> dict:
    """model_laws: {id: law} or a list of laws that have a certified nontrivial model.  others: {id: law} or list.
    A |= B carries A's model to B (fact M); with via_dual the model is the OPPOSITE magma of the stored model of
    the dual law.  Instance pairs are settled without a prover call (kind "same" / "instance", with sigma); the
    other candidate pairs cost one prover call each (kind "prover": the refutation text is returned).
    Returns {id: {"law", "via", "via_id", "via_dual", "kind", "sigma", "secs", "proof"}}.  The result is an
    IMPLICATION, not yet a certificate: the receiver still has to check the model against B (clause checker or
    Lean), which costs nothing extra to try."""
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    A = _ids(model_laws) if isinstance(model_laws, dict) else {f"M{n:04d}": as_law(l) for n, l in enumerate(model_laws)}
    S = _with_duals(A, use_dual)
    O = _ids(others)
    SL = {i: e["law"] for i, e in S.items()}
    pairs = candidate_pairs(SL, O, "concl", k, depth, shape)
    (out_dir / f"{tag}_pairs.json").write_text(json.dumps({
        "written": K.now(), "model_laws": len(A), "with_duals": len(S), "others": len(O), "k": k, "depth": depth,
        "pairs": [dict(r, law=show_law(O[r["c"]]), via=show_law(SL[r["p"]])) for r in pairs]}, indent=0))
    out, calls, asked = {}, 0, []

    def rec_of(r, kind, secs, proof, sigma):
        return {"law": show_law(O[r["c"]]), "via": show_law(SL[r["p"]]), "via_id": S[r["p"]]["dual_of"] or r["p"],
                "via_dual": S[r["p"]]["dual_of"] is not None, "kind": kind, "score": r["score"], "sigma": sigma,
                "secs": secs, "proof": proof}
    for r in pairs:
        if r["kind"] in ("same", "instance") and r["c"] not in out:
            th, swapped = instance_subst(O[r["c"]], SL[r["p"]])
            out[r["c"]] = rec_of(r, r["kind"], 0.0, None, {"swapped": swapped, "map": {str(v): LC.lean_term(t) for v, t in th.items()}})
    for rank in range(k):
        todo = [r for r in pairs if r["rank"] == rank and r["kind"] == "shape" and r["c"] not in out]
        todo = todo[:max(0, max_calls - calls)]
        if not todo:
            continue
        calls += len(todo)
        res = ask([(r["p"], r["c"]) for r in todo], SL, O, out_dir, f"{tag}_r{rank}", timeout, strategies, workers,
                  batch, log)
        for r in todo:
            rec = res.get((r["p"], r["c"]), {})
            asked.append({"p": r["p"], "c": r["c"], "score": r["score"], "status": rec.get("status"), "secs": rec.get("secs")})
            if rec.get("status") == "Theorem" and r["c"] not in out:
                out[r["c"]] = rec_of(r, "prover", rec.get("secs"), rec["proof"], None)
    (out_dir / f"{tag}_result.json").write_text(json.dumps({
        "written": K.now(), "others": len(O), "prover_calls": calls, "asked": asked,
        "settled": {i: {x: y for x, y in e.items() if x != "proof"} for i, e in out.items()}}, indent=0))
    return out


def implication_lean(law_a, law_b, proof_text, name: str = "imp") -> str:
    """core-Lean theorem  forall M op, (law A) -> (law B)  from one Vampire refutation of A |- B."""
    va = " ".join(f"X{v}" for v in sorted(variables(law_a[0]) | variables(law_a[1])))
    ca = LC.Clause("ax0", law_a[0], law_a[1], True)
    cb = LC.Clause("goal", law_b[0], law_b[1], True)
    body, skolems, _ = LC.link_to_lean([("ax0", law_a)], law_b, proof_text, indent="  ")
    lines = [f"theorem {name} : ∀ (M : Type) (op : M → M → M), ({ca.stmt()}) → {cb.stmt()} := by",
             "  intro M op ax0", f"  intro {' '.join(skolems)}"] + body
    return "\n".join(lines) + f"\n\n#print axioms {name}\n"


# ------------------------------------------------------------------ Lean
def lean_check(text: str, path, timeout: float = 110.0) -> dict:
    """compile a core-only Lean file; ok needs exit code 0, no error, no sorry, standard axioms only."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    t0 = time.time()
    try:
        r = subprocess.run(LEAN + [str(path)], capture_output=True, text=True, encoding="utf-8", errors="replace",
                           timeout=timeout)
        out, code = (r.stdout or "") + (r.stderr or ""), r.returncode
    except subprocess.TimeoutExpired:
        out, code = "TIMEOUT", -1
    axioms = []
    for line in out.splitlines():
        if "depends on axioms" in line:
            axioms = [a.strip() for a in line.split("[", 1)[1].rstrip("] \r").split(",")]
    bad = ("sorry" in text) or ("native_decide" in text) or ("admit" in text)
    ok = code == 0 and "error" not in out and "sorry" not in out and not bad and set(axioms) <= OK_AXIOMS
    return {"ok": ok, "code": code, "secs": round(time.time() - t0, 2), "axioms": axioms,
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest(), "file": str(path), "tail": out[-300:]}


def certify(law, chain, path) -> dict:
    """Lean file for TrivialGoal of `law` from a chain; {"ok": False, "error"} if the generator fails."""
    try:
        text = LC.full_file(as_law(law), chain)
    except Exception as e:                                        # CertError, or a parse failure in a proof text
        return {"ok": False, "error": f"{type(e).__name__}: {e}"[:300]}
    return lean_check(text, path)


# ------------------------------------------------------------------ non-target data for the pilot
def load_solved(n: int = 300) -> dict:
    """{law text: [(None, clean Vampire proof of x = y)]} for the first n rows of runs8/data/proof_rows.json."""
    rows = json.loads((LAB / "runs8/data/proof_rows.json").read_text())[:n]
    want = {"P" + hashlib.sha1(r["law"].encode()).hexdigest()[:12] + "|" + r["strategy"]: r["law"] for r in rows}
    got = {}
    with open(LAB / "runs8/data/prove_clean_t5.jsonl") as fh:
        for line in fh:
            rec = json.loads(line)
            if rec["id"] in want and rec.get("status") == "Theorem" and rec.get("proof"):
                got[want[rec["id"]]] = [(None, rec["proof"])]
    return {r["law"]: got[r["law"]] for r in rows if r["law"] in got}


def load_dev(below: int = 300) -> dict:
    laws = json.loads((LAB / "runs8/sets/dev.json").read_text())["laws"]
    return {i: t for i, t in sorted(laws.items()) if int(i[1:]) < below}


def assert_non_target(laws) -> None:
    bad = K.firewall_keys()
    hit = sum(1 for l in laws if K.key(as_law(l)) in bad)
    assert hit == 0, f"{hit} laws are behind the firewall"


def stored_direct() -> dict:
    """{dev id: best stored status} from the portfolio probes (status and seconds only)."""
    out = {}
    for name in ("triv_tier1.jsonl", "triv_tier2.jsonl"):
        p = LAB / "runs8/probe" / name
        if not p.exists():
            continue
        for line in p.read_text().splitlines():
            r = json.loads(line)
            if r.get("status") == "Theorem" or r["id"] not in out:
                out[r["id"]] = {"status": r.get("status"), "secs": r.get("secs"), "tier": name[:10]}
    return out


def generalise(law, max_vars: int = 6):
    """laws B of which `law` is an instance: one occurrence of a repeated variable of the right side replaced by a
    fresh variable (for x = T with x kept).  Canonical, distinct from the law."""
    lhs, rhs = law
    nv = len(variables(lhs) | variables(rhs))
    if nv >= max_vars:
        return []
    occ = []

    def walk(t, path):
        if is_var(t):
            occ.append((path, t))
        else:
            walk(t[0], path + (0,))
            walk(t[1], path + (1,))
    walk(rhs, ())
    out, seen = [], set()
    for path, v in occ:
        if sum(1 for _, w in occ if w == v) + (1 if lhs == v else 0) < 2:
            continue
        b = canon(lhs, LC.put(rhs, path, nv))
        if show_law(b) not in seen and b != law:
            seen.add(show_law(b))
            out.append(b)
    return out


# ------------------------------------------------------------------ commands
def cmd_pilot(a):
    solved = load_solved(a.solved)
    dev = load_dev(a.below)
    assert_non_target(list(solved) + list(dev.values()))
    t0 = time.time()
    res = transfer_trivial(solved, dev, OUT, "pilot", k=a.k, timeout=a.timeout, max_calls=a.max_calls, workers=2,
                           batch=60, depth=a.depth)
    direct = stored_direct()
    info = json.loads((OUT / "pilot_result.json").read_text())
    pj = json.loads((OUT / "pilot_pairs.json").read_text())
    asked = info["asked"]
    rows = []
    for i, e in sorted(res.items()):
        d = direct.get(i, {})
        rows.append({"id": i, "kind": e["kind"], "score": e["score"], "via_dual": e["via_dual"], "secs": e["secs"],
                     "stored_direct": d.get("status"), "stored_direct_secs": d.get("secs")})
    asked_ids = {r["p"] for r in asked}
    table = {
        "written": K.now(), "solved_laws": len(solved), "dev_laws": len(dev),
        "dev_with_a_pair": pj["others_with_a_pair"], "best_pair_kinds": pj["best_pair_kinds"],
        "prover_calls": info["prover_calls"], "dev_laws_asked": len(asked_ids),
        "asked_by_kind": {kd: sum(1 for r in asked if r["kind"] == kd) for kd in ("instance", "shape")},
        "proved_by_kind": {kd: sum(1 for r in asked if r["kind"] == kd and r["status"] == "Theorem") for kd in ("instance", "shape")},
        "settled_by_transfer": len(res),
        "settled_with_stored_direct_proof": sum(1 for r in rows if r["stored_direct"] == "Theorem"),
        "settled_without_stored_direct_proof": sum(1 for r in rows if r["stored_direct"] != "Theorem"),
        "asked_with_stored_direct_proof": sum(1 for i in asked_ids if direct.get(i, {}).get("status") == "Theorem"),
        "dev_with_stored_direct_proof": sum(1 for i in dev if direct.get(i, {}).get("status") == "Theorem"),
        "wall_secs": round(time.time() - t0, 1), "rows": rows}
    (OUT / "pilot_table.json").write_text(json.dumps(table, indent=1))
    chains = {i: {"law": e["law"], "via": e["via"], "chain": None if e["chain"] is None else
                  [[None if g is None else show_law(g), p] for g, p in e["chain"]]} for i, e in res.items()}
    (OUT / "pilot_chains.json").write_text(json.dumps(chains))
    print(json.dumps({x: y for x, y in table.items() if x != "rows"}, indent=1))
    for r in rows:
        print(r)


def _load_chains(name):
    d = json.loads((OUT / f"{name}_chains.json").read_text())
    return {i: (e["law"], None if e["chain"] is None else [(None if g is None else parse_law(g), p) for g, p in e["chain"]])
            for i, e in d.items()}


def cmd_lean(a):
    chains = _load_chains(a.what)
    outp = OUT / f"{a.what}_lean.json"
    done = json.loads(outp.read_text()) if outp.exists() else {}
    n = 0
    for i, (law, chain) in sorted(chains.items()):
        if i in done or n >= a.limit:
            continue
        n += 1
        if chain is None:
            done[i] = {"ok": False, "error": "no chain (mirror failed)"}
        else:
            done[i] = certify(law, chain, OUT / "lean" / f"{a.what}_{i.replace('~', 'd')}.lean")
            done[i]["links"] = len(chain)
        outp.write_text(json.dumps(done, indent=1))
    ok = sum(1 for r in done.values() if r.get("ok"))
    print(json.dumps({"what": a.what, "certificates": len(chains), "checked": len(done), "lean_ok": ok,
                      "failed": {i: (r.get("error") or r.get("tail", ""))[-200:] for i, r in done.items() if not r.get("ok")}}, indent=1))


def cmd_constructed(a):
    """pairs built to be instances: B = a solved law with one variable occurrence freed (so the solved law is an
    instance of B); and the dual of a solved law (settled by the mirrored chain without a prover call)."""
    solved = load_solved(a.solved)
    bad = K.firewall_keys()
    st = LAB / "runs8" / "alps_status.json"
    listed = set()
    if st.exists():                                              # key comparison only: skip anything ALPS lists
        d = json.loads(st.read_text())
        rows = d["rows"] if isinstance(d, dict) and "rows" in d else d
        rows = rows.values() if isinstance(rows, dict) else rows
        for r in rows:
            t = r.get("law") if isinstance(r, dict) else None
            if t:
                try:
                    listed.add(K.key(parse_law(t)))
                except Exception:
                    pass
    sub, others, skipped = {}, {}, 0
    for n, (law, chain) in enumerate(solved.items()):
        if len(others) >= 2 * a.n:
            break
        la = as_law(law)
        gens = [b for b in generalise(la) if K.key(b) not in bad and K.key(b) not in listed and show_law(b) not in solved]
        d = dual(la)
        if not gens or K.key(d) in bad:
            skipped += 1
            continue
        sub[law] = chain
        others[f"G{n:04d}"] = gens[0]
        others[f"D{n:04d}"] = d
    res = transfer_trivial(sub, others, OUT, "constructed", k=1, timeout=a.timeout, max_calls=60, workers=2, shape=False)
    chains = {i: {"law": e["law"], "via": e["via"], "chain": None if e["chain"] is None else
                  [[None if g is None else show_law(g), p] for g, p in e["chain"]]} for i, e in res.items()}
    (OUT / "constructed_chains.json").write_text(json.dumps(chains))
    table = {"written": K.now(), "solved_used": len(sub), "skipped": skipped, "alps_keys_excluded": len(listed),
             "constructed": len(others),
             "generalisations": sum(1 for i in others if i[0] == "G"), "duals": sum(1 for i in others if i[0] == "D"),
             "settled_generalisations": sum(1 for i in res if i[0] == "G"),
             "settled_duals": sum(1 for i in res if i[0] == "D"),
             "kinds": {kd: sum(1 for e in res.values() if e["kind"] == kd) for kd in ("same", "instance", "shape")}}
    (OUT / "constructed_table.json").write_text(json.dumps(table, indent=1))
    print(json.dumps(table, indent=1))


def cmd_models(a):
    """Reviewer's pilot of transfer_model (2026-11-16), non-target data only: model laws = the laws of
    D:/Claude/Project_LoRA/handoff/data/clause_rows.json (each with a clause program certified for exactly that law),
    others = development laws below L0300.  Instance pairs cost nothing; shape pairs cost one prover call each
    (at most --max-calls).  Every transferred model is then checked independently by the exact clause checker
    (protected.phase6.clause6.check_law on law B with A's program, branch limit 3000: it can miss, never accept a
    wrong model).  Duals are not used here (the opposite magma's program is not built).  Needs AC for the prover
    calls.  Writes models_pairs.json, models_result.json, models_table.json."""
    from protected.phase6 import clause6 as C6
    from protected.phase6 import clausedsl6 as D6
    if not K.on_ac():
        print("on battery: not run")
        return 2
    rows = json.loads(Path("D:/Claude/Project_LoRA/handoff/data/clause_rows.json").read_text())
    bad = K.firewall_keys()
    models, progs, seen, behind = {}, {}, set(), 0
    for n, r in enumerate(rows):
        if r["law"] in seen:
            continue
        seen.add(r["law"])
        if K.key(parse_law(r["law"])) in bad:                       # key comparison only; never printed, not used
            behind += 1
            continue
        models[f"R{n:04d}"] = parse_law(r["law"])
        progs[f"R{n:04d}"] = r["program"]
    dev = load_dev(a.below)
    assert_non_target(list(models.values()) + list(dev.values()))
    t0 = time.time()
    res = transfer_model(models, dev, OUT, "models", k=a.k, timeout=a.timeout, max_calls=a.max_calls, workers=2,
                         use_dual=False, depth=a.depth)
    checks = {}
    for i, e in sorted(res.items()):
        A = e["via_id"]
        LB = as_law(dev[i])
        try:
            cl = D6.parse_program(progs[A], D6.nvars(models[A]))
            ok, info = C6.check_law(LB, cl, max_branches=3000)
        except Exception as ex:                                     # noqa: BLE001
            ok, info = False, f"{type(ex).__name__}: {ex}"
        checks[i] = {"via": A, "kind": e["kind"], "clause_check_ok": bool(ok), "info": str(info)[:160]}
    info = json.loads((OUT / "models_result.json").read_text())
    table = {"written": K.now(), "model_laws": len(models), "clause_rows_laws_behind_firewall_skipped": behind,
             "dev_laws": len(dev), "prover_calls": info["prover_calls"],
             "settled_by_implication": len(res),
             "by_kind": {kd: sum(1 for e in res.values() if e["kind"] == kd) for kd in ("same", "instance", "prover")},
             "clause_checker_confirms": sum(1 for c in checks.values() if c["clause_check_ok"]),
             "wall_secs": round(time.time() - t0, 1), "checks": checks}
    (OUT / "models_table.json").write_text(json.dumps(table, indent=1))
    print(json.dumps({k: v for k, v in table.items() if k != "checks"}, indent=1))


def selftest():
    P = parse_law
    a, b = P("x = (y*x)*(z*z)"), P("x = ((y*w)*x)*((u*u)*(u*u))")
    assert is_instance(b, a) and not is_instance(a, b)
    th, sw = instance_subst(b, a)
    assert not sw and apply_subst(a, th) == b
    assert is_instance(P("(y*x)*(z*z) = x"), a) and instance_subst(P("(y*x)*(z*z) = x"), a)[1]
    assert not is_instance(P("x = (y*x)*(z*w)"), a) and is_instance(a, P("x = (y*x)*(z*w)"))
    assert skeleton(a[1], 2) == "((vv)(vv))" and skeleton(P("x = ((y*y)*x)*z")[1], 2) == "((*v)v)"
    s = "fof(f3,plain,(! [X0,X1] : m(m(X0,X1),sK0) = X1),inference(demodulation,[],[f1,f2]))."
    assert mirror_text(s) == "fof(f3,plain,(! [X0,X1] : m(sK0,m(X1,X0)) = X1),inference(demodulation,[],[f1,f2]))."
    assert mirror_text(mirror_text(s)) == s
    for g in generalise(a):
        assert is_instance(a, g) and not is_instance(g, a)
    prs = candidate_pairs({"B": a}, {"A1": b, "A2": P("x = (y*y)*(x*z)"), "A3": P("x = y*(x*z)")}, "prem", k=3)
    assert [(r["c"], r["kind"]) for r in prs] == [("A1", "instance"), ("A2", "shape")], prs
    S = _with_duals({"M": a}, True)
    assert list(S) == ["M", "M~"] and S["M~"]["law"] == dual(a)
    print("selftest ok")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["selftest", "pilot", "lean", "constructed", "models"])
    ap.add_argument("--solved", type=int, default=300)
    ap.add_argument("--below", type=int, default=300)
    ap.add_argument("--k", type=int, default=1)
    ap.add_argument("--depth", type=int, default=2)
    ap.add_argument("--timeout", type=float, default=2.0)
    ap.add_argument("--max-calls", type=int, default=60)
    ap.add_argument("--what", default="pilot")
    ap.add_argument("--limit", type=int, default=40)
    ap.add_argument("--n", type=int, default=20)
    a = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    {"selftest": lambda _: selftest(), "pilot": cmd_pilot, "lean": cmd_lean, "constructed": cmd_constructed,
     "models": cmd_models}[a.cmd](a)


if __name__ == "__main__":
    main()

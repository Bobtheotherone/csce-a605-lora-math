"""Phase 8: two non-learned candidate sources for chain legs, as matched controls for the LoRA proposer (A7:
"the best symbolic or enumerative search" and "retrieval of the training programs").  Human-written machinery; a
control only proposes, Vampire decides every leg (p8.chain.legs) and Lean accepts the chain (p8.lean_cert).

  enum       canonical small equations in size order, the same stream for every law (EnumSource)
  retrieval  proof lemmas of the nearest training laws of runs8/data/proof_rows.json (RetrievalSource)

Both expose   candidates(law_text, k, state) -> [equation]   (pairs of protected.phase5.terms5, canonical under
renaming and side swap: see orient).  `state` is the chain state of the law (p8.chain.new_state) or any dict or
None: the source keeps its cursor in it ("ctl_enum_offset" / "ctl_retr_offset", plain ints, so the cursor survives
p8.chain.dump_states / load_states) and skips the law itself and the cuts already proved.  Successive calls return
consecutive, disjoint slices of one fixed ranked list per law: a run is resumable and reproducible without a seed.

  python -m p8.controls8 pilot --arm enum|retrieval|none [--n 30 --k 32 --b 2 --workers 2]     one leg per call
  python -m p8.controls8 table                                                                 result tables
The pilot uses development laws with ids below L0300 only (runs8/sets/dev.json) and writes under
runs8/agents/controls/pilot/ (candidates on disk before the prover sees them).
"""
from __future__ import annotations

import argparse
import json
from collections import Counter
from functools import lru_cache
from itertools import islice
from pathlib import Path

from protected.phase5.terms5 import (canon, canon_term, dual, is_var, mirror, order, parse_law, rename, show,
                                     show_law, size, subterms, var_list, variables)
from p8 import common as K

ROWS = K.LAB / "runs8" / "data" / "proof_rows.json"
OUT = K.LAB / "runs8" / "agents" / "controls" / "pilot"
DEV_LIMIT = 300                                    # development ids L0300 and up stay untouched


# ------------------------------------------------------------------ equations up to renaming and side swap
def orient(eq):
    """the representative of an equation under renaming and side swap: canonical variable names, the side with more
    operations on the left, and at equal weight the alphabetically smaller text."""
    a, b = canon(eq[0], eq[1]), canon(eq[1], eq[0])
    oa, ob = order(a[0]), order(b[0])
    if oa != ob:
        return a if oa > ob else b
    return a if show_law(a) <= show_law(b) else b


def eq_key(eq) -> str:
    return show_law(orient(eq))


def admissible(eq) -> bool:
    """not reflexive (t = t, an instance of x = x) and not variable = variable (x = y, the goal itself)."""
    return eq[0] != eq[1] and not (is_var(eq[0]) and is_var(eq[1]))


def collapses(eq) -> bool:
    """True if the equation alone gives x = y in one step: one side is a variable that does not occur in the other
    side (t = w for every w, so w = t = w').  Such a candidate is the goal x = y in disguise, not a lemma: when a
    leg proves it, the law is solved in substance although p8.chain.legs records a cut and not solved=True."""
    return any(is_var(a) and a not in variables(b) for a, b in ((eq[0], eq[1]), (eq[1], eq[0])))


def _known(law_text, state) -> set:
    ks = set()
    try:
        ks.add(eq_key(parse_law(law_text)))
    except Exception:
        pass
    for c in (state or {}).get("cuts", []):
        ks.add(eq_key(parse_law(c) if isinstance(c, str) else c))
    return ks


# ------------------------------------------------------------------ (1) enumeration
@lru_cache(maxsize=None)
def shapes(n: int) -> tuple:
    """binary tree shapes with n operations (leaves are None)."""
    if n == 0:
        return (None,)
    return tuple((l, r) for a in range(n) for l in shapes(a) for r in shapes(n - 1 - a))


def _rgs(m: int, max_vars: int):
    """restricted growth strings of length m with at most max_vars values: exactly the canonical namings of m
    leaves read left to right (first occurrences are 0, 1, 2, ...)."""
    def rec(prefix, top):
        if len(prefix) == m:
            yield prefix
            return
        for v in range(min(top + 1, max_vars - 1) + 1):
            yield from rec(prefix + (v,), max(top, v))
    yield from rec((), -1)


def _fill(shape, it):
    if shape is None:
        return next(it)
    l = _fill(shape[0], it)
    return (l, _fill(shape[1], it))


def level_iter(n: int, max_vars: int = 4):
    """every admissible equation with exactly n operations in total over at most max_vars variables, once per class
    under renaming and side swap, lazily and in a fixed order: by the number of operations on the lighter (right)
    side, then by the shapes of the two sides, then by the variable naming.  Each yielded pair equals orient(pair)."""
    for b in range(0, n // 2 + 1):
        a = n - b
        for L in shapes(a):
            for R in shapes(b):
                for g in _rgs(a + b + 2, max_vars):
                    it = iter(g)
                    l = _fill(L, it)
                    r = _fill(R, it)
                    if l == r or (a == 0 and b == 0):
                        continue
                    if a == b and show_law((l, r)) > show_law(canon(r, l)):
                        continue                                    # the swapped form is the representative
                    yield (l, r)


@lru_cache(maxsize=None)
def level_size(n: int, max_vars: int = 4) -> int:
    return sum(1 for _ in level_iter(n, max_vars))


def enum_stream(max_ops: int = 5, max_vars: int = 4, offset: int = 0):
    """yields (index, equation) from index `offset` on, in size order (total operations 1, 2, ..., max_ops).  Lazy:
    a level is generated only when it is reached; whole levels before the offset are skipped by their size."""
    base = 0
    for n in range(1, max_ops + 1):
        if offset > base:
            sz = level_size(n, max_vars)
            if offset >= base + sz:
                base += sz
                continue
            it, i = islice(level_iter(n, max_vars), offset - base, None), offset
        else:
            it, i = level_iter(n, max_vars), base
        for e in it:
            yield i, e
            i += 1
        base = i


class EnumSource:
    """law-independent enumerative control: the next k equations of enum_stream that are not the law or a cut."""
    name = "enum"

    def __init__(self, max_ops: int = 5, max_vars: int = 4, skip_collapse: bool = False):
        self.max_ops, self.max_vars, self.skip_collapse = max_ops, max_vars, skip_collapse

    def spec(self) -> dict:
        return {"source": self.name, "max_ops": self.max_ops, "max_vars": self.max_vars, "skip_collapse": self.skip_collapse}

    def candidates(self, law_text, k, state=None) -> list:
        state = {} if state is None else state
        off = int(state.get("ctl_enum_offset", 0))
        known = _known(law_text, state)
        out = []
        if k > 0:
            for i, e in enum_stream(self.max_ops, self.max_vars, off):
                off = i + 1
                if show_law(e) in known or (self.skip_collapse and collapses(e)):
                    continue
                out.append(e)
                if len(out) >= k:
                    break
        state["ctl_enum_offset"] = off
        return out


# ------------------------------------------------------------------ (2) retrieval
def _mark(t, x):
    """t with the law's left-hand variable renamed to 0 and its other variables to 1, 2, ... in order of occurrence."""
    m = {x: 0}
    for v in var_list(t):
        if v not in m:
            m[v] = len(m)
    return rename(t, m)


def features(law) -> Counter:
    """the multiset of subterm patterns of a law: every non-variable subterm of both sides, once with its variables
    renamed by first occurrence ("a:", the shape with its pattern of repeated variables) and, for a law x = T, once
    with x kept apart from the other variables ("x:", where the left-hand variable sits).  Invariant under renaming
    the law's variables; the dual law has the mirrored patterns."""
    c = Counter()
    x = law[0] if is_var(law[0]) else None
    for side in law:
        for s in subterms(side):
            if is_var(s):
                continue
            c["a:" + show(canon_term(s))] += 1
            if x is not None:
                c["x:" + show(_mark(s, x))] += 1
    return c


def jaccard(a: Counter, b: Counter) -> float:
    """weighted Jaccard similarity of two multisets: sum of min counts / sum of max counts, in [0, 1]; 1 - jaccard
    is a metric on multisets."""
    if not a or not b:
        return 0.0
    inter = sum(min(v, b[k]) for k, v in a.items() if k in b)
    return inter / (sum(a.values()) + sum(b.values()) - inter)


class RetrievalSource:
    """retrieval control.  Distance between laws: 1 - weighted Jaccard similarity of their subterm-pattern
    multisets (features).  Why this one: a superposition proof starts by overlapping subterms of the law with each
    other, so laws that share subterm patterns share early critical pairs, and those are the lemmas of the stored
    proofs; the similarity is canonical (no edit costs to choose), symmetric, invariant under renaming and costs
    microseconds per pair, where a tree edit distance on the right-hand side counts one renamed leaf as one edit
    although it changes the consequences of the law completely.
    Every training law also enters mirrored (if L proves W, the dual of L proves the dual of W), so a law is matched
    in the orientation that fits.  Training laws of the query's own class (p8.common.key: renaming, side swap,
    duality) are never used.  Lemma ranking: similarity-weighted votes over the `neighbours` nearest entries (sum of
    the similarities of the entries whose proof has the lemma), ties by the nearest entry, then by proof order."""
    name = "retrieval"

    def __init__(self, rows_path=ROWS, neighbours: int = 40, use_dual: bool = True, max_size: int = 45,
                 split: str = "train", with_laws: bool = True):
        """split 'train': index only the rows the LoRA trains on (p8.steps8.is_dev false), so that the control
        retrieves exactly 'the training programs' (A7) and held-out step-row laws stay held out; 'all': every row.
        with_laws: propose first the training LAWS that are substitution instances of the query law or of its dual
        (the query proves such a law in one step, and the law is trivial): the retrieval path that the class-key
        firewall does not see (runs8/agents/redteam: 14 development laws below L0300 have one)."""
        assert split in ("train", "all")
        self.rows_path, self.neighbours, self.use_dual, self.max_size = Path(rows_path), neighbours, use_dual, max_size
        self.split, self.with_laws = split, with_laws
        self.rows = json.loads(self.rows_path.read_text())
        if split == "train":
            from p8.steps8 import is_dev
            self.indexed = [j for j, r in enumerate(self.rows) if not is_dev(r["law"])]
        else:
            self.indexed = list(range(len(self.rows)))
        self.items = []                                             # (class key, features, row index, mirrored)
        self.laws = {}                                              # row index -> parsed law
        for j in self.indexed:
            law = parse_law(self.rows[j]["law"])
            self.laws[j] = law
            kk = K.key(law)
            self.items.append((kk, features(law), j, False))
            if use_dual:
                d = dual(law)
                if d != law:
                    self.items.append((kk, features(d), j, True))
        self._lem, self._ranked = {}, {}

    def spec(self) -> dict:
        return {"source": self.name, "rows": str(self.rows_path), "rows_sha256": K.sha_file(self.rows_path),
                "n_rows": len(self.rows), "n_indexed": len(self.indexed), "split": self.split,
                "with_laws": self.with_laws, "neighbours": self.neighbours, "use_dual": self.use_dual,
                "max_size": self.max_size, "distance": "1 - weighted Jaccard of subterm-pattern multisets"}

    def instance_laws(self, law_text) -> list:
        """indexed training laws (oriented equations) that are substitution instances of the law or of its dual and
        not of the law's class, in row order.  The query law proves each of them in one instantiation step."""
        from protected.phase5.rewrite5 import match
        law = parse_law(law_text)
        kq = K.key(law)
        pats = [v for v in {law, dual(law)} if isinstance(v[0], int)]
        out = []
        for j in self.indexed:
            L = self.laws[j]
            if K.key(L) == kq:
                continue
            for V in pats:
                if order(L[1]) >= order(V[1]) and match(V, L, {}) is not None:
                    out.append(orient(L))
                    break
        return out

    def lemmas(self, j: int, mirrored: bool) -> list:
        """admissible lemmas of training row j in proof order (mirrored for the dual entry), oriented."""
        if (j, mirrored) not in self._lem:
            out, seen = [], set()
            for t in self.rows[j]["lemmas"]:
                try:
                    e = parse_law(t)
                except Exception:
                    continue
                if mirrored:
                    e = canon(mirror(e[0]), mirror(e[1]))
                if not admissible(e) or size(e[0]) + size(e[1]) > self.max_size:
                    continue
                e = orient(e)
                kk = show_law(e)
                if kk not in seen:
                    seen.add(kk)
                    out.append(e)
            self._lem[(j, mirrored)] = out
        return self._lem[(j, mirrored)]

    def neighbours_of(self, law_text) -> list:
        """[(similarity, item index)] of the nearest training entries of another class, nearest first."""
        law = parse_law(law_text)
        kq, f = K.key(law), features(law)
        sims = []
        for idx, (kk, g, j, mir) in enumerate(self.items):
            if kk == kq:
                continue                                            # never the proof of a law of the same class
            s = jaccard(f, g)
            if s > 0:
                sims.append((s, idx))
        sims.sort(key=lambda t: (-t[0], t[1]))
        return sims[:self.neighbours]

    def ranked(self, law_text) -> list:
        """[(equation, score, number of neighbours with it, rank of the nearest of them)], best first.  With
        with_laws, the instance-related training laws come first (score inf, rank -1)."""
        if law_text not in self._ranked:
            score, cnt, first = {}, {}, {}
            for rank, (s, idx) in enumerate(self.neighbours_of(law_text)):
                _, _, j, mir = self.items[idx]
                for pos, e in enumerate(self.lemmas(j, mir)):
                    kk = show_law(e)
                    score[kk] = score.get(kk, 0.0) + s
                    cnt[kk] = cnt.get(kk, 0) + 1
                    first.setdefault(kk, (rank, pos, e))
            keys = sorted(score, key=lambda kk: (-round(score[kk], 9), first[kk][0], first[kk][1]))
            lead, seen = [], set()
            if self.with_laws:
                for e in self.instance_laws(law_text):
                    if show_law(e) not in seen and size(e[0]) + size(e[1]) <= self.max_size:
                        seen.add(show_law(e))
                        lead.append((e, float("inf"), 0, -1))
            self._ranked[law_text] = lead + [(first[kk][2], round(score[kk], 6), cnt[kk], first[kk][0])
                                             for kk in keys if kk not in seen]
        return self._ranked[law_text]

    def candidates(self, law_text, k, state=None) -> list:
        state = {} if state is None else state
        ranked = self.ranked(law_text)
        off = int(state.get("ctl_retr_offset", 0))
        known = _known(law_text, state)
        out = []
        while off < len(ranked) and len(out) < k:
            e = ranked[off][0]
            off += 1
            if show_law(e) in known:
                continue
            out.append(e)
        state["ctl_retr_offset"] = off
        return out


class NoSource:
    """the empty control: no candidates, the prover alone at the same leg time (what a leg solves without help)."""
    name = "none"

    def spec(self) -> dict:
        return {"source": self.name}

    def candidates(self, law_text, k, state=None) -> list:
        return []


_CACHE = {}


def source(name: str, **kw):
    """'enum', 'retrieval' or 'none'; default-configured sources are built once per process."""
    cls = {"enum": EnumSource, "retrieval": RetrievalSource, "none": NoSource}[name]
    if kw:
        return cls(**kw)
    if name not in _CACHE:
        _CACHE[name] = cls()
    return _CACHE[name]


def candidates(law_text, k, state=None, arm: str = "enum") -> list:
    return source(arm).candidates(law_text, k, state)


ARM_SOURCES = ("enum", "retrieval", "cutlib", "none")


def control_texts(arm: str, states: dict, live: list, k: int) -> dict:
    """one round of a control ARM in the format that p8.arm8.run writes to texts_r<k>.json: {law id: [equation text]}.
    The cursor of each law is kept in its chain state as a plain int (ctl_enum_offset, ctl_retr_offset,
    ctl_lib_offset), which p8.chain.dump_states / load_states preserve, so a resumed run continues where it stopped.
    Hook for p8.arm8 (read-only here): patch P7 of research/PHASE8_DESIGN.md, section 9."""
    assert arm in ARM_SOURCES, arm
    out = {}
    for i in live:
        s = states[i]
        if arm == "cutlib":
            from p8 import cutlib8
            eqs = cutlib8.next_candidates(s["law"], k, s)
        else:
            eqs = source(arm).candidates(s["law"], k, s)
        out[i] = [show_law(e) for e in eqs]
    return out


# ------------------------------------------------------------------ pilot on development laws below L0300
def pilot_laws(n: int) -> dict:
    """n development laws spread evenly over the ids L0000 .. L0299 (never an id of L0300 or above)."""
    laws = json.loads((K.LAB / "runs8" / "sets" / "dev.json").read_text())["laws"]
    assert 1 <= n <= 40
    avail = sorted(i for i in laws if int(i[1:]) < DEV_LIMIT)       # the ids have gaps
    ids = avail[::max(1, len(avail) // n)][:n]
    assert len(ids) == n and all(int(i[1:]) < DEV_LIMIT for i in ids)
    return {i: laws[i] for i in ids}


def cmd_pilot(a):
    """one leg of one arm: fresh candidates (and the undecided rest of the previous leg) -> one prover call per law."""
    from p8 import chain as CH
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    assert a.b <= 5 and a.workers <= 2 and a.n * 2 <= 60, "rule 2 of the push: small batches only"
    laws = pilot_laws(a.n)
    src = source(a.arm)
    sf, pf = out / f"states_{a.arm}.json", out / f"pending_{a.arm}.json"
    states = CH.load_states(sf) if sf.exists() else {i: CH.new_state(t) for i, t in laws.items()}
    pending = json.loads(pf.read_text()) if pf.exists() else {}
    leg = len(list(out.glob(f"cands_{a.arm}_leg*.json"))) + 1
    live = [i for i, s in states.items() if not s["solved"] and (s["cuts"] or not a.close)]
    cands = {}
    for i in live:
        if a.close:                                 # closing leg: x = y alone, from the law and the cuts proved so far
            cands[i] = []
            continue
        old = [parse_law(t) for t in pending.get(i, [])]
        new = src.candidates(states[i]["law"], a.k, states[i])
        seen, cs = set(), []
        for e in old + new:
            if show_law(e) not in seen:
                seen.add(show_law(e))
                cs.append(e)
        cands[i] = cs
    (out / f"cands_{a.arm}_leg{leg}.json").write_text(json.dumps(                   # provenance before the prover
        {"arm": a.arm, "leg": leg, "close": bool(a.close), "written": K.now(), "spec": src.spec(), "k": a.k, "b": a.b,
         "cands": {i: [show_law(e) for e in cs] for i, cs in cands.items()}}))
    before = {i: len(states[i]["cuts"]) for i in live}
    if live:
        CH.legs(states, cands, a.b, out / "legs", f"{a.arm}_leg{leg}", a.workers, max_rounds=1)
    new_pending = {}
    for i in live:
        s = states[i]
        got = len(s["cuts"]) - before[i]
        s.setdefault("history", []).append({"leg": leg, "close": bool(a.close), "offered": len(cands[i]), "new_cuts": got,
                                            "solved": s["solved"]})
        if got and not s["solved"]:
            proved = {show_law(c) for c in s["cuts"]}
            new_pending[i] = [show_law(e) for e in cands[i] if show_law(e) not in proved]
    CH.dump_states(states, sf)
    if not a.close:
        pf.write_text(json.dumps(new_pending))
    K.log(f"pilot {a.arm} leg {leg}{' (closing: x = y alone)' if a.close else ''}: live {len(live)}, "
          f"new cut {sum(1 for i in live if len(states[i]['cuts']) > before[i])}, "
          f"solved so far {sum(s['solved'] for s in states.values())} of {len(states)}")


def cmd_table(a):
    from p8 import chain as CH
    out = Path(a.out)
    table = {"written": K.now(), "arms": {}}
    print(f"{'arm':10s} {'laws':>4s} {'legs':>4s} {'offered':>7s} {'cuts':>4s} {'laws with cut':>13s} {'solved':>6s} {'prover s':>8s}")
    for sf in sorted(out.glob("states_*.json")):
        arm = sf.stem[len("states_"):]
        st = CH.load_states(sf)
        row = {"laws": len(st), "legs": max(s["legs"] for s in st.values()), "offered": sum(s["tried"] for s in st.values()),
               "cuts": sum(len(s["cuts"]) for s in st.values()), "laws_with_cut": sum(1 for s in st.values() if s["cuts"]),
               "solved": sum(1 for s in st.values() if s["solved"]), "prover_secs": round(sum(s["secs"] for s in st.values()), 1),
               "solved_ids": sorted(i for i, s in st.items() if s["solved"]),
               "per_law": {i: {"cuts": [show_law(c) for c in s["cuts"]], "solved": s["solved"], "legs": s["legs"],
                               "offered": s["tried"], "secs": s["secs"]} for i, s in st.items()}}
        table["arms"][arm] = row
        print(f"{arm:10s} {row['laws']:4d} {row['legs']:4d} {row['offered']:7d} {row['cuts']:4d} {row['laws_with_cut']:13d} "
              f"{row['solved']:6d} {row['prover_secs']:8.1f}")
    (out / "table.json").write_text(json.dumps(table, indent=1))
    print("solved ids:", {arm: r["solved_ids"] for arm, r in table["arms"].items()})


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["pilot", "table"])
    ap.add_argument("--arm", default="enum", choices=["enum", "retrieval", "none"])
    ap.add_argument("--n", type=int, default=30)
    ap.add_argument("--k", type=int, default=32)
    ap.add_argument("--b", type=float, default=2)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--out", default=str(OUT))
    ap.add_argument("--close", action="store_true", help="closing leg: no candidates, x = y from the law and its cuts")
    a = ap.parse_args(argv)
    K.low_priority()
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    import sys
    sys.exit(main() or 0)

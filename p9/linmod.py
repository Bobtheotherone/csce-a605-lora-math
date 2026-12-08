"""p9.linmod: nontrivial FINITE models of a magma law in the linear family over matrix rings.

    x * y  =  A x + B y        on the vectors (F_p)^d,   A, B  d x d matrices over F_p        (size p^d)
    (and, since 2026-12-01, the same over Z_m for a composite modulus m, e.g. the families 4x2, 8x2, 9x2: modules
    that are not vector spaces; the conditions are the same word identities, read modulo m)

A law x = t holds in such a magma iff, for every variable v, the sum over the leaves v of t of the WORD of A and B
read along the path from the root to the leaf (left step: A, right step: B) equals the identity for v = x and zero
for the others.  So for fixed (p, d) the family is searched COMPLETELY: every pair (A, B), with A taken up to
conjugation (the conditions are invariant under A, B -> S A S^-1, S B S^-1; representatives of the conjugacy classes
are computed by orbit enumeration and their number is printed against the known count).

What the lab had (p8.finmodel): sizes 2 and 3 exhaustively, x*y = a x + b y + c over Z_2..Z_30, GF(4), GF(8), GF(9),
and 1.2 s of local search.  New here: prime fields beyond 30 (d = 1), and non-commuting A, B (d >= 2), which no
commutative ring gives.

A model found is a finite magma table; it is checked by table evaluation over ALL assignments, by code that does
not know the table came from matrices: p8.finmodel.check_table (numpy) and check_table_slow (plain Python) when the
number of assignments allows, and always by the chunked numpy check of this module.  A law with a nontrivial finite
model is not an Austin law; for an ALPS-OPEN class that settles the entry as "has a finite model".
ALARM SETS: laws certified or proved to have no nontrivial finite model must get no model.

  python -m p9.linmod dev   --out runs9/linmod/dev.jsonl                 A4's development sets (status labels only)
  python -m p9.linmod run   --laws <file.json> --out <file.jsonl> [--families ...]
  python -m p9.linmod table --out <file.jsonl>
  python -m p9.linmod one "<law>"
Symbolic; no model, no learning.  Human-written machinery (rule A1): this module (Claude, lab agent, 2026-11-30);
the table checkers are the lab's (p8/finmodel.py, 2026-11-13).
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import sys
import time
from pathlib import Path

import numpy as np

LAB = Path(__file__).resolve().parents[1]
PRIMES = [p for p in range(2, 1000) if all(p % q for q in range(2, int(p ** 0.5) + 1))]
# families in the order of the model's size p^d; (p, d)
_FAM = [(p, 1) for p in PRIMES if p <= 127] + [(2, 2), (2, 3), (3, 2), (2, 4), (5, 2), (3, 3), (7, 2)]
DEFAULT = ",".join(f"{p}x{d}" for p, d in sorted(_FAM, key=lambda f: (f[0] ** f[1], f[1])))
CHUNK = 100_000           # pairs per batch.  2026-11-30 18:49: 16 workers at 400,000 pairs of int64 matrices held
#                           3.1 to 4.1 GB each (kernel OOM report) and exhausted the machine.  Now int32 and a quarter
#                           of the batch; the peak per process is MEASURED (python -m p9.linmod mem) before a pool run.


def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def rj(p):
    p = Path(p)
    out = []
    if p.exists():
        for l in p.read_text(encoding="utf-8").splitlines():
            if l.strip():
                try:
                    out.append(json.loads(l))
                except json.JSONDecodeError:
                    pass
    return out


# -------------------------------------------------------------------------------------------- matrices over F_p
_MATS = {}
_REPS = {}


def all_mats(p, d):
    """Every d x d matrix over F_p, shape (p^(d*d), d, d); matrix number m has entries the base-p digits of m."""
    key = (p, d)
    if key not in _MATS:
        P = p ** (d * d)
        m = np.arange(P, dtype=np.int64)
        ent = np.empty((P, d * d), dtype=np.int32)
        for k in range(d * d):
            ent[:, k] = m % p
            m = m // p
        _MATS[key] = ent.reshape(P, d, d)
    return _MATS[key]


def _num(M, p):
    d = M.shape[-1]
    w = p ** np.arange(d * d, dtype=np.int64)
    return (M.reshape(M.shape[0], d * d).astype(np.int64) * w).sum(axis=1)


def _inv_mod(g, p):
    """Inverse of one d x d matrix over F_p by Gauss-Jordan (g is invertible by construction)."""
    d = g.shape[0]
    a = np.concatenate([g % p, np.eye(d, dtype=np.int64)], axis=1)
    for c in range(d):
        r = next(i for i in range(c, d) if a[i, c] % p)
        a[[c, r]] = a[[r, c]]
        a[c] = (a[c] * pow(int(a[c, c]), -1, p)) % p
        for i in range(d):
            if i != c:
                a[i] = (a[i] - a[i, c] * a[c]) % p
    return a[:, d:]


def class_reps(p, d):
    """One matrix number per conjugacy class of M_d(F_p): orbits of conjugation by generators of GL_d(F_p)
    (the transvections I + E_ij and diag(g, 1, .., 1), g a generator of F_p^*), by union-find."""
    key = (p, d)
    if key in _REPS:
        return _REPS[key]
    mats = all_mats(p, d)
    P = mats.shape[0]
    if d == 1:
        _REPS[key] = np.arange(P)
        return _REPS[key]
    gens = []
    for i in range(d):
        for j in range(d):
            if i != j:
                g = np.eye(d, dtype=np.int64)
                g[i, j] = 1
                gens.append(g)
    if p in PRIMES:
        if p > 2:
            gg = next(g for g in range(2, p) if len({pow(g, k, p) for k in range(1, p)}) == p - 1)
            g = np.eye(d, dtype=np.int64)
            g[0, 0] = gg
            gens.append(g)
    else:                                                # Z_m with m composite: every unit on the diagonal
        from math import gcd
        for u in range(2, p):
            if gcd(u, p) == 1:
                g = np.eye(d, dtype=np.int64)
                g[0, 0] = u
                gens.append(g)
    parent = np.arange(P)

    def find_all():
        nonlocal parent
        while True:
            nxt = parent[parent]
            if np.array_equal(nxt, parent):
                return
            parent = nxt
    for g in gens:
        gi = _inv_mod(g, p)
        img = _num((g @ mats % p) @ gi % p, p)           # the conjugate of every matrix, as a matrix number
        changed = True
        while changed:                                   # merge m with img[m]: iterate min-label propagation
            find_all()
            a, b = parent, parent[img]
            lo = np.minimum(a, b)
            changed = bool(np.any(lo != a) or np.any(lo != b))
            np.minimum.at(parent, a, lo)
            np.minimum.at(parent, b, lo)
    find_all()
    _REPS[key] = np.unique(parent)
    return _REPS[key]


def expected_classes(p, d):
    """The known number of conjugacy classes of M_d(F_p); None for a composite modulus (then the representatives
    are orbits of a subgroup of the invertible matrices: possibly more than necessary, never fewer)."""
    if p not in PRIMES:
        return None
    return {1: p, 2: p * p + p, 3: p ** 3 + p * p + p, 4: p ** 4 + p ** 3 + 2 * p * p + p}.get(d)


# --------------------------------------------------------------------------------------------------- the search
def _walk(u, W, A, B, p, acc):
    """Module-level on purpose.  As an inner function this recursion referred to itself through its closure, a
    reference cycle that kept every batch's arrays alive until the cycle collector ran: the cause of the
    out-of-memory stop of 2026-11-30 18:49 (measured 2026-12-01: 0.86 GB for one process where 0.05 GB is live)."""
    if isinstance(u, int):
        acc[u] = W if u not in acc else (acc[u] + W) % p
        return
    _walk(u[0], (W @ A) % p, A, B, p, acc)
    _walk(u[1], (W @ B) % p, A, B, p, acc)


def _solutions(law, A, B, p):
    """Indices i with (A[i], B[i]) a model of the law.  A, B: (N, d, d)."""
    x, t = law
    N, d = A.shape[0], A.shape[-1]
    eye = np.broadcast_to(np.eye(d, dtype=A.dtype), (N, d, d))
    acc = {}
    _walk(t, eye, A, B, p, acc)
    if x not in acc:
        return np.empty(0, dtype=np.int64)
    ok = np.all(acc[x] % p == eye, axis=(1, 2))
    for v, W in acc.items():
        if v != x:
            ok &= np.all(W % p == 0, axis=(1, 2))
    return np.nonzero(ok)[0]


def search(law, p, d, limit=4):
    """[(A, B)] (lists of lists), at most `limit`; complete for the family (p, d).  Returns (models, pairs tried)."""
    mats = all_mats(p, d)
    reps = class_reps(p, d)
    P = mats.shape[0]
    out, tried = [], 0
    per = max(1, CHUNK // P)
    for s in range(0, len(reps), per):
        ra = reps[s:s + per]
        A = np.repeat(mats[ra], P, axis=0)
        B = np.tile(mats, (len(ra), 1, 1))
        tried += A.shape[0]
        for i in _solutions(law, A, B, p).tolist():
            out.append((A[i].tolist(), B[i].tolist()))
            if len(out) >= limit:
                return out, tried
    return out, tried


def table_of(A, B, p):
    """The magma table of x*y = A x + B y on (F_p)^d; the vector v has the number sum v_i p^i."""
    A, B = np.array(A, dtype=np.int64), np.array(B, dtype=np.int64)
    d = A.shape[0]
    n = p ** d
    vec = np.empty((n, d), dtype=np.int64)
    m = np.arange(n, dtype=np.int64)
    for k in range(d):
        vec[:, k] = m % p
        m = m // p
    w = p ** np.arange(d, dtype=np.int64)
    ax = (vec @ A.T) % p                                  # (n, d): A x
    by = (vec @ B.T) % p
    return (((ax[:, None, :] + by[None, :, :]) % p) * w).sum(axis=2)


def _tev(u, env, T):
    return env[u] if isinstance(u, int) else T[_tev(u[0], env, T), _tev(u[1], env, T)]


def full_check(table, law, chunk=1_000_000, max_total=200_000_000, sample=2_000_000):
    """Number of violated assignments by table lookups only (chunked numpy): over ALL assignments when there are at
    most max_total of them, otherwise over `sample` random ones (the third value says which)."""
    T = np.asarray(table, dtype=np.int64)
    n = T.shape[0]
    x, t = law
    vs = sorted(_vars(t) | {x})
    k = len(vs)
    total = n ** k
    bad = 0
    if total > max_total:
        rng = np.random.default_rng(0)
        for s in range(0, sample, chunk):
            env = {v: rng.integers(0, n, size=min(chunk, sample - s), dtype=np.int64) for v in vs}
            bad += int(np.count_nonzero(_tev(t, env, T) != env[x]))
        return bad, sample, False
    for s in range(0, total, chunk):
        idx = np.arange(s, min(total, s + chunk), dtype=np.int64)
        env = {v: (idx // (n ** j)) % n for j, v in enumerate(vs)}
        bad += int(np.count_nonzero(_tev(t, env, T) != env[x]))
    return bad, total, True


def _vars(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, int):
        acc.add(t)
    else:
        _vars(t[0], acc)
        _vars(t[1], acc)
    return acc


def find(law, families, lab_cap=3_000_000, slow_cap=300_000):
    """The first model in the order of `families`, with its checks, or None; and the list of families tried."""
    from p8 import finmodel as FM
    tried = []
    for p, d in families:
        ms, n_pairs = search(law, p, d, limit=1)
        tried.append([p, d, n_pairs])
        if not ms:
            continue
        A, B = ms[0]
        T = table_of(A, B, p)
        n = T.shape[0]
        bad, total, exhaustive = full_check(T, law)
        rec = {"p": p, "d": d, "n": n, "A": A, "B": B, "commuting": bool(np.array_equal(np.array(A) @ np.array(B) % p,
                                                                                         np.array(B) @ np.array(A) % p)),
               "full_check": {"violations": bad, "assignments": total, "exhaustive": exhaustive}}
        if total <= lab_cap:
            r = FM.check_table(T.tolist(), law)
            rec["lab_check_table"] = {k: (v if isinstance(v, (int, float, str, bool, type(None))) else str(v)[:60])
                                      for k, v in r.items()}
        if total <= slow_cap:
            rec["lab_check_table_slow_violations"] = int(FM.check_table_slow(T.tolist(), law))
        return rec, tried
    return None, tried


# ---------------------------------------------------------------------------------------------------- commands
_G = {}


def _task(it):
    from protected.phase5.terms5 import parse_law
    c0 = time.process_time()
    law = parse_law(it["law"])
    try:
        m, tried = find(law, _G["families"])
    except MemoryError:
        m, tried = None, [["memory", 0, 0]]
    return {"id": it["id"], "law": it["law"], "set": it.get("set"), "expect": it.get("expect"), "model": m,
            "families": len(tried), "pairs": sum(t[2] for t in tried), "cpu": round(time.process_time() - c0, 2)}


def _fams(s):
    return [tuple(int(z) for z in f.split("x")) for f in s.split(",") if f]


def _run(a, items, head):
    from p9 import pool9
    fams = _fams(a.families)
    for p, d in fams:                                     # the tables of matrices are built once, before the fork
        r = class_reps(p, d)
        e = expected_classes(p, d)
        if d > 1 and e is not None and len(r) != e:
            raise SystemExit(f"conjugacy classes of M_{d}(F_{p}): {len(r)} found, {e} expected")
    _G["families"] = fams
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), **head, "n": len(items), "families": a.families,
                                 "classes": {f"{p}x{d}": int(len(class_reps(p, d))) for p, d in fams if d > 1},
                                 "host": os.uname().nodename, "python": sys.version.split()[0], "numpy": np.__version__,
                                 "sha256": {f: sha(LAB / f) for f in ("p9/linmod.py", "p8/finmodel.py")}}) + "\n")
    todo = [it for it in items if it["id"] not in done]
    print(f"{now()} {len(items)} laws, {len(done)} done, {len(todo)} to do; families {len(fams)} "
          f"(sizes {fams[0][0] ** fams[0][1]} to {max(p ** d for p, d in fams)})", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "law": item["law"], "set": item.get("set"), "expect": item.get("expect"),
                   "model": None, **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    dn, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.per_task, on_result=on_result,
                          mem_gb=a.mem_gb)
    fh.close()
    print(f"{now()} this call: {dn} laws, {k} killed at {a.per_task} s, {'wall limit' if st else 'complete'}, "
          f"{time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_dev(a):
    """A4's development sets (status labels only).  HAS_FINITE_MODEL: how many get a model of this family (power).
    NO_FINITE_MODEL, TRIVIAL, KNOWN_AUSTIN_10: none may get one (alarm)."""
    import random
    ds = json.loads((LAB / "runs8/swarm/A4/devsets.json").read_text())
    items = []
    for name, expect in (("HAS_FINITE_MODEL", None), ("NO_FINITE_MODEL", "none"), ("KNOWN_AUSTIN_10", "none"),
                         ("TRIVIAL", "none")):
        rows = [{"id": f"{name}:{k}", "law": d["law"], "set": name, "expect": expect} for k, d in enumerate(ds["sets"][name])]
        random.Random(0).shuffle(rows)
        items += rows[:a.n]
    _run(a, items, {"dev": True, "source": "runs8/swarm/A4/devsets.json"})


def cmd_run(a):
    laws = json.loads((LAB / a.laws).read_text())
    laws = laws["laws"] if isinstance(laws, dict) else laws
    _run(a, laws, {"laws_file": a.laws, "laws_sha256": sha(LAB / a.laws)})


def cmd_table(a):
    rows = [r for r in rj(LAB / a.out) if "id" in r]
    head = next((r for r in rj(LAB / a.out) if r.get("header")), {})
    print(f"file {a.out}: laws {len(rows)} of {head.get('n')}; killed or crashed {sum(1 for r in rows if r.get('killed') or r.get('crashed'))}")
    by = collections.defaultdict(list)
    for r in rows:
        by[r.get("set") or "?"].append(r)
    for name, rs in sorted(by.items()):
        ms = [r for r in rs if r["model"]]
        okk = [r for r in ms if r["model"]["full_check"]["violations"] == 0]
        sizes = dict(sorted(collections.Counter(r["model"]["n"] for r in okk).items()))
        print(f"  {name:34} laws {len(rs):5d} | with a model {len(ms):5d} | all assignments checked, 0 violations {len(okk):5d} | "
              f"non-commuting A, B {sum(1 for r in okk if not r['model']['commuting']):4d} | sizes {sizes}")
        slow = [r for r in okk if "lab_check_table_slow_violations" in r["model"]]
        if slow:
            print(f"  {'':34} the lab's plain-Python checker on {len(slow)} of them: violations "
                  f"{sum(r['model']['lab_check_table_slow_violations'] for r in slow)}")
    al = [r for r in rows if r.get("expect") == "none"]
    print(f"ALARM SET: laws that must have no nontrivial finite model and got one: {sum(1 for r in al if r['model'])} of {len(al)}")


def cmd_mem(a):
    """Peak resident memory of ONE process on one law over the families, under a hard address-space limit."""
    import resource
    from protected.phase5.terms5 import parse_law
    lim = int(a.limit_gb * 2 ** 30)
    resource.setrlimit(resource.RLIMIT_AS, (lim, lim))
    law = parse_law(a.law_text[0])
    worst = 0.0
    for p, d in _fams(a.families):
        t0 = time.time()
        ms, n_pairs = search(law, p, d, limit=1)
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2 ** 20
        if rss > worst + 0.01 or d > 1:
            print(f"  family {p}x{d}: pairs {n_pairs:8d}, {time.time() - t0:5.2f} s, peak RSS so far {rss:.2f} GB, model {bool(ms)}", flush=True)
        worst = max(worst, rss)
    print(f"peak RSS of the process: {worst:.2f} GB (limit {a.limit_gb} GB, batch {CHUNK} pairs)")


def cmd_one(a):
    from protected.phase5.terms5 import parse_law
    m, tried = find(parse_law(a.law_text[0]), _fams(a.families))
    print(json.dumps({"model": m, "tried": tried}, indent=1))


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.linmod")
    ap.add_argument("cmd", choices=["dev", "run", "table", "one", "mem"])
    ap.add_argument("law_text", nargs="*")
    ap.add_argument("--laws", default="")
    ap.add_argument("--out", default="runs9/linmod/dev.jsonl")
    ap.add_argument("--families", default=DEFAULT)
    ap.add_argument("--n", type=int, default=300)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--wall", type=float, default=280.0)
    ap.add_argument("--per-task", dest="per_task", type=float, default=120.0)
    ap.add_argument("--limit-gb", dest="limit_gb", type=float, default=3.0)
    ap.add_argument("--mem-gb", dest="mem_gb", type=float, default=3.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()

"""p9.timod: nontrivial finite models of a magma law among the TRANSLATION-INVARIANT magmas of small abelian groups.

    x * y  =  x + f(y - x)        on an abelian group G,   f : G -> G  any function          (size |G|)

Translation by an element of G is an automorphism of such a magma, so a law  x = t  holds iff it holds at x = 0.
For a fixed group the family has |G|^|G| members and is searched COMPLETELY: every f, in batches, with the
assignments of the remaining variables applied one after another as filters (most candidates fall at the first).
The linear magmas a x + b y with a + b = 1 are the case f(h) = b h; everything else here is non-linear, and no
linear search (p9.linmod, p8.finmodel) can find it.  The family is the workhorse of the Equational Theories Project
for small counterexamples (its blueprint, chapter on translation-invariant models).

A model found is a table of at most 9 elements; it is checked by p8.finmodel.check_table and check_table_slow
(two independent table checkers, all assignments).  A law with a nontrivial finite model is not an Austin law.
ALARM SETS: laws certified or proved to have no nontrivial finite model must get no model.

  python -m p9.timod dev  --out runs9/timod/dev.jsonl
  python -m p9.timod run  --laws <file.json> --out <file.jsonl> [--groups Z2,..,Z8,Z2xZ2,Z2xZ4,Z2xZ2xZ2]
  python -m p9.timod table --out <file.jsonl>
  python -m p9.timod one "<law>"
Symbolic; no model, no learning.  Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import os
import sys
import time
from pathlib import Path

import numpy as np

LAB = Path(__file__).resolve().parents[1]
DEFAULT = "Z2,Z3,Z4,Z2xZ2,Z5,Z6,Z7,Z8,Z2xZ4,Z2xZ2xZ2"
CHUNK = 1_000_000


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


def group(name):
    """Addition and subtraction tables of a product of cyclic groups 'Z2xZ4': (n, ADD, SUB) with SUB[a, b] = a - b."""
    mods = [int(part[1:]) for part in name.split("x")]
    els = list(itertools.product(*[range(m) for m in mods]))
    idx = {e: i for i, e in enumerate(els)}
    n = len(els)
    ADD = np.empty((n, n), dtype=np.int16)
    SUB = np.empty((n, n), dtype=np.int16)
    for i, a in enumerate(els):
        for j, b in enumerate(els):
            ADD[i, j] = idx[tuple((x + y) % m for x, y, m in zip(a, b, mods))]
            SUB[i, j] = idx[tuple((x - y) % m for x, y, m in zip(a, b, mods))]
    return n, ADD, SUB


def _vars(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, int):
        acc.add(t)
    else:
        _vars(t[0], acc)
        _vars(t[1], acc)
    return acc


def _ev(t, env, f, rows, ADD, SUB):
    """Value of the term for every candidate f (an array (F, n)); a leaf is a scalar, a product an array of length F."""
    if isinstance(t, int):
        return env[t]
    a = _ev(t[0], env, f, rows, ADD, SUB)
    b = _ev(t[1], env, f, rows, ADD, SUB)
    return ADD[a, f[rows, SUB[b, a]]]


def search(law, gname, limit=1, chunk=CHUNK):
    """[f as a list] with x*y = x + f(y - x) on the group a model of the law; complete for the group.  (models, tried)"""
    n, ADD, SUB = group(gname)
    x, t = law
    vs = sorted(_vars(t) | {x})
    others = [v for v in vs if v != x]
    assigns = list(itertools.product(range(n), repeat=len(others)))
    assigns.sort(key=lambda a: (sum(1 for z in a if z), a))         # the all-zero assignment first
    total = n ** n
    out, tried = [], 0
    pw = n ** np.arange(n, dtype=np.int64)
    for s in range(0, total, chunk):
        idx = np.arange(s, min(total, s + chunk), dtype=np.int64)
        f = ((idx[:, None] // pw[None, :]) % n).astype(np.int16)    # f[i, h] = digit h of candidate i
        tried += len(idx)
        for a in assigns:
            env = {v: np.int16(z) for v, z in zip(others, a)}
            env[x] = np.int16(0)
            rows = np.arange(f.shape[0])
            val = _ev(t, env, f, rows, ADD, SUB)
            keep = np.nonzero(np.asarray(val) == 0)[0] if not np.isscalar(val) else (rows if val == 0 else rows[:0])
            if len(keep) == 0:
                f = f[:0]
                break
            if len(keep) < f.shape[0]:
                f = f[keep]
        for row in f[: max(0, limit - len(out))]:
            out.append([int(z) for z in row])
        if len(out) >= limit:
            break
    return out, tried


def table_of(gname, f):
    n, ADD, SUB = group(gname)
    f = np.asarray(f, dtype=np.int16)
    T = np.empty((n, n), dtype=np.int64)
    for a in range(n):
        for b in range(n):
            T[a, b] = ADD[a, f[SUB[b, a]]]
    return T


def is_linear(gname, f):
    """f is additive: f(g + h) = f(g) + f(h) (then the magma is a linear one)."""
    n, ADD, SUB = group(gname)
    return all(f[ADD[g, h]] == ADD[f[g], f[h]] for g in range(n) for h in range(n))


def find(law, groups):
    from p8 import finmodel as FM
    tried = []
    for g in groups:
        ms, n_tried = search(law, g, limit=1)
        tried.append([g, n_tried])
        if not ms:
            continue
        f = ms[0]
        T = table_of(g, f)
        a = FM.check_table(T.tolist(), law)
        slow = int(FM.check_table_slow(T.tolist(), law))
        return {"group": g, "n": int(T.shape[0]), "f": f, "linear": bool(is_linear(g, f)), "table": T.tolist(),
                "check_table_model": bool(a.get("model")), "check_table_violations": int(a.get("violations", -1)),
                "check_table_slow_violations": slow}, tried
    return None, tried


# ---------------------------------------------------------------------------------------------------- commands
_G = {}


def _task(it):
    from protected.phase5.terms5 import parse_law
    c0 = time.process_time()
    try:
        m, tried = find(parse_law(it["law"]), _G["groups"])
    except MemoryError:
        m, tried = None, [["memory", 0]]
    return {"id": it["id"], "law": it["law"], "set": it.get("set"), "expect": it.get("expect"), "model": m,
            "candidates": sum(t[1] for t in tried), "cpu": round(time.process_time() - c0, 2)}


def _run(a, items, head):
    from p9 import pool9
    _G["groups"] = a.groups.split(",")
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), **head, "n": len(items), "groups": a.groups,
                                 "host": os.uname().nodename, "python": sys.version.split()[0], "numpy": np.__version__,
                                 "sha256": {f: sha(LAB / f) for f in ("p9/timod.py", "p8/finmodel.py")}}) + "\n")
    todo = [it for it in items if it["id"] not in done]
    print(f"{now()} {len(items)} laws, {len(done)} done, {len(todo)} to do; groups {a.groups}", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "law": item["law"], "set": item.get("set"), "expect": item.get("expect"), "model": None, **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    dn, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.per_task, on_result=on_result, mem_gb=a.mem_gb)
    fh.close()
    print(f"{now()} this call: {dn} laws, {k} killed, {'stopped (wall limit or the machine is needed)' if st else 'complete'}, "
          f"{time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_dev(a):
    import random
    ds = json.loads((LAB / "runs8/swarm/A4/devsets.json").read_text())
    items = []
    for name, expect in (("HAS_FINITE_MODEL", None), ("NO_FINITE_MODEL", "none"), ("KNOWN_AUSTIN_10", "none"), ("TRIVIAL", "none")):
        rows = [{"id": f"{name}:{k}", "law": d["law"], "set": name, "expect": expect} for k, d in enumerate(ds["sets"][name])]
        random.Random(0).shuffle(rows)
        items += rows[:a.n]
    _run(a, items, {"dev": True})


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
        ok = [r for r in ms if r["model"]["check_table_model"] and r["model"]["check_table_slow_violations"] == 0]
        print(f"  {name:38} laws {len(rs):5d} | with a model {len(ms):4d} | both table checkers accept {len(ok):4d} | not linear "
              f"{sum(1 for r in ok if not r['model']['linear']):4d} | groups {dict(sorted(collections.Counter(r['model']['group'] for r in ok).items()))}")
    al = [r for r in rows if r.get("expect") == "none"]
    if al:
        print(f"ALARM SET: laws that must have no nontrivial finite model and got one: {sum(1 for r in al if r['model'])} of {len(al)}")


def cmd_one(a):
    from protected.phase5.terms5 import parse_law
    m, tried = find(parse_law(a.law_text[0]), a.groups.split(","))
    print(json.dumps({"model": m, "tried": tried}))


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.timod")
    ap.add_argument("cmd", choices=["dev", "run", "table", "one"])
    ap.add_argument("law_text", nargs="*")
    ap.add_argument("--laws", default="")
    ap.add_argument("--out", default="runs9/timod/dev.jsonl")
    ap.add_argument("--groups", default=DEFAULT)
    ap.add_argument("--n", type=int, default=150)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--wall", type=float, default=275.0)
    ap.add_argument("--per-task", dest="per_task", type=float, default=240.0)
    ap.add_argument("--mem-gb", dest="mem_gb", type=float, default=3.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()

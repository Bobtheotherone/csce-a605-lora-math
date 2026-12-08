"""p9.fmz3: is there a magma of size n that satisfies the law?  Decided by z3 on all ground instances.

The operation is an uninterpreted function on an n-element enumeration sort; the law is asserted for every assignment
of its variables (n^k ground equations).  "sat" comes with the table, which is then checked by the lab's two table
checkers (p8.finmodel.check_table and check_table_slow); "unsat" is z3's word that no magma of that size exists
(used here only as an adversarial test of finite-collapse certificates and as a search for finite models; it is not
a certificate by itself); "unknown" is a timeout.

  python -m p9.fmz3 run --laws <file.json> --sizes 5,6 --ms 20000 --out <file.jsonl> [--workers 8]
  python -m p9.fmz3 table --out <file.jsonl>
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.  Symbolic.
"""
from __future__ import annotations

import argparse
import collections
import itertools
import json
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]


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


def model_of_size(law_text, n, ms):
    """('sat', table) | ('unsat', None) | ('unknown', None)"""
    import z3
    from p9.qcheck import parse_law
    l, r = parse_law(law_text)
    ctx = z3.Context()
    E, els = z3.EnumSort(f"E{n}", [f"a{i}" for i in range(n)], ctx=ctx)
    f = z3.Function("f", E, E, E)
    vs = set()

    def V(t):
        if isinstance(t, int):
            vs.add(t)
        else:
            V(t[1])
            V(t[2])
    V(l)
    V(r)
    vs = sorted(vs)

    def tz(t, env):
        return env[t] if isinstance(t, int) else f(tz(t[1], env), tz(t[2], env))
    s = z3.Solver(ctx=ctx)
    s.set("timeout", int(ms))
    for vals in itertools.product(els, repeat=len(vs)):
        env = dict(zip(vs, vals))
        s.add(tz(l, env) == tz(r, env))
    res = str(s.check())
    if res != "sat":
        return res, None
    m = s.model()
    idx = {str(e): i for i, e in enumerate(els)}
    table = [[idx[str(m.eval(f(a, b), model_completion=True))] for b in els] for a in els]
    return "sat", table


_G = {}


def _task(it):
    from p8 import finmodel as FM
    c0 = time.process_time()
    rec = {"id": it["id"], "law": it["law"], "set": it.get("set"), "sizes": {}, "model": None}
    for n in _G["sizes"]:
        try:
            res, table = model_of_size(it["law"], n, _G["ms"])
        except MemoryError:
            res, table = "memory", None
        rec["sizes"][str(n)] = res
        if res == "sat":
            a = FM.check_table(table, it["law"])
            slow = int(FM.check_table_slow(table, it["law"]))
            rec["model"] = {"n": n, "table": table, "check_table_model": bool(a.get("model")), "check_table_slow_violations": slow}
            break
    rec["cpu"] = round(time.process_time() - c0, 2)
    return rec


def cmd_run(a):
    from p9 import pool9
    laws = json.loads((LAB / a.laws).read_text())
    laws = laws["laws"] if isinstance(laws, dict) else laws
    _G.update(sizes=[int(x) for x in a.sizes.split(",")], ms=a.ms)
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a") as fh:
            fh.write(json.dumps({"header": True, "time": time.strftime("%Y-%m-%d %H:%M:%S"), "laws": a.laws, "sizes": a.sizes, "ms": a.ms, "n": len(laws)}) + "\n")
    todo = [l for l in laws if l["id"] not in done]
    print(f"{time.strftime('%Y-%m-%d %H:%M:%S')} {len(laws)} laws, {len(done)} done, {len(todo)} to do; sizes {a.sizes}; {a.ms} ms per size", flush=True)
    fh = out.open("a")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "law": item["law"], "set": item.get("set"), "sizes": {}, "model": None, **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    per = a.ms / 1000 * len(_G["sizes"]) * 2 + 60
    dn, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=per, on_result=on_result, mem_gb=a.mem_gb)
    fh.close()
    print(f"{time.strftime('%Y-%m-%d %H:%M:%S')} this call: {dn} laws, {k} killed, {'wall limit' if st else 'complete'}", flush=True)
    cmd_table(a)


def cmd_table(a):
    rows = [r for r in rj(LAB / a.out) if "id" in r]
    head = next((r for r in rj(LAB / a.out) if r.get("header")), {})
    by = collections.defaultdict(collections.Counter)
    for r in rows:
        for n, v in r["sizes"].items():
            by[n][v] += 1
    print(f"file {a.out}: laws {len(rows)} of {head.get('n')}; killed or crashed {sum(1 for r in rows if r.get('killed') or r.get('crashed'))}")
    for n in sorted(by, key=int):
        print(f"  size {n}: " + ", ".join(f"{k} {v}" for k, v in sorted(by[n].items())))
    ms = [r for r in rows if r["model"]]
    print(f"laws with a finite model found: {len(ms)}; both table checkers accept: "
          f"{sum(1 for r in ms if r['model']['check_table_model'] and r['model']['check_table_slow_violations'] == 0)}; ids: {' '.join(sorted(r['id'] for r in ms))}")


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.fmz3")
    ap.add_argument("cmd", choices=["run", "table"])
    ap.add_argument("--laws", default="")
    ap.add_argument("--sizes", default="5,6")
    ap.add_argument("--ms", type=int, default=20000)
    ap.add_argument("--out", default="runs9/fmz3/out.jsonl")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--wall", type=float, default=270.0)
    ap.add_argument("--mem-gb", dest="mem_gb", type=float, default=4.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()

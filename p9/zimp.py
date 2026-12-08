"""p9.zimp: does one magma law imply another?  H |= F, with two provers that only PROPOSE and two checkers that decide.

Provers (each returns a list of substitutions for the variables of H, nothing else is trusted from them):
  z3q    z3 with H as a quantified axiom and F negated at fresh constants.  On "unsat" the instances of H that z3
         used are read off its proof (the quant-inst steps) by MATCHING them against H.
  main   the main-line derivation of p9.implies in the full-mask clause of H (the clause reads as H; statement C).
Checkers (each replays the certificate from the texts of the two laws):
  p9.implies.z3_check    builds the instances itself, QF_UF, must answer "unsat"
  p9.ccheck.entails      congruence closure written for this purpose; no z3, no lab code
A pair counts as PROVED only when both checkers accept the same certificate.  The certificate is first reduced
(z3 unsat core, then one-by-one removal with p9.ccheck) so that every instance left is needed.

Use on the finite side: if H |= F and ALPS certifies F as NO_FINITE_MODEL, every finite model of H is trivial.
ALARM SET: a law H with a nontrivial finite model on record must never be proved to imply a NO_FINITE_MODEL law.

  python -m p9.zimp pairs --status OPEN --out runs9/zimp/pairs_open.json            H of that ALPS status that is a
                                                                                    substitution instance of an NFM law F
  python -m p9.zimp dev   --out runs9/zimp/dev.jsonl [--n 400]                      known-true and known-false pairs
  python -m p9.zimp run   --pairs <file> --out <file.jsonl> [--z3-ms 1500] [--main-secs 3]
  python -m p9.zimp table --out <file.jsonl>
  python -m p9.zimp one "<H>" "<F>"
Symbolic; no model, no learning.  Human-written machinery (rule A1): this module and p9.ccheck (Claude, lab agent,
2026-11-30); p9.implies (same day); z3.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import random
import signal
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
D3 = LAB / "runs8" / "swarm" / "D3" / "main"
sys.setrecursionlimit(20000)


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


# ------------------------------------------------------------------------------------------------------ terms
def tvars(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, int):
        acc.add(t)
    else:
        tvars(t[0], acc)
        tvars(t[1], acc)
    return acc


def _tx(t, names):
    if not isinstance(t, tuple):
        return names[t] if names is not None else t
    return "(" + _tx(t[0], names) + "*" + _tx(t[1], names) + ")"


def u_text(H):
    """The law H with the names u<k> (the certificate's own names for the variables of H)."""
    x, t = H
    names = {v: f"u{v}" for v in tvars(t) | {x}}
    return f"{names[x]} = {_tx(t, names)}"


def _match(p, g, sg):
    if isinstance(p, int):
        if p in sg:
            return sg[p] == g
        sg[p] = g
        return True
    return isinstance(g, tuple) and _match(p[0], g[0], sg) and _match(p[1], g[1], sg)


def match_law(H, a, b):
    """A substitution sg with sg(x) = a and sg(t) = b for H: x = t, or None."""
    x, t = H
    sg = {}
    if not _match(t, b, sg):
        return None
    if x in sg:
        if sg[x] != a:
            return None
    else:
        sg[x] = a
    return sg


# ----------------------------------------------------------------------------------------------------- provers
def z3q(H, F, timeout_ms=1500):
    """(status, [substitution]) ; a substitution maps the variables of H to ground terms whose leaves are the
    NAMES of F's variables (as p9.implies prints them) or names of other constants."""
    import z3
    from protected.phase5.terms5 import NAMES
    ctx = z3.Context(proof="true")
    U = z3.DeclareSort("U", ctx)
    f = z3.Function("f", U, U, U)

    def tz(t, env):
        return env[t] if isinstance(t, int) else f(tz(t[0], env), tz(t[1], env))
    hv = sorted(tvars(H[1]) | {H[0]})
    fv = sorted(tvars(F[1]) | {F[0]})
    bv = {v: z3.Const(f"u{v}", U) for v in hv}
    cv = {v: z3.Const(f"c{v}", U) for v in fv}
    s = z3.Solver(ctx=ctx)
    s.set("timeout", int(timeout_ms))
    s.add(z3.ForAll([bv[v] for v in hv], bv[H[0]] == tz(H[1], bv)))
    s.add(cv[F[0]] != tz(F[1], cv))
    r = s.check()
    if r != z3.unsat:
        return str(r), []
    cname = {f"c{v}": NAMES[v] for v in fv}

    def conv(e):
        if e.num_args() == 2 and e.decl().name() == "f":
            return (conv(e.arg(0)), conv(e.arg(1)))
        n = e.decl().name()
        return cname[n] if n in cname else "k_" + "".join(ch if ch.isalnum() else "_" for ch in n)
    out, seen, stack = [], set(), [s.proof()]
    keys = set()
    while stack:
        e = stack.pop()
        if e.get_id() in seen or not z3.is_app(e):
            continue
        seen.add(e.get_id())
        if e.decl().kind() == z3.Z3_OP_PR_QUANT_INST:
            fact = e.arg(e.num_args() - 1)
            for d in ([fact] + fact.children()):
                if z3.is_eq(d):
                    a, b = conv(d.arg(0)), conv(d.arg(1))
                    sg = match_law(H, a, b) or match_law(H, b, a)
                    if sg is not None:
                        key = tuple(sorted((v, _tx(g, None)) for v, g in sg.items()))
                        if key not in keys:
                            keys.add(key)
                            out.append(sg)
                    break
        stack.extend(e.children())
    return "unsat", out


class _Timeout(Exception):
    pass


_ARMED = [False]


def _alarm(signum, frame):
    if _ARMED[0]:                                        # a signal that arrives after the work is done is dropped
        _ARMED[0] = False
        raise _Timeout()


def z3q_hard(H, F, timeout_ms=1500):
    """z3q in a forked child that is killed one second after z3's own timeout.  (Measured 2026-11-30: on some pairs
    z3 does not return at its timeout nor at a resource limit, with or without model-based instantiation.)"""
    import select
    r, w = os.pipe()
    pid = os.fork()
    if pid == 0:
        try:
            os.close(r)
            st, subs = z3q(H, F, timeout_ms)
            data = json.dumps([st, [[[v, g] for v, g in sg.items()] for sg in subs]]).encode()
            with os.fdopen(w, "wb") as fh:
                fh.write(data)
        finally:
            os._exit(0)
    os.close(w)
    deadline = time.time() + timeout_ms / 1000 + 1.0
    buf = b""
    while True:
        left = deadline - time.time()
        if left <= 0:
            break
        ready, _, _ = select.select([r], [], [], left)
        if not ready:
            break
        chunk = os.read(r, 1 << 16)
        if not chunk:
            break
        buf += chunk
    os.close(r)
    try:
        os.kill(pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    os.waitpid(pid, 0)
    if not buf:
        return "killed (no answer one second after the timeout)", []
    try:
        st, subs = json.loads(buf)
    except json.JSONDecodeError:
        return "killed (answer cut)", []

    def tup(g):
        return tuple(tup(z) for z in g) if isinstance(g, list) else g
    return st, [{int(v): tup(g) for v, g in sg} for sg in subs]


LIGHT = {"sld_depth": 4, "sld_steps_root": 3000, "inner_depth": 3, "sld_steps_inner": 800}
SLICE = 0.3                # seconds per mask clause; a derivation, when there is one, comes in milliseconds


def mainq(H, F, secs=3.0):
    """(status, certificate or None) from the main-line derivation of p9.implies in the mask clauses of H, smallest
    masks first (measured 2026-11-30 on O0074 and O1306: every mask that contains the first inner product gives the
    derivation at once, the full mask times out), light proof-search limits, SLICE seconds per mask, secs in all."""
    from protected.phase5.terms5 import law_key, show_law
    from p8 import serendip10 as S10
    from p8 import variants as V
    from p9 import implies
    from p9.conserv import reading
    t0 = time.time()
    ftext = show_law(F)
    tried = 0
    old = signal.signal(signal.SIGALRM, _alarm)
    try:
        for m in V.all_masks(H):
            left = secs - (time.time() - t0)
            if left <= 0.02:
                return f"budget ({tried} masks)", None
            text = V.text(H, [V.base_clause(H, m)])
            rd = reading(S10.parse_clauses(text)[0])
            if rd is None or law_key(rd) != law_key(H):
                continue                                  # only a clause that reads as H proves H |= F
            tried += 1
            try:
                _ARMED[0] = True
                signal.setitimer(signal.ITIMER_REAL, min(SLICE, left))
                try:
                    cert = implies.certificate(text, ftext, LIGHT)
                finally:
                    _ARMED[0] = False
                    signal.setitimer(signal.ITIMER_REAL, 0)
            except (_Timeout, RecursionError):
                continue
            if "error" not in cert:
                return f"derivation (mask {list(m)})", cert
    finally:
        _ARMED[0] = False
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old)
    return f"no derivation ({tried} masks)", None


# ---------------------------------------------------------------------------------------- certificate and checks
def make_cert(H, F, subs):
    from protected.phase5.terms5 import show_law
    hv = sorted(tvars(H[1]) | {H[0]})
    rows, seen = [], set()
    for sg in subs:
        row = {f"u{v}": _tx(sg[v], None) if isinstance(sg[v], tuple) else sg[v] for v in hv if v in sg}
        key = tuple(sorted(row.items()))
        if len(row) == len(hv) and key not in seen:
            seen.add(key)
            rows.append(row)
    return {"U": u_text(H), "L": show_law(F), "instances": rows}


def reduce_cert(cert, max_one_by_one=80):
    """Keep only instances that are needed: z3 unsat core over the instances, then one-by-one removal with ccheck."""
    import z3
    from p9 import ccheck
    from p9.implies import _paren, _parse_term
    inst = cert["instances"]
    if len(inst) > 3:
        Us = z3.DeclareSort("U")
        f = z3.Function("f", Us, Us, Us)
        cs = {}

        def c(n):
            if n not in cs:
                cs[n] = z3.Const("c_" + n, Us)
            return cs[n]

        def build(t, env):
            if isinstance(t, str):
                return env[t] if env is not None and t in env else c(t)
            return f(build(t[0], env), build(t[1], env))
        ul, ur = (z.strip() for z in cert["U"].split("="))
        ur_t = _parse_term(ur)
        s = z3.Solver()
        s.set("timeout", 20000)
        s.set(unsat_core=True)
        for k, row in enumerate(inst):
            env = {a: build(_parse_term(b), None) for a, b in row.items()}
            s.assert_and_track(env[ul] == build(ur_t, env), f"i{k}")
        ll, lr = (z.strip() for z in cert["L"].split("="))
        s.add(c(ll) != build(_paren(lr), None))
        if s.check() == z3.unsat:
            keep = sorted(int(str(x)[1:]) for x in s.unsat_core())
            inst = [inst[k] for k in keep]
    cert = dict(cert, instances=list(inst))
    if len(cert["instances"]) <= max_one_by_one:
        k = len(cert["instances"]) - 1
        while k >= 0 and len(cert["instances"]) > 1:
            if ccheck.entails(cert, skip=(k,)):
                cert["instances"] = cert["instances"][:k] + cert["instances"][k + 1:]
            k -= 1
    return cert


def check_cert(cert):
    """(z3 verdict, congruence-closure verdict)."""
    from p9 import ccheck, implies
    try:
        z = implies.z3_check(cert)
    except Exception as e:                               # noqa: BLE001
        z = "error " + repr(e)[:80]
    try:
        c = bool(ccheck.entails(cert))
    except Exception as e:                               # noqa: BLE001
        c = "error " + repr(e)[:80]
    return z, c


def prove(H, F, z3_ms=1500, main_secs=3.0, provers=("main", "z3q")):
    """{'proved': bool, 'by': prover, 'certificate': ..., per-prover status and seconds}."""
    rec = {"proved": False}
    for p in provers:
        t0 = time.time()
        cert = None
        if p == "z3q":
            try:
                st, subs = z3q_hard(H, F, z3_ms)
            except Exception as e:                       # noqa: BLE001
                st, subs = "error " + repr(e)[:80], []
            if st == "unsat":
                cert = make_cert(H, F, subs)
                rec["z3q_instances_read"] = len(cert["instances"])
        else:
            st, cert = mainq(H, F, main_secs)
        rec[p] = st
        rec[p + "_secs"] = round(time.time() - t0, 2)
        if cert is None or not cert["instances"]:
            continue
        z, c = check_cert(cert)
        if z == "unsat" and c is True:
            cert = reduce_cert(cert)
            z, c = check_cert(cert)
        rec[p + "_checks"] = [z, c]
        if z == "unsat" and c is True:
            rec.update(proved=True, by=p, certificate=cert)
            break
    return rec


# ---------------------------------------------------------------------------------------------------- commands
def cmd_pairs(a):
    """Classes of ALPS status a.status that are a substitution instance of a NO_FINITE_MODEL law (stored universe)."""
    from protected.phase5.terms5 import parse_law
    from p8 import serendip10 as S10
    U = json.loads((D3 / "universe.json").read_text(encoding="utf-8"))
    olaws, cols = U["olaws"], U["columns"]
    finmod = {r["id"] for r in rj(LAB / "runs8/fin/open_all.jsonl") if r.get("found")}

    def status(j):
        return {x["status"] for x in cols[olaws[j]["col"]]["alps"]}
    D = S10.Dag(U)
    by = collections.defaultdict(list)
    for jF, o in enumerate(olaws):
        if "NO_FINITE_MODEL" not in status(jF):
            continue
        x, tt = parse_law(o["law"])
        path0 = S10._first_path(tt, x)
        if isinstance(tt, int) or path0 is None:
            continue
        for k in S10.vmatch(S10._template(tt), D.Ln, D.Rn, D.ISP, D.pairs).tolist():
            js = D.root_of.get(k)
            if not js:
                continue
            node = k
            for step in path0:
                node = D.T.L[node] if step == 0 else D.T.R[node]
            if node != 0:
                continue
            for jH in js:
                cH = cols[olaws[jH]["col"]]
                if jH == jF or cH["key"] == cols[olaws[jF]["col"]]["key"] or status(jH) != {a.status}:
                    continue
                if a.status == "OPEN":
                    if not cH["open_all"]:
                        continue
                    cid = cH["open_all"][0]["id"]
                else:
                    cid = "C" + hashlib.sha1(cH["key"].encode()).hexdigest()[:8]
                by[cid].append({"H": olaws[jH]["law"], "F": o["law"], "F_ids": [h["id"] for h in cols[olaws[jF]["col"]]["hunt"]]})
    items = [{"id": cid, "status": a.status, "known_false": a.status == "HAS_FINITE_MODEL" or cid in finmod, "pairs": ps}
             for cid, ps in sorted(by.items())]
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps({"written": now(), "status": a.status, "items": items}), encoding="utf-8")
    print(f"{a.status} classes that are a substitution instance of a NO_FINITE_MODEL law: {len(items)} "
          f"({sum(len(i['pairs']) for i in items)} pairs); known false (a nontrivial finite model on record): "
          f"{sum(1 for i in items if i['known_false'])}; sha256 {sha(out)[:16]}")


_G = {}


def _task(it):
    from protected.phase5.terms5 import parse_law
    c0 = time.process_time()
    H, F = (_law_any(it["H"]), parse_law(it["F"]))
    rec = {"id": it["id"], "k": it["k"], "known": it.get("known"), "H": it["H"], "F": it["F"], "F_ids": it.get("F_ids", [])}
    rec.update(prove(H, F, _G["z3_ms"], _G["main_secs"], _G["provers"]))
    rec["cpu"] = round(time.process_time() - c0, 2)
    return rec


def _law_any(text):
    """A law text in the lab's syntax, or in the certificate's u-names (u3 = (u2*...))."""
    from protected.phase5.terms5 import parse_law
    lhs = text.split("=")[0].strip()
    if lhs.startswith("u") and lhs[1:].isdigit():
        from p9 import ccheck

        def conv(t):
            return int(t[1:]) if isinstance(t, str) else (conv(t[0]), conv(t[1]))
        return (int(lhs[1:]), conv(ccheck.parse(text.split("=")[1])))
    return parse_law(text)


def _run(a, items, head):
    from p9 import pool9
    _G.update(z3_ms=a.z3_ms, main_secs=a.main_secs, provers=tuple(a.provers.split(",")))
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {(r["id"], r["k"]) for r in prev if "id" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), **head, "n": len(items), "z3_ms": a.z3_ms,
                                 "main_secs": a.main_secs, "provers": a.provers, "host": os.uname().nodename,
                                 "python": sys.version.split()[0], "z3": __import__("z3").get_version_string(),
                                 "sha256": {f: sha(LAB / f) for f in ("p9/zimp.py", "p9/ccheck.py", "p9/implies.py",
                                                                      "p9/wcheck.py")}}) + "\n")
    todo = [it for it in items if (it["id"], it["k"]) not in done]
    print(f"{now()} {len(items)} pairs, {len(done)} done, {len(todo)} to do; z3 {a.z3_ms} ms, main line {a.main_secs} s", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "k": item["k"], "known": item.get("known"), "H": item["H"], "F": item["F"],
                   "F_ids": item.get("F_ids", []), "proved": False, **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    per = a.z3_ms / 1000 + a.main_secs + 30
    dn, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=per, on_result=on_result)
    fh.close()
    print(f"{now()} this call: {dn} pairs, {k} killed at {per:.0f} s, {'wall limit' if st else 'complete'}, "
          f"{time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_run(a):
    data = json.loads((LAB / a.pairs).read_text(encoding="utf-8"))
    items = []
    for it in data["items"]:
        for k, p in enumerate(it["pairs"]):
            items.append({"id": it["id"], "k": k, "known": False if it.get("known_false") or it.get("finite_model_on_record")
                          else None, "H": p["H"], "F": p["F"], "F_ids": p.get("F_ids", [])})
    _run(a, items, {"pairs": a.pairs, "pairs_sha256": sha(LAB / a.pairs)})


def cmd_dev(a):
    """Known-true pairs: the certified implications of the ledger (runs9/implies/ledger_v2.jsonl).  Known-false
    pairs: a HAS_FINITE_MODEL law that is a substitution instance of a NO_FINITE_MODEL law cannot imply it."""
    rng = random.Random(0)
    pos = [r for r in rj(LAB / "runs9/implies/ledger_v2.jsonl") if r.get("z3") == "unsat"]
    rng.shuffle(pos)
    items = [{"id": "T:" + "+".join(str(z) for z in r["key"]), "k": 0, "known": True, "H": r["cert"]["U"], "F": r["cert"]["L"],
              "F_ids": []} for r in pos[:a.n]]
    neg = json.loads((LAB / a.neg).read_text(encoding="utf-8"))["items"]
    flat = [{"id": "N:" + it["id"], "k": k, "known": False, "H": p["H"], "F": p["F"], "F_ids": p["F_ids"]}
            for it in neg for k, p in enumerate(it["pairs"])]
    rng.shuffle(flat)
    items += flat[:a.n]
    _run(a, items, {"dev": True, "positives": "runs9/implies/ledger_v2.jsonl", "negatives": a.neg})


# ------------------------------------------------------------------------------------------------------- sweep
def _sweep_task(it):
    """One open class: for both orientations of its law H and every mask clause of H with at most msize premises,
    D3's stage A (the clause evaluated at the generic assignment of every law of the stored universe) PROPOSES the
    NO_FINITE_MODEL laws that H may imply; each proposal needs a certificate that both checkers accept."""
    from itertools import combinations
    from protected.phase5.terms5 import dual, law_key, parse_law, show_law, class_key
    from p8 import serendip10 as S10
    from p8 import variants as V
    from p9 import implies
    from p9.conserv import reading
    D, olaws, cols = _G["D"], _G["olaws"], _G["cols"]
    c0 = time.process_time()
    rec = {"id": it["id"], "law": it["law"], "known": it["known"], "clauses": 0, "proposals": 0, "hits": []}
    H0 = parse_law(it["law"])
    seenF = set()
    old = signal.signal(signal.SIGALRM, _alarm)
    try:
        for orient, H in (("law", H0), ("dual", dual(H0))):
            hk = str(class_key(H))
            n = V.n_inner(H)
            for size in range(0, _G["msize"] + 1):
                for m in combinations(range(n), size):
                    if time.process_time() - c0 > _G["cap"]:
                        rec["capped"] = True
                        return rec
                    text = V.text(H, [V.base_clause(H, m)])
                    rd = reading(S10.parse_clauses(text)[0])
                    if rd is None or law_key(rd) != law_key(H):
                        continue
                    rec["clauses"] += 1
                    try:
                        passes = S10.stage_a_program(D, S10.Prog(text))[0]
                    except Exception:                     # noqa: BLE001
                        passes = []
                    D.T.truncate(D.N)
                    for j in passes:
                        cj = cols[olaws[j]["col"]]
                        if cj["key"] == hk or cj["key"] in seenF or "NO_FINITE_MODEL" not in {x["status"] for x in cj["alps"]}:
                            continue
                        rec["proposals"] += 1
                        cert = None
                        try:
                            _ARMED[0] = True
                            signal.setitimer(signal.ITIMER_REAL, 1.0)
                            try:
                                cert = implies.certificate(text, olaws[j]["law"], LIGHT)
                            finally:
                                _ARMED[0] = False
                                signal.setitimer(signal.ITIMER_REAL, 0)
                        except (_Timeout, RecursionError):
                            cert = None
                        if not cert or "error" in cert:
                            continue
                        z, c = check_cert(cert)
                        if z == "unsat" and c is True:
                            cert = reduce_cert(cert)
                            z, c = check_cert(cert)
                        if z == "unsat" and c is True:
                            seenF.add(cj["key"])
                            rec["hits"].append({"H": show_law(H), "orientation": orient, "mask": list(m), "F": olaws[j]["law"],
                                                "F_ids": [h["id"] for h in cj["hunt"]], "certificate": cert})
    finally:
        _ARMED[0] = False
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old)
    rec["cpu"] = round(time.process_time() - c0, 2)
    return rec


def cmd_sweep(a):
    from p8 import serendip10 as S10
    from p9 import pool9
    U = json.loads((D3 / "universe.json").read_text(encoding="utf-8"))
    finmod = {r["id"] for r in rj(LAB / "runs8/fin/open_all.jsonl") if r.get("found")}
    oa = json.loads((LAB / "runs8/sets/open_all.json").read_text(encoding="utf-8"))["laws"]
    items = [{"id": oid, "law": t, "known": False if oid in finmod else None} for oid, t in sorted(oa.items())]
    _G.update(D=S10.Dag(U), olaws=U["olaws"], cols=U["columns"], msize=a.msize, cap=a.cap)
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "sweep": True, "time": now(), "n": len(items), "msize": a.msize,
                                 "cap_cpu_s": a.cap, "universe_sha256": sha(D3 / "universe.json"),
                                 "host": os.uname().nodename, "python": sys.version.split()[0],
                                 "sha256": {f: sha(LAB / f) for f in ("p9/zimp.py", "p9/ccheck.py", "p9/implies.py",
                                                                      "p8/serendip10.py")}}) + "\n")
    todo = [it for it in items if it["id"] not in done]
    print(f"{now()} sweep: {len(items)} ALPS-OPEN classes ({sum(1 for i in items if i['known'] is False)} with a finite "
          f"model on record: the alarm set), {len(done)} done, {len(todo)} to do; masks up to size {a.msize}", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "law": item["law"], "known": item["known"], "clauses": 0, "proposals": 0, "hits": [], **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    dn, k, st = pool9.run(_sweep_task, todo, workers=a.workers, wall=a.wall, per_task=a.cap * 2 + 30, on_result=on_result)
    fh.close()
    print(f"{now()} this call: {dn} classes, {k} killed, {'wall limit' if st else 'complete'}, {time.time() - t0:.1f} s", flush=True)
    cmd_sweeptable(a)


def cmd_sweeptable(a):
    rows = [r for r in rj(LAB / a.out) if "id" in r]
    head = next((r for r in rj(LAB / a.out) if r.get("header")), {})
    hit = [r for r in rows if r["hits"]]
    al = [r for r in rows if r["known"] is False]
    print(f"file {a.out}: classes {len(rows)} of {head.get('n')}; killed or crashed {sum(1 for r in rows if r.get('killed') or r.get('crashed'))}; "
          f"capped {sum(1 for r in rows if r.get('capped'))}; clauses {sum(r['clauses'] for r in rows)}; proposals of stage A "
          f"{sum(r['proposals'] for r in rows)}; classes with a doubly checked certificate H |= F, F NO_FINITE_MODEL: {len(hit)}")
    print(f"ALARM SET: classes with a finite model on record that got a certificate (must be 0): "
          f"{sum(1 for r in al if r['hits'])} of {len(al)}")
    print("implied NO_FINITE_MODEL classes per open class:", dict(sorted(collections.Counter(len(r['hits']) for r in hit).items())))
    print("instances per certificate:", dict(sorted(collections.Counter(len(h['certificate']['instances']) for r in hit for h in r['hits']).items())))
    print("ids:", " ".join(sorted(r["id"] for r in hit)))


def cmd_table(a):
    rows = [r for r in rj(LAB / a.out) if "id" in r]
    head = next((r for r in rj(LAB / a.out) if r.get("header")), {})
    print(f"file {a.out}: pairs {len(rows)} of {head.get('n')}; killed or crashed {sum(1 for r in rows if r.get('killed') or r.get('crashed'))}")
    for name, sel in (("known true", True), ("known false", False), ("unknown", None)):
        rs = [r for r in rows if r.get("known") is sel]
        if not rs:
            continue
        pv = [r for r in rs if r["proved"]]
        z = [r for r in rs if r.get("z3q") == "unsat"]
        print(f"  {name:11} pairs {len(rs):5d} | proved (both checkers) {len(pv):5d}: by z3q {sum(1 for r in pv if r['by'] == 'z3q')}, "
              f"by the main line {sum(1 for r in pv if r['by'] == 'main')} | z3 said unsat {len(z)}, of them without a "
              f"checked certificate {sum(1 for r in z if not (r['proved'] and r['by'] == 'z3q'))} | classes proved "
              f"{len({r['id'] for r in pv})} of {len({r['id'] for r in rs})}")
        if sel is False:
            print(f"  ALARM SET: known-false pairs proved (must be 0): {len(pv)}")
        if pv:
            print("     instances per certificate:", dict(sorted(collections.Counter(len(r['certificate']['instances']) for r in pv).items())))
    pv = [r for r in rows if r["proved"] and r.get("known") is None]
    if pv and not head.get("dev"):
        print("  ids proved:", " ".join(sorted({r["id"] for r in pv})))


def cmd_one(a):
    from protected.phase5.terms5 import parse_law
    rec = prove(_law_any(a.laws[0]), parse_law(a.laws[1]), a.z3_ms, a.main_secs, tuple(a.provers.split(",")))
    print(json.dumps(rec, indent=1))


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.zimp")
    ap.add_argument("cmd", choices=["pairs", "dev", "run", "table", "one", "sweep", "sweeptable"])
    ap.add_argument("laws", nargs="*")
    ap.add_argument("--status", default="OPEN")
    ap.add_argument("--pairs", default="runs9/zimp/pairs_open.json")
    ap.add_argument("--neg", default="runs9/zimp/pairs_hfm.json")
    ap.add_argument("--out", default="runs9/zimp/open.jsonl")
    ap.add_argument("--n", type=int, default=400)
    ap.add_argument("--z3-ms", dest="z3_ms", type=int, default=1500)
    ap.add_argument("--main-secs", dest="main_secs", type=float, default=3.0)
    ap.add_argument("--provers", default="main,z3q")
    ap.add_argument("--msize", type=int, default=1)
    ap.add_argument("--cap", type=float, default=20.0)
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--wall", type=float, default=280.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()

"""p9.implies: implications H |= L between magma laws, as lists of ground instances, with an independent check.

BASIS (statement C, NOTEBOOK 2026-11-30).  Let c be a definitional clause that reads as the law U (every premise
defines a fresh variable; a mask clause of H reads as H).  A Horn derivation of C(A, B, o) from c's instances, Raw
and C => S is, read with <a,b> as a*b and S, C as the graph of *, an equational proof of A*B = o from substitution
instances of U.  Evaluating a law L: x = t innermost-first (a product whose firing is derivable takes the derived
output, any other product stays a raw pair) and deriving the root with output x therefore proves U |= L, and the
proof is the finite list of instances of U it used.

CERTIFICATE.  (U, L, [sigma_1 ... sigma_k]) with each sigma_j mapping U's variables to terms over L's variables
(and one extra constant for variables the derivation left free).  CHECK, independent of every line of the lab's
clause machinery: with one uninterpreted binary function f and one constant per variable of L, assert
sigma_j(U) for all j and the negation of L; z3 must answer unsat (quantifier-free, decidable by congruence closure).

  python -m p9.implies ledger [--ledger runs9/ledger/level3_v2.json] [--out runs9/implies/ledger_v2.jsonl]
  python -m p9.implies table  [--out runs9/implies/ledger_v2.jsonl]
  python -m p9.implies one "<program text>" "<law text>"

Human-written machinery (rule A1): this module (Claude, lab agent, 2026-11-30); the prover is p9.wcheck's.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import multiprocessing as mp
import signal
import sys
import time
from pathlib import Path

from protected.phase5.terms5 import parse_law, show
from protected.phase6.clause6 import OFF, OFF2, _norm
from p8.serendip10 import parse_clauses
from p9.wcheck import FLEX, fires, fresolve

LAB = Path(__file__).resolve().parents[1]
EXTRA = 900_000            # the constant that stands for every variable a derivation left free
CFG = {"sld_depth": 6, "sld_steps_root": 200000, "inner_depth": 3, "sld_steps_inner": 5000}


def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def rj(p):
    p = Path(p)
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()] if p.exists() else []


# ------------------------------------------------------------------------------------------- reading of a clause
def reading(c):
    """For a normalised definitional clause: (free variables, lhs variable, unfolded rhs term) or None.
    Terms keep the clause's own variable numbers; pairs are to be read as products."""
    defs = {}
    for p, q, h in c.prem:
        if not isinstance(h, int) or h in defs:
            return None
        defs[h] = (p, q)
    memo = {}

    def unfold(t, path):
        if isinstance(t, int):
            if t in defs:
                if t in path:
                    raise ValueError
                if t not in memo:
                    p, q = defs[t]
                    memo[t] = (unfold(p, path | {t}), unfold(q, path | {t}))
                return memo[t]
            return t
        return (unfold(t[0], path), unfold(t[1], path))
    try:
        l, r, o = (unfold(u, frozenset()) for u in c.head)
    except ValueError:
        return None
    if not isinstance(o, int):
        return None
    free = set()

    def fv(t):
        if isinstance(t, int):
            free.add(t)
        else:
            fv(t[0])
            fv(t[1])
    fv((l, r))
    free.add(o)
    return sorted(free), o, (l, r)


# --------------------------------------------------------------------------------------------- main-line proof
def _ground(t):
    """Replace the flexible variables a derivation left free by the constant EXTRA."""
    if isinstance(t, int):
        return EXTRA if t >= FLEX else t
    return (_ground(t[0]), _ground(t[1]))


def _instances(proof, s, clauses, acc):
    if proof is None or proof[0] != "cl":
        return
    _, i, base, subs = proof
    c = clauses[i]
    vs = set()
    for u in c.head:
        _collect(u, vs)
    for p, q, h in c.prem:
        _collect((p, (q, h)), vs)
    acc.append((i, {v: _ground(fresolve(base + (v - OFF), s)) for v in sorted(vs)}))
    for sp in subs:
        _instances(sp, s, clauses, acc)


def _collect(t, acc):
    if isinstance(t, int):
        if OFF <= t < OFF2:
            acc.add(t)
    else:
        _collect(t[0], acc)
        _collect(t[1], acc)


def mainline(law, clauses, cfg=None):
    """Innermost-first evaluation of the law in the program WITHOUT case splits.  Returns the list of clause
    instances [(clause index, {clause variable: term})] of a derivation of the root with output x, or None."""
    cfg = cfg or CFG
    x, t = law
    clauses = _norm(clauses)
    nodes = []

    def post(u):
        if isinstance(u, int):
            return
        post(u[0])
        post(u[1])
        nodes.append(u)
    post(t)
    vals, facts, inst = {}, [], []

    def val(u):
        return u if isinstance(u, int) else vals[id(u)]
    for i, n in enumerate(nodes):
        A, B = val(n[0]), val(n[1])
        if i == len(nodes) - 1:
            r = fires(A, B, x, clauses, facts, cfg["sld_depth"], cfg["sld_steps_root"])
            if r is None:
                return None
            _instances(r[1], r[2], clauses, inst)
            return inst
        hit = None
        for kind, a, b, v in facts:
            if a == A and b == B:
                hit = v
                break
        if hit is not None:
            vals[id(n)] = hit
            continue
        r = fires(A, B, None, clauses, facts, cfg["inner_depth"], cfg["sld_steps_inner"])
        if r is not None:
            vals[id(n)] = r[0]
            facts.append(("C", A, B, r[0]))
            _instances(r[1], r[2], clauses, inst)
        else:
            vals[id(n)] = (A, B)
    return None


def certificate(prog_text, law_text, cfg=None):
    """{'U': law text of the clause's reading, 'L': law text, 'instances': [{U variable name: term text}]} or a
    dict with 'error'.  Only single definitional clauses."""
    clauses = _norm(parse_clauses(prog_text))
    if len(clauses) != 1:
        return {"error": "program has more than one clause"}
    rd = reading(clauses[0])
    if rd is None:
        return {"error": "clause is not definitional"}
    free, o, rhs = rd
    law = parse_law(law_text)
    inst = mainline(law, clauses, cfg)
    if inst is None:
        return {"error": "no main-line derivation"}
    names = {v: f"u{j}" for j, v in enumerate(free)}

    def tx(t, m):
        if isinstance(t, int):
            return m[t]
        return "(" + tx(t[0], m) + "*" + tx(t[1], m) + ")"
    from protected.phase5.terms5 import NAMES, show_law
    lawnames = {i: NAMES[i] for i in range(len(NAMES))}        # the names show_law prints for the canonical law
    lawnames[EXTRA] = "k0"
    law_text = show_law(law)
    seen, out = set(), []
    for _, sub in inst:
        row = {names[v]: tx(sub[v], lawnames) for v in free}
        key = tuple(sorted(row.items()))
        if key not in seen:
            seen.add(key)
            out.append(row)
    return {"U": f"{names[o]} = {tx(rhs, names)}", "L": law_text, "instances": out}


# ------------------------------------------------------------------------------------------- independent check
_TOK = None


def _parse_term(s):
    """Tiny parser of the certificate's own term syntax: names and (a*b).  Returns nested tuples / strings."""
    pos = [0]

    def term():
        if s[pos[0]] == "(":
            pos[0] += 1
            a = term()
            assert s[pos[0]] == "*"
            pos[0] += 1
            b = term()
            assert s[pos[0]] == ")"
            pos[0] += 1
            return (a, b)
        j = pos[0]
        while j < len(s) and (s[j].isalnum() or s[j] == "_"):
            j += 1
        name = s[pos[0]:j]
        assert name
        pos[0] = j
        return name
    t = term()
    assert pos[0] == len(s), s
    return t


def z3_check(cert, timeout_ms=20000):
    """'unsat' iff the ground instances of U imply L (variables of L as constants).  Shares no code with the lab's
    clause machinery: it parses the certificate's text and the law's text itself."""
    import z3
    Usort = z3.DeclareSort("U")
    f = z3.Function("f", Usort, Usort, Usort)
    consts = {}

    def c(name):
        if name not in consts:
            consts[name] = z3.Const("c_" + name, Usort)
        return consts[name]

    def build(t, env):
        if isinstance(t, str):
            return env[t] if env is not None and t in env else c(t)
        return f(build(t[0], env), build(t[1], env))
    ul, ur = (z.strip() for z in cert["U"].split("="))
    ur_t = _parse_term(ur)
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    for row in cert["instances"]:
        env = {k: build(_parse_term(v), None) for k, v in row.items()}
        s.add(env[ul] == build(ur_t, env))
    ll, lr = (z.strip() for z in cert["L"].split("="))
    lr_t = _paren(lr)
    s.add(c(ll) != build(lr_t, None))
    return str(s.check())


def _paren(text):
    """Law-side term text of the lab (operation *, left associative, brackets) -> nested tuples of NAMES as written.
    Own parser: the check must not depend on the lab's term code."""
    toks, i = [], 0
    while i < len(text):
        ch = text[i]
        if ch.isspace():
            i += 1
        elif ch in "()*":
            toks.append(ch)
            i += 1
        else:
            j = i
            while j < len(text) and (text[j].isalnum() or text[j] == "_"):
                j += 1
            assert j > i, text
            toks.append(text[i:j])
            i = j
    pos = [0]

    def atom():
        tok = toks[pos[0]]
        pos[0] += 1
        if tok == "(":
            t = expr()
            assert toks[pos[0]] == ")"
            pos[0] += 1
            return t
        assert tok not in ")*", text
        return tok

    def expr():
        t = atom()
        while pos[0] < len(toks) and toks[pos[0]] == "*":
            pos[0] += 1
            t = (t, atom())
        return t
    t = expr()
    assert pos[0] == len(toks), text
    return t


# ------------------------------------------------------------------------------------------------------- driver
class _Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise _Timeout()


def _task(item):
    key, prog, law = item
    signal.signal(signal.SIGALRM, _alarm)
    signal.setitimer(signal.ITIMER_REAL, 60)
    c0 = time.process_time()
    try:
        cert = certificate(prog, law)
        if "error" in cert:
            out = {"cert": None, "error": cert["error"], "z3": None}
        else:
            out = {"cert": cert, "error": None, "z3": z3_check(cert)}
    except _Timeout:
        out = {"cert": None, "error": "timeout", "z3": None}
    except Exception as e:                                   # noqa: BLE001
        out = {"cert": None, "error": f"error {e!r}"[:200], "z3": None}
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    out.update(key=key, secs=round(time.process_time() - c0, 3))
    return out


def cmd_ledger(a):
    led = json.loads((LAB / a.ledger).read_text(encoding="utf-8"))
    items = [((e["pid"], e["ol"]), e["program"], e["law"]) for e in led["entries"] if e["instance_of"] is None]
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {tuple(r["key"]) for r in prev if "key" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "ledger": a.ledger, "ledger_sha256": sha(LAB / a.ledger),
                                 "settings": CFG, "sha256": {"p9/implies.py": sha(LAB / "p9" / "implies.py"),
                                                             "p9/wcheck.py": sha(LAB / "p9" / "wcheck.py")}}) + "\n")
    todo = [it for it in items if it[0] not in done]
    print(f"{now()} {len(items)} non-instance entries, {len(done)} done, {len(todo)} to do", flush=True)
    t0 = time.time()
    with mp.get_context("fork").Pool(a.workers, maxtasksperchild=100) as pool, out.open("a", encoding="utf-8") as fh:
        for rec in pool.imap_unordered(_task, todo, chunksize=4):
            fh.write(json.dumps(rec) + "\n")
            if time.time() - t0 > a.wall:
                print("wall limit reached; resume with the same command", flush=True)
                pool.terminate()
                break
    print(f"{now()} this call: {time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_table(a):
    rows = [r for r in rj(LAB / a.out) if "key" in r]
    print(f"file {a.out}: {len(rows)} entries")
    tab = collections.Counter()
    for r in rows:
        tab[("certificate" if r["cert"] else "no certificate: " + str(r["error"])[:40], str(r["z3"]))] += 1
    print(f"{'main-line derivation':44} {'z3 (QF_UF)':>10} {'entries':>8}")
    for k, v in sorted(tab.items()):
        print(f"{k[0]:44} {k[1]:>10} {v:8d}")
    ks = sorted(len(r["cert"]["instances"]) for r in rows if r["cert"])
    if ks:
        dist = collections.Counter(ks)
        print(f"instances of the home law per certificate: min {ks[0]}, median {ks[len(ks) // 2]}, max {ks[-1]}; "
              f"distribution {dict(sorted(dist.items()))}")
    print(f"cpu seconds: {sum(r['secs'] for r in rows):.1f}")


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.implies")
    ap.add_argument("cmd", choices=["ledger", "table", "one"])
    ap.add_argument("rest", nargs="*")
    ap.add_argument("--ledger", default="runs9/ledger/level3_v2.json")
    ap.add_argument("--out", default="runs9/implies/ledger_v2.jsonl")
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--wall", type=float, default=280.0)
    a = ap.parse_args(argv)
    if a.cmd == "ledger":
        cmd_ledger(a)
    elif a.cmd == "table":
        cmd_table(a)
    else:
        cert = certificate(a.rest[0], a.rest[1])
        print(json.dumps(cert, indent=1))
        if "error" not in cert:
            print("z3:", z3_check(cert))


if __name__ == "__main__":
    main()

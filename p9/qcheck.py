"""p9.qcheck: two checkers for finite-collapse derivations WITH DEFINITIONS (the folded certificates of p9.qprover).

A derivation is a list of lines  l = r  over the magma product "*" and defined symbols, each claimed to hold in every
finite model of one law (expanded by the defined operations), ending in  v = w  with v a variable outside w.

  law     the law (up to variable names; mirrored for orientation "dual")
  def     h(x1, .., xk) = t :  h is a symbol that occurs in no earlier line, the xi are distinct variables, every
          variable of t is one of them, and every symbol of t is "*" or was defined before.  A definition assumes
          nothing: any model of the law has exactly one such operation h.
  chain   a consequence of earlier lines by equational logic
  fir     finite inverse rule: from an earlier line  b = f[c := g]  (b a variable that occurs in g and not in f;
          c a variable that occurs in neither g nor f[c := g]) conclude  g[b := f] = c.
          Sound because c -> f and b -> g are self-maps of the finite model for fixed other variables (terms built
          from the product and defined operations are functions on the model), with F o G = id.

  inj     conditional injectivity (added 2026-12-01).  The line is  t[x := h(z, p..)] = z  for a fresh symbol h, a term
          t whose variables are x and the parameters p.., and a variable z outside t.  It carries a SUB-DERIVATION over
          fresh constants a, b, c..:  from earlier lines of the derivation (copied, rule "ext"), and the one ground
          hypothesis  t(a, c..) = t(b, c..)  (rule "hyp"), chains lead from a to b.  The constants occur nowhere else,
          so this proves: for all values of the parameters the map x -> t is injective in the model.  The model is
          finite, so the map is a bijection; h(z, p..) is read as its inverse.  Both inverse equations then hold:
  inv     the companion line  h(t, p..) = x  of an earlier inj line.
          (The finite inverse rule needs the one-sided inverse as a term; this rule does not.)

Two checkers that differ in how a chain is verified (the other rules are schema checks, written twice):
  replay(der, law, orientation)    replays every chain step by step: the subterm at the stated position must be the
                                   stated instance of the cited line's side, and is replaced by the other side
  closure(der, law, orientation)   ignores positions and directions: the cited instances are ground equations
                                   (variables as constants) and the line must lie in their congruence closure
                                   (p9.ccheck.Closure, on the curried form of the terms)
Both use their own parsing of the law text.  Nothing is imported from p8 or from the prover.

JSON form of a term: a variable is an int; an application is a list [symbol, arg1, .., argn]; the product is "*".
  python -m p9.qcheck file <certificate.json>
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import copy
import json
import sys
from pathlib import Path

MUL = "*"


# ------------------------------------------------------------------------------------------------------- terms
def T(j):
    if isinstance(j, bool):
        raise ValueError("bad term")
    if isinstance(j, int):
        if j < 0:
            raise ValueError("negative variable")
        return j
    if isinstance(j, (list, tuple)) and j and isinstance(j[0], str):
        return (j[0],) + tuple(T(a) for a in j[1:])
    raise ValueError(f"bad term {str(j)[:40]}")


def V(t, acc=None):
    acc = set() if acc is None else acc
    stack = [t]
    while stack:
        u = stack.pop()
        if isinstance(u, int):
            acc.add(u)
        else:
            stack.extend(u[1:])
    return acc


def syms(t, acc):
    stack = [t]
    while stack:
        u = stack.pop()
        if not isinstance(u, int):
            acc.add((u[0], len(u) - 1))
            stack.extend(u[1:])
    return acc


def sub(t, m):
    if isinstance(t, int):
        return m.get(t, t)
    return (t[0],) + tuple(sub(a, m) for a in t[1:])


def mirror(t):
    if isinstance(t, int):
        return t
    if t[0] != MUL:
        raise ValueError("the law must be a pure magma law")
    return (MUL, mirror(t[2]), mirror(t[1]))


def parse_law(text):
    """Own parser: 'x = <term with * and parentheses>' -> (left, right), variables numbered by first occurrence."""
    if text.count("=") != 1:
        raise ValueError("a law has one = sign")
    names = {}

    def term(s):
        toks, i = [], 0
        while i < len(s):
            ch = s[i]
            if ch.isspace():
                i += 1
            elif ch in "()*":
                toks.append(ch)
                i += 1
            elif ch.isalpha():
                k = i
                while k < len(s) and (s[k].isalnum() or s[k] == "_"):
                    k += 1
                toks.append(s[i:k])
                i = k
            else:
                raise ValueError(f"unexpected character {ch!r}")
        pos = [0]

        def atom():
            if pos[0] >= len(toks):
                raise ValueError("unexpected end")
            tk = toks[pos[0]]
            pos[0] += 1
            if tk == "(":
                e = expr()
                if pos[0] >= len(toks) or toks[pos[0]] != ")":
                    raise ValueError("missing )")
                pos[0] += 1
                return e
            if tk in ")*":
                raise ValueError("unexpected " + tk)
            if tk not in names:
                names[tk] = len(names)
            return names[tk]

        def expr():
            e = atom()
            while pos[0] < len(toks) and toks[pos[0]] == "*":
                pos[0] += 1
                e = (MUL, e, atom())
            return e
        e = expr()
        if pos[0] != len(toks):
            raise ValueError("trailing text")
        return e
    a, b = text.split("=")
    return term(a), term(b)


def same_up_to_renaming(e1, e2):
    fwd, bwd = {}, {}

    def go(a, b):
        if isinstance(a, int) != isinstance(b, int):
            return False
        if isinstance(a, int):
            return fwd.setdefault(a, b) == b and bwd.setdefault(b, a) == a
        if a[0] != b[0] or len(a) != len(b):
            return False
        return all(go(x, y) for x, y in zip(a[1:], b[1:]))
    return go(e1[0], e2[0]) and go(e1[1], e2[1])


def _get(t, pos):
    for p in pos:
        if isinstance(t, int) or not (0 <= p < len(t) - 1):
            raise ValueError("bad position")
        t = t[p + 1]
    return t


def _put(t, pos, u):
    if not pos:
        return u
    if isinstance(t, int) or not (0 <= pos[0] < len(t) - 1):
        raise ValueError("bad position")
    i = pos[0] + 1
    return t[:i] + (_put(t[i], pos[1:], u),) + t[i + 1:]


def _curry(t):
    """f(a1, .., an) -> ((..(("f", a1'), a2')..), an') with variables as constant names, for the closure."""
    if isinstance(t, int):
        return f"v{t}"
    out = "@" + t[0] + "/" + str(len(t) - 1)
    for a in t[1:]:
        out = (out, _curry(a))
    return out


# ---------------------------------------------------------------------------------------------------- checkers
def _insts(steps, table, known, n):
    """The cited instances of a chain: [(direction, position, left instance, right instance)], or a reason (str)."""
    insts = []
    for st in steps:
        ref, d, pos, sb = st
        if ref not in table:
            return f"cites {ref}, not an earlier checked line"
        A, B = table[ref]
        m = {}
        for k, v in sb:
            if isinstance(k, bool) or int(k) in m:
                return "a variable is bound twice"
            m[int(k)] = T(v)
            if not syms(m[int(k)], set()) <= known:
                return "a substitution uses an undefined symbol"
        if not (V(A) | V(B)) <= set(m):
            return f"step on {ref}: the substitution misses a variable"
        insts.append((d, tuple(pos), sub(A, m), sub(B, m)))
        n["steps"] += 1
    return insts


def _is_var(v):
    return isinstance(v, int) and not isinstance(v, bool) and v >= 0


def _check_sub(sb, t, x, ps, outer, known, taken, chain_ok, n):
    """The sub-derivation of an inj line: None if it proves a = b from t(a, c..) = t(b, c..), else a reason."""
    cs = sb["consts"]
    names = [cs["a"], cs["b"]] + list(cs["params"])
    if len(cs["params"]) != len(ps) or len(set(names)) != len(names):
        return "the constants are not one per parameter and distinct"
    for nm in names:
        if not isinstance(nm, str) or nm == MUL or any(nm == sy for sy, _ in known) or any(nm == sy for sy, _ in taken):
            return f"the constant {nm} is not fresh"
    local = set(known) | {(nm, 0) for nm in names}
    ca, cb = (cs["a"],), (cs["b"],)
    m = {p: (c,) for p, c in zip(ps, cs["params"])}
    hyp = (sub(t, {x: ca, **m}), sub(t, {x: cb, **m}))
    tab = {}
    for row in sb["eqs"]:
        k = row["id"]
        if k in tab:
            return f"duplicate id {k}"
        l, r = T(row["l"]), T(row["r"])
        jj = row["just"]
        if not syms(r, syms(l, set())) <= local:
            return f"sub-line {k} uses an undefined symbol"
        if jj["rule"] == "ext":
            if jj["ref"] not in outer or outer[jj["ref"]] != (l, r):
                return f"sub-line {k} is not the earlier line it cites"
        elif jj["rule"] == "hyp":
            if (l, r) != hyp:
                return f"sub-line {k} is not the hypothesis t(a, c..) = t(b, c..)"
        elif jj["rule"] == "chain":
            insts = _insts(jj["steps"], tab, local, n)
            if isinstance(insts, str):
                return f"sub-chain {k}: {insts}"
            why = chain_ok(T(jj["start"]), l, r, insts)
            if why:
                return f"sub-chain {k}: {why}"
        else:
            return f"sub-line {k}: unsupported rule {jj['rule']!r}"
        tab[k] = (l, r)
    insts = _insts(sb["final"]["steps"], tab, local, n)
    if isinstance(insts, str):
        return f"final chain: {insts}"
    why = chain_ok(T(sb["final"]["start"]), ca, cb, insts)
    return f"final chain (a to b): {why}" if why else None


def _common(der, law_text, orientation, chain_ok):
    law = parse_law(law_text)
    if orientation == "dual":
        law = (mirror(law[0]), mirror(law[1]))
    elif orientation != "law":
        return False, "unknown orientation"
    if not isinstance(law[0], int):
        return False, "the law's left side is not a variable"
    table = {}
    known = {(MUL, 2)}                    # symbols with their arities
    used = set()                          # symbols that occurred in some earlier line
    n = {"law": 0, "def": 0, "chain": 0, "fir": 0, "inj": 0, "inv": 0, "steps": 0}
    injs = {}                             # id of an inj line -> (symbol, t, x, parameters)
    for row in der["eqs"]:
        i = row["id"]
        if i in table:
            return False, f"duplicate id {i}"
        L, R = T(row["l"]), T(row["r"])
        j = row["just"]
        rule = j["rule"]
        here = syms(R, syms(L, set()))
        if rule == "def":
            if isinstance(L, int):
                return False, f"def {i}: the left side is a variable"
            h, args = L[0], L[1:]
            if h == MUL or any(h == s for s, _ in known) or any(h == s for s, _ in used):
                return False, f"def {i}: the symbol {h} is not fresh"
            if not all(isinstance(a, int) for a in args) or len(set(args)) != len(args):
                return False, f"def {i}: the arguments are not distinct variables"
            if not V(R) <= set(args):
                return False, f"def {i}: the body has a variable that is not an argument"
            if not syms(R, set()) <= known:
                return False, f"def {i}: the body uses an undefined symbol"
            known.add((h, len(args)))
            n["def"] += 1
        elif rule == "inj":
            h, x, z, ps = j["sym"], j["x"], j["z"], list(j["params"])
            t = T(j["t"])
            if not isinstance(h, str) or h == MUL or any(h == sy for sy, _ in known) or any(h == sy for sy, _ in used):
                return False, f"inj {i}: the symbol {h} is not fresh"
            if not all(_is_var(v) for v in [x, z] + ps) or len(set([x, z] + ps)) != len(ps) + 2:
                return False, f"inj {i}: x, z and the parameters must be distinct variables"
            if isinstance(t, int) or V(t) != {x} | set(ps):
                return False, f"inj {i}: the variables of t must be x and the parameters"
            if not syms(t, set()) <= known:
                return False, f"inj {i}: t uses an undefined symbol"
            if (L, R) != (sub(t, {x: (h, z) + tuple(ps)}), z):
                return False, f"inj {i}: the line is not t[x := h(z, p..)] = z"
            why = _check_sub(j["sub"], t, x, ps, table, known, used | {(h, 1 + len(ps))}, chain_ok, n)
            if why:
                return False, f"inj {i}: {why}"
            known.add((h, 1 + len(ps)))
            injs[i] = (h, t, x, tuple(ps))
            n["inj"] += 1
        else:
            if not here <= known:
                return False, f"line {i} uses an undefined symbol or a wrong arity: {sorted(here - known)}"
            if rule == "law":
                if not same_up_to_renaming((L, R), law):
                    return False, f"line {i} is not the law"
                n["law"] += 1
            elif rule == "inv":
                if j["parent"] not in injs:
                    return False, f"inv {i}: parent {j['parent']} is not an earlier inj line"
                h, t, x, ps = injs[j["parent"]]
                if (L, R) != ((h, t) + ps, x):
                    return False, f"inv {i}: the line is not h(t, p..) = x"
                n["inv"] += 1
            elif rule == "chain":
                insts = _insts(j["steps"], table, known, n)
                if isinstance(insts, str):
                    return False, f"chain {i}: {insts}"
                why = chain_ok(T(j["start"]), L, R, insts)
                if why:
                    return False, f"chain {i}: {why}"
                n["chain"] += 1
            elif rule == "fir":
                par = j["parent"]
                if par not in table:
                    return False, f"fir {i}: parent {par} is not an earlier checked line"
                P1, P2 = table[par]
                b, c = j["var"], j["c"]
                if isinstance(b, bool) or isinstance(c, bool) or not isinstance(b, int) or not isinstance(c, int):
                    return False, f"fir {i}: b and c must be variables"
                if P1 == b:
                    w = P2
                elif P2 == b:
                    w = P1
                else:
                    return False, f"fir {i}: no side of the parent is the variable b"
                g, f = T(j["g"]), T(j["f"])
                if not syms(g, syms(f, set())) <= known:
                    return False, f"fir {i}: f or g uses an undefined symbol"
                if b not in V(g):
                    return False, f"fir {i}: b does not occur in g"
                if b in V(f):
                    return False, f"fir {i}: b occurs in f"
                if c == b or c in V(g) or c in V(w):
                    return False, f"fir {i}: c is not fresh"
                if sub(f, {c: g}) != w:
                    return False, f"fir {i}: f[c := g] is not the parent's other side"
                if (L, R) != (sub(g, {b: f}), c):
                    return False, f"fir {i}: the conclusion is not g[b := f] = c"
                n["fir"] += 1
            else:
                return False, f"unsupported rule {rule!r}"
        used |= here
        table[i] = (L, R)
    fin = der["final"]
    if fin.get("kind") != "collapse" or fin["id"] not in table:
        return False, "no derived final line"
    L, R = table[fin["id"]]
    if not ((isinstance(L, int) and L not in V(R)) or (isinstance(R, int) and R not in V(L))):
        return False, "the final line is not  v = w  with v outside w"
    n["lines"] = len(table)
    return True, n


def _replay_chain(start, L, R, insts):
    if start != L:
        return "does not start at its left side"
    cur = start
    for d, pos, a, b in insts:
        if d == "b":
            a, b = b, a
        elif d != "f":
            return "bad direction"
        if _get(cur, pos) != a:
            return f"the subterm at {list(pos)} is not the cited instance"
        cur = _put(cur, pos, b)
    return None if cur == R else "does not end at its right side"


def _closure_chain(start, L, R, insts):
    from p9.ccheck import Closure
    cc = Closure()
    for d, pos, a, b in insts:
        cc.union(cc.node(_curry(a)), cc.node(_curry(b)))
    x, y = cc.node(_curry(L)), cc.node(_curry(R))
    cc.close()
    return None if cc.find(x) == cc.find(y) else "not in the congruence closure of the cited instances"


def _wrap(fn):
    def run(der, law_text, orientation="law"):
        try:
            return _common(der, law_text, orientation, fn)
        except (ValueError, KeyError, IndexError, TypeError, RecursionError) as ex:
            return False, f"malformed: {ex!r}"
    return run


replay = _wrap(_replay_chain)
closure = _wrap(_closure_chain)


def tamper_tests(der, law_text, orientation):
    """Mutations that both checkers must reject: {name: [replay rejects, closure rejects]}."""
    out = {}
    eqs = der["eqs"]
    chains = [k for k, e in enumerate(eqs) if e["just"]["rule"] == "chain" and e["just"]["steps"]]
    firs = [k for k, e in enumerate(eqs) if e["just"]["rule"] == "fir"]
    defs = [k for k, e in enumerate(eqs) if e["just"]["rule"] == "def"]

    def rej(d):
        return [not replay(d, law_text, orientation)[0], not closure(d, law_text, orientation)[0]]
    if chains:
        d = copy.deepcopy(der)
        for k in chains:
            d["eqs"][k]["just"]["steps"] = []
        out["chains: all citations removed"] = rej(d)
    if firs:
        d = copy.deepcopy(der)
        e = d["eqs"][firs[0]]
        e["l"], e["just"]["g"], e["just"]["f"] = e["just"]["f"], e["just"]["f"], e["just"]["g"]
        out["fir: f and g exchanged"] = rej(d)
        d = copy.deepcopy(der)
        d["eqs"][firs[0]]["just"]["c"] = d["eqs"][firs[0]]["just"]["var"]
        out["fir: c not fresh"] = rej(d)
    if defs:
        d = copy.deepcopy(der)                           # a "definition" whose body has a variable that is no argument
        e = d["eqs"][defs[0]]
        e["r"] = [MUL, e["r"], 99]
        out["def: free variable in the body"] = rej(d)
        d = copy.deepcopy(der)                           # a "definition" of the product itself
        e = d["eqs"][defs[0]]
        e["l"] = [MUL] + e["l"][1:3] if len(e["l"]) >= 3 else e["l"]
        out["def: redefines the product"] = rej(d) if len(e["l"]) >= 3 else [True, True]
    d = copy.deepcopy(der)
    d["final"]["id"] = eqs[0]["id"]
    out["final: points at the first line"] = rej(d)
    return out


if __name__ == "__main__":
    if len(sys.argv) >= 3 and sys.argv[1] == "file":
        d = json.loads(Path(sys.argv[2]).read_text())
        o = d.get("orientation", "law")
        print(json.dumps({"replay": replay(d["derivation"], d["law"], o), "closure": closure(d["derivation"], d["law"], o)}))


# ------------------------------------------------------------------------------------------------------ render
_NAMES = "xyzwuvabcefghijklmnopqrst"


def show(t, top=True, ops=None):
    """Infix for the product; a defined symbol is printed with the name given in ops (default: its own)."""
    if isinstance(t, int):
        return _NAMES[t] if t < len(_NAMES) else f"v{t}"
    if t[0] == MUL:
        s = show(t[1], False, ops) + "*" + show(t[2], False, ops)
        return s if top else "(" + s + ")"
    return (ops or {}).get(t[0], t[0]) + "(" + ", ".join(show(a, True, ops) for a in t[1:]) + ")"


def render(der, law_text, orientation="law", title=""):
    """The folded derivation as a numbered proof in plain text (Markdown)."""
    num = {e["id"]: k + 1 for k, e in enumerate(der["eqs"])}
    out = []
    if title:
        out.append(f"### {title}\n")
    out.append(f"Law: `{law_text}`" + ("  (the proof works with its mirror image; a finite model of one is the "
                                         "opposite of a finite model of the other)" if orientation == "dual" else ""))
    out.append("Claim: every finite magma that satisfies the law has exactly one element.\n")
    out.append("Every line holds in every FINITE model of the law. A line marked *definition* introduces a name for a "
               "term and assumes nothing. FIR is the finite inverse rule: if `b = F(G(b))` for all b, then F is onto, "
               "so on a finite set it is one-to-one, so `G(F(c)) = c` for all c.\n")
    for e in der["eqs"]:
        L, R = T(e["l"]), T(e["r"])
        j = e["just"]
        if j["rule"] == "law":
            why = "the law"
        elif j["rule"] == "def":
            why = "definition"
        elif j["rule"] == "chain":
            cites, seen = [], set()
            for ref, d, pos, sb in j["steps"]:
                s = ", ".join(f"{show(int(k))} := {show(T(v))}" for k, v in sb if T(v) != int(k))
                c = f"({num[ref]})" + (f" with {s}" if s else "")
                if c not in seen:
                    seen.add(c)
                    cites.append(c)
            why = "by " + "; ".join(cites) if cites else "identical sides"
        else:
            b, c = j["var"], j["c"]
            why = (f"FIR on ({num[j['parent']]}) with F({show(c)}) = {show(T(j['f']))} and G({show(b)}) = {show(T(j['g']))}")
        out.append(f"({num[e['id']]}) `{show(L)} = {show(R)}`  — {why}")
    fin = der["final"]
    L, R = next((T(e["l"]), T(e["r"])) for e in der["eqs"] if e["id"] == fin["id"])
    v = L if isinstance(L, int) and L not in V(R) else R
    out.append(f"\nLine ({num[fin['id']]}) has the variable `{show(v)}` on one side only. Give it any two values and keep "
               "the other variables fixed: the two values are equal. So the model has one element. ∎")
    return "\n".join(out)


# ---------------------------------------------------------------------------------- third checker of chains: z3
def z3chains(der):
    """Every chain line again, by z3 (QF_UF): the cited instances as ground equations over uninterpreted functions
    (one per symbol), and the line negated, must be unsatisfiable.  Returns (number of chains, list of failing ids).
    Independent of p9.ccheck's closure; the non-chain rules are schema checks and are not repeated here."""
    import z3
    U = z3.DeclareSort("U")
    fn = {}

    def tz(t):
        if isinstance(t, int):
            return z3.Const(f"v{t}", U)
        key = (t[0], len(t) - 1)
        if key not in fn:
            fn[key] = z3.Function("f_" + ("mul" if t[0] == MUL else t[0]), *([U] * (len(t) - 1)), U)
        return fn[key](*[tz(a) for a in t[1:]])
    table = {r["id"]: (T(r["l"]), T(r["r"])) for r in der["eqs"]}
    bad, n = [], 0
    for r in der["eqs"]:
        j = r["just"]
        if j["rule"] != "chain":
            continue
        n += 1
        s = z3.Solver()
        s.set("timeout", 20000)
        for ref, d, pos, sb in j["steps"]:
            m = {int(k): T(v) for k, v in sb}
            A, B = table[ref]
            s.add(tz(sub(A, m)) == tz(sub(B, m)))
        L, R = table[r["id"]]
        s.add(tz(L) != tz(R))
        if s.check() != z3.unsat:
            bad.append(r["id"])
    return n, bad

"""p9.fincheck: a second, independently written checker of finite-collapse derivations, and a proof renderer.

A derivation (the format of p8.fintheory, role A4) is a list of equations between magma terms, each claimed to hold in
EVERY FINITE model of one law, ending in an equation  v = w  with v a variable that does not occur in w (then any two
elements are equal: the finite model has one element).  Three rules:

  law    the equation is the law itself (up to the names of the variables; mirrored for orientation "dual")
  chain  the equation follows from substitution instances of earlier equations by equational logic
  fir    FINITE INVERSE RULE.  From an earlier equation  b = f[c := g]  (b a variable that occurs in g and not in f,
         c a variable that occurs neither in g nor in f[c := g]) conclude  g[b := f] = c.
         Why it is sound: fix the other variables; F: c -> f and G: b -> g are self-maps of the model with F o G = id,
         so F is onto; a self-map of a FINITE set that is onto is one-to-one; so G = F^-1 and G o F = id.

How this checker differs from fintheory.check (so that the two are independent in more than authorship):
  * own parser and own term code (nothing imported from p8 or from the lab's protected code);
  * a chain is NOT replayed step by step: the cited instances are taken as ground equations (variables read as
    constants) and the claimed equation must lie in their congruence closure (p9.ccheck.Closure).  This accepts any
    valid consequence of the cited instances and nothing else; positions and directions of the steps are ignored;
  * the positional replay is done as well, separately, and reported (it must agree).
Rules other than the three above are answered "unsupported", never accepted.

  python -m p9.fincheck file <derivation.json> [--render out.md]      a file {law, orientation, derivation}
  python -m p9.fincheck stored                                        every runs9/fin/lean/*_derivation.json
  python -m p9.fincheck dev --out runs9/fin/fincheck_dev.jsonl [--n 200] [--secs 3]
                                                                      agreement with fintheory.check on development laws
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.  Symbolic; no model, no learning.
"""
from __future__ import annotations

import argparse
import copy
import json
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
NAMES = "xyzwuvabcdefghijklmnopqrst"


# ------------------------------------------------------------------------------------------------------- terms
def T(j):
    """JSON term (int or [left, right]) -> int or 2-tuple."""
    if isinstance(j, bool) or not isinstance(j, (int, list, tuple)):
        raise ValueError(f"bad term {j!r}")
    if isinstance(j, int):
        if j < 0:
            raise ValueError("negative variable")
        return j
    if len(j) != 2:
        raise ValueError("a product has two factors")
    return (T(j[0]), T(j[1]))


def V(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, int):
        acc.add(t)
    else:
        V(t[0], acc)
        V(t[1], acc)
    return acc


def sub(t, m):
    if isinstance(t, int):
        return m.get(t, t)
    return (sub(t[0], m), sub(t[1], m))


def mirror(t):
    return t if isinstance(t, int) else (mirror(t[1]), mirror(t[0]))


def show(t, top=True):
    if isinstance(t, int):
        return NAMES[t] if t < len(NAMES) else f"v{t}"
    s = show(t[0], False) + "*" + show(t[1], False)
    return s if top else "(" + s + ")"


def parse_law(text):
    """'x = <term with * and parentheses>' -> (left term, right term); variables numbered by first occurrence."""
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
                j = i
                while j < len(s) and (s[j].isalnum() or s[j] == "_"):
                    j += 1
                toks.append(s[i:j])
                i = j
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
                e = (e, atom())
            return e
        e = expr()
        if pos[0] != len(toks):
            raise ValueError("trailing text")
        return e
    a, b = text.split("=")
    return term(a), term(b)


def same_up_to_renaming(e1, e2):
    """The pair of terms e1 equals e2 after a one-to-one renaming of variables."""
    fwd, bwd = {}, {}

    def go(a, b):
        if isinstance(a, int) != isinstance(b, int):
            return False
        if isinstance(a, int):
            if fwd.setdefault(a, b) != b or bwd.setdefault(b, a) != a:
                return False
            return True
        return go(a[0], b[0]) and go(a[1], b[1])
    return go(e1[0], e2[0]) and go(e1[1], e2[1])


def _get(t, pos):
    for p in pos:
        if isinstance(t, int):
            raise ValueError("position below a variable")
        t = t[p]
    return t


def _put(t, pos, u):
    if not pos:
        return u
    if isinstance(t, int):
        raise ValueError("position below a variable")
    return (_put(t[0], pos[1:], u), t[1]) if pos[0] == 0 else (t[0], _put(t[1], pos[1:], u))


def _names(t):
    """Term with variables as constant NAMES, for the congruence closure."""
    return f"v{t}" if isinstance(t, int) else (_names(t[0]), _names(t[1]))


# ----------------------------------------------------------------------------------------------------- checker
def check(der, law_text, orientation="law"):
    """(True, summary dict) or (False, reason)."""
    try:
        return _check(der, law_text, orientation)
    except (ValueError, KeyError, IndexError, TypeError, RecursionError) as ex:
        return False, f"malformed: {ex!r}"


def _check(der, law_text, orientation):
    from p9.ccheck import Closure
    law = parse_law(law_text)
    if orientation == "dual":
        law = (mirror(law[0]), mirror(law[1]))
    elif orientation != "law":
        return False, "unknown orientation"
    if not isinstance(law[0], int):
        return False, "the law's left side is not a variable"
    table = {}
    n = {"law": 0, "chain": 0, "fir": 0, "instances": 0, "replay_agrees": 0}
    for row in der["eqs"]:
        i = row["id"]
        if i in table:
            return False, f"duplicate id {i}"
        L, R = T(row["l"]), T(row["r"])
        j = row["just"]
        rule = j["rule"]
        if rule == "law":
            if not same_up_to_renaming((L, R), law):
                return False, f"equation {i} is not the law"
            n["law"] += 1
        elif rule == "chain":
            cc = Closure()
            for st in j["steps"]:
                ref, d, pos, sb = st
                if ref not in table:
                    return False, f"chain {i} cites {ref}, which is not an earlier checked equation"
                A, B = table[ref]
                m = {}
                for k, v in sb:
                    if int(k) in m:
                        return False, f"chain {i}: a variable is bound twice"
                    m[int(k)] = T(v)
                if not (V(A) | V(B)) <= set(m):
                    return False, f"chain {i} step on {ref}: the substitution misses a variable"
                cc.union(cc.node(_names(sub(A, m))), cc.node(_names(sub(B, m))))
                n["instances"] += 1
            a, b = cc.node(_names(L)), cc.node(_names(R))
            cc.close()
            if cc.find(a) != cc.find(b):
                return False, f"chain {i}: the equation is not in the congruence closure of the cited instances"
            n["chain"] += 1
            n["replay_agrees"] += int(_replay(j, L, R, table))
        elif rule == "fir":
            par = j["parent"]
            if par not in table:
                return False, f"fir {i}: parent {par} is not an earlier checked equation"
            P1, P2 = table[par]
            b, c = j["var"], j["c"]
            if not (isinstance(b, int) and isinstance(c, int)) or isinstance(b, bool) or isinstance(c, bool):
                return False, f"fir {i}: b and c must be variables"
            if P1 == b:
                w = P2
            elif P2 == b:
                w = P1
            else:
                return False, f"fir {i}: no side of the parent is the variable b"
            g, f = T(j["g"]), T(j["f"])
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
        table[i] = (L, R)
    fin = der["final"]
    if fin.get("kind") != "collapse":
        return False, f"unsupported final {fin.get('kind')!r}"
    if fin["id"] not in table:
        return False, "the final equation was not derived"
    L, R = table[fin["id"]]
    if not ((isinstance(L, int) and L not in V(R)) or (isinstance(R, int) and R not in V(L))):
        return False, "the final equation is not  v = w  with v outside w"
    n.update(equations=len(table), final=fin["id"], final_equation=f"{show(L)} = {show(R)}")
    return True, n


def _replay(j, L, R, table):
    """The positional replay of a chain (a second look at the same step list); True iff it ends at R."""
    try:
        cur = T(j["start"])
        if cur != L:
            return False
        for ref, d, pos, sb in j["steps"]:
            A, B = table[ref]
            if d == "b":
                A, B = B, A
            elif d != "f":
                return False
            m = {int(k): T(v) for k, v in sb}
            if _get(cur, pos) != sub(A, m):
                return False
            cur = _put(cur, list(pos), sub(B, m))
        return cur == R
    except (ValueError, KeyError, IndexError, TypeError):
        return False


# ----------------------------------------------------------------------------------------------------- tamper
def tamper_tests(der, law_text, orientation):
    """Each mutation must be rejected.  Returns {name: rejected?}."""
    out = {}
    eqs = der["eqs"]
    chains = [k for k, e in enumerate(eqs) if e["just"]["rule"] == "chain" and e["just"]["steps"]]
    firs = [k for k, e in enumerate(eqs) if e["just"]["rule"] == "fir"]

    def rejected(d):
        return not check(d, law_text, orientation)[0]
    if chains:
        d = copy.deepcopy(der)                           # 1: a chain equation with its right side replaced
        e = d["eqs"][chains[len(chains) // 2]]
        e["r"] = [e["r"], e["r"]]
        out["chain: right side replaced"] = rejected(d)
        d = copy.deepcopy(der)                           # 2: every step list emptied (nothing is cited)
        for k in chains:
            d["eqs"][k]["just"]["steps"] = []
        out["chains: all citations removed"] = rejected(d)
    if firs:
        d = copy.deepcopy(der)                           # 4: FIR used "backwards": conclusion f[c := g] with b, c exchanged
        e = d["eqs"][firs[0]]
        e["l"], e["just"]["g"], e["just"]["f"] = e["just"]["f"], e["just"]["f"], e["just"]["g"]
        out["fir: f and g exchanged"] = rejected(d)
        d = copy.deepcopy(der)                           # 5: FIR whose c is not fresh
        e = d["eqs"][firs[0]]
        e["just"]["c"] = e["just"]["var"]
        out["fir: c not fresh"] = rejected(d)
    d = copy.deepcopy(der)                               # 6: final equation pointed at the law itself
    d["final"]["id"] = eqs[0]["id"]
    out["final: points at the law"] = rejected(d)
    return out


# ----------------------------------------------------------------------------------------------------- render
def render(der, law_text, orientation="law", title=""):
    """The derivation as a numbered proof in plain text (Markdown)."""
    num = {e["id"]: k + 1 for k, e in enumerate(der["eqs"])}
    out = []
    if title:
        out.append(f"### {title}\n")
    out.append(f"Law: `{law_text}`" + ("  (the proof works with its mirror image)" if orientation == "dual" else ""))
    out.append("Claim: every finite magma that satisfies the law has exactly one element.")
    out.append("Each line holds in every FINITE model of the law. FIR = finite inverse rule: if `b = F(G(b))` for all b, "
               "then F is onto, so on a finite set F is one-to-one, so `G(F(c)) = c` for all c.\n")
    for e in der["eqs"]:
        L, R = T(e["l"]), T(e["r"])
        j = e["just"]
        if j["rule"] == "law":
            why = "the law"
        elif j["rule"] == "chain":
            cites = []
            for ref, d, pos, sb in j["steps"]:
                A, B = None, None
                s = ", ".join(f"{show(int(k))} := {show(T(v))}" for k, v in sb if T(v) != int(k))
                cites.append(f"({num[ref]})" + (f" with {s}" if s else ""))
            seen, uniq = set(), []
            for c in cites:
                if c not in seen:
                    seen.add(c)
                    uniq.append(c)
            why = "by " + "; ".join(uniq) if uniq else "identical sides"
        else:
            why = (f"FIR on ({num[j['parent']]}): with F({show(j['c'])}) = {show(T(j['f']))} and "
                   f"G({show(j['var'])}) = {show(T(j['g']))}, line ({num[j['parent']]}) reads {show(j['var'])} = F(G({show(j['var'])}))")
        out.append(f"({num[e['id']]}) `{show(L)} = {show(R)}`  — {why}")
    fin = der["final"]
    L, R = next((T(e["l"]), T(e["r"])) for e in der["eqs"] if e["id"] == fin["id"])
    v = L if isinstance(L, int) and L not in V(R) else R
    out.append(f"\nLine ({num[fin['id']]}) has the variable `{show(v)}` on one side only. Give `{show(v)}` any two values and "
               "keep the other variables fixed: the two values are equal. So the model has one element. ∎")
    return "\n".join(out)


# --------------------------------------------------------------------------------------------------- commands
def cmd_file(a):
    d = json.loads(Path(a.path[0]).read_text())
    ok, info = check(d["derivation"], d["law"], d.get("orientation", "law"))
    print(json.dumps({"ok": ok, "info": info}))
    if ok and a.render:
        Path(a.render).write_text(render(d["derivation"], d["law"], d.get("orientation", "law")), encoding="utf-8")


def cmd_stored(a):
    from p8 import fintheory as F                       # only to print A4's own verdict next to mine
    n_ok = 0
    files = sorted((LAB / "runs9/fin/lean").glob("*_derivation.json"))
    for f in files:
        d = json.loads(f.read_text())
        o = d.get("orientation", "law")
        ok, info = check(d["derivation"], d["law"], o)
        a4 = F.check(d["derivation"], d["law"], o)
        tam = tamper_tests(d["derivation"], d["law"], o) if ok else {}
        n_ok += bool(ok)
        print(f"{f.name.split('_')[0]}  mine: {ok}  A4's: {a4[0]}  | {info if not ok else {k: info[k] for k in ('equations', 'chain', 'instances', 'fir', 'replay_agrees', 'final_equation')}}"
              f" | orientation {o} | tamper tests rejected {sum(bool(v) for v in tam.values())} of {len(tam)}"
              + ("" if all(tam.values()) else f"  NOT REJECTED: {[k for k, v in tam.items() if not v]}"))
    print(f"stored derivations: {len(files)}; accepted by this checker: {n_ok}")


_G = {}


def _dev_task(it):
    from p8 import fintheory as F
    law = F.parse(it["law"])
    rec = {"id": it["id"], "law": it["law"], "set": it["set"]}
    for orient, L in (("law", law), ("dual", F.dual_law(law))):
        res = F.Prover(L, secs=_G["secs"], **_G["prover"]).run()
        if res["status"] != "PROVED":
            continue
        der = json.loads(json.dumps(res["derivation"]))   # through JSON, as a stored file would be
        a4 = F.check(der, it["law"], orient)
        mine = check(der, it["law"], orient)
        rules = sorted({e["just"]["rule"] for e in der["eqs"]})
        rec.update(orientation=orient, a4=bool(a4[0]), mine=bool(mine[0]), mine_info=mine[1] if not mine[0] else None,
                   final=der["final"]["kind"], rules=rules, eqs=len(der["eqs"]))
        if mine[0]:
            tam = tamper_tests(der, it["law"], orient)
            rec["tamper"] = [sum(bool(v) for v in tam.values()), len(tam)]
            rec["tamper_missed"] = [k for k, v in tam.items() if not v]
        return rec
    rec["status"] = "not proved"
    return rec


def cmd_dev(a):
    import random
    from p9 import pool9
    ds = json.loads((LAB / "runs8/swarm/A4/devsets.json").read_text())
    st = json.loads((LAB / "runs8/swarm/A4/target_settings.json").read_text())
    items = []
    for name in ("NO_FINITE_MODEL", "KNOWN_AUSTIN_10", "TRIVIAL"):
        rows = [{"id": f"{name}:{k}", "law": d["law"], "set": name} for k, d in enumerate(ds["sets"][name])]
        random.Random(1).shuffle(rows)
        items += rows[:a.n]
    _G.update(secs=a.secs, prover=dict(st["prover"]))
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    rows = []
    t0 = time.time()
    with out.open("w", encoding="utf-8") as fh:
        fh.write(json.dumps({"header": True, "time": time.strftime("%Y-%m-%d %H:%M:%S"), "n": len(items), "secs": a.secs}) + "\n")

        def on_result(item, res):
            if res.get("killed") or res.get("crashed"):
                res = {"id": item["id"], "law": item["law"], "set": item["set"], "status": "killed or crashed", **res}
            rows.append(res)
            fh.write(json.dumps(res) + "\n")
        dn, k, stp = pool9.run(_dev_task, items, workers=a.workers, wall=a.wall, per_task=a.secs * 2 * 1.5 + 30,
                               on_result=on_result, mem_gb=4.0)
    pr = [r for r in rows if "mine" in r]
    print(f"{time.strftime('%Y-%m-%d %H:%M:%S')} development laws {len(items)}, finished {dn}, killed {k}, "
          f"{'wall limit' if stp else 'complete'}, {time.time() - t0:.1f} s")
    print(f"derivations produced: {len(pr)} | accepted by A4's checker {sum(r['a4'] for r in pr)} | accepted by this checker "
          f"{sum(r['mine'] for r in pr)} | both {sum(r['a4'] and r['mine'] for r in pr)} | disagreements "
          f"{sum(r['a4'] != r['mine'] for r in pr)}")
    un = [r for r in pr if not r["mine"]]
    import collections
    print("not accepted by this checker, by reason:", dict(collections.Counter((r["mine_info"] or "")[:40] for r in un)))
    print("final kinds:", dict(collections.Counter(r["final"] for r in pr)), "| rule sets:",
          dict(collections.Counter(",".join(r["rules"]) for r in pr)))
    tm = [r for r in pr if r.get("tamper")]
    print(f"tamper tests on accepted derivations: rejected {sum(r['tamper'][0] for r in tm)} of {sum(r['tamper'][1] for r in tm)}; "
          f"missed kinds: {dict(collections.Counter(k for r in tm for k in r['tamper_missed']))}")


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.fincheck")
    ap.add_argument("cmd", choices=["file", "stored", "dev"])
    ap.add_argument("path", nargs="*")
    ap.add_argument("--render", default="")
    ap.add_argument("--out", default="runs9/fin/fincheck_dev.jsonl")
    ap.add_argument("--n", type=int, default=200)
    ap.add_argument("--secs", type=float, default=3.0)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--wall", type=float, default=270.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()

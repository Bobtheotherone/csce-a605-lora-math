"""p9.qp5: finite-collapse prover, version 5: the certified prover of p9.qp4 with TWEE as its equational engine.

Version 4 finds the finiteness facts (finite inverse rule, named inverses, conditional injectivity) and then has to
derive the collapse by its own completion, in Python.  A real prover with three Dedekind axioms proves 97 of the 103
ALPS-certified development laws in seconds (p9.fo5, 2026-12-01); the bottleneck is search speed, not the principles.

Here, per orientation:
  1. p9.qp4.discover + a short run of p9.qp4.ProverInj: every line it holds is CERTIFIED (law, def, chain, fir, inj,
     inv; the folded format of p9.qcheck).  If it already proves the law, done.
  2. Its active lines are written as unit equations (TPTP) with the goal  c1 = c2  and given to Twee 2.6.1 on the cloud
     VM (the workstation may not install it).  Twee only does equational reasoning from lines that are already
     certified, so nothing about finiteness is delegated.
  3. Twee's proof (lemmas and rewrite chains) is REBUILT as chain lines of the certificate: for every step the position
     and the substitution are recomputed here by matching against the cited line; the constants c1, c2 become two
     variables, so the last line is  x0 = x1.  Nothing Twee says is trusted: the finished certificate must pass
     p9.qcheck.replay and p9.qcheck.closure like any other, and then Lean (p9.qlean4).

  python -m p9.qp5 one "<law>"
  python -m p9.qp5 dev --out runs9/qprover/dev_v5.jsonl
  python -m p9.qp5 run --laws <file.json> --out <file.jsonl> [--secs 12] [--twee 60] [--keep]
  python -m p9.qp5 table --out <file.jsonl>
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.  Symbolic; no model weights.
"""
from __future__ import annotations

import argparse
import collections
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

from p9 import lean_remote as LR
from p9 import qp4
from p9 import qprover as Q
from p9 import satmod as S

LAB = Path(__file__).resolve().parents[1]
VERSION = "qprover-5"
sys.setrecursionlimit(20000)


class TweeError(Exception):
    pass


# ------------------------------------------------------------------------------------------------- text of terms
def tptp(t):
    if isinstance(t, int):
        return f"X{t}"
    f = "m" if t[0] == Q.MUL else t[0]
    return f + ("(" + ",".join(tptp(a) for a in t[1:]) + ")" if len(t) > 1 else "")


_TOK = re.compile(r"\s*([A-Za-z0-9_$]+|[(),])")


def parse_term(s, names, consts):
    """Twee's term text -> term; variables (capitalised) are numbered through `names`; `consts` maps constants to ints."""
    toks, pos = [], 0
    s = s.strip()
    while pos < len(s):
        m = _TOK.match(s, pos)
        if not m:
            raise TweeError(f"cannot read term text at {s[pos:pos + 30]!r}")
        toks.append(m.group(1))
        pos = m.end()
    i = [0]

    def term():
        tk = toks[i[0]]
        i[0] += 1
        if tk in "(),":
            raise TweeError("unexpected punctuation in a term")
        if i[0] < len(toks) and toks[i[0]] == "(":
            i[0] += 1
            args = [term()]
            while toks[i[0]] == ",":
                i[0] += 1
                args.append(term())
            if toks[i[0]] != ")":
                raise TweeError("missing )")
            i[0] += 1
            return (Q.MUL if tk == "m" else tk,) + tuple(args)
        if tk[0].isupper():
            if tk not in names:
                names[tk] = len(names) + len(consts)
            return names[tk]
        if tk in consts:
            return consts[tk]
        return (tk,)
    t = term()
    if i[0] != len(toks):
        raise TweeError("trailing text after a term")
    return t


def parse_proof(text):
    """Twee's proof section -> {'axioms': {n: name}, 'items': [{'kind', 'n', 'stmt', 'terms': [text], 'by': [(kind, n)]}]}"""
    k = text.find("Here is a proof")
    if k < 0:
        raise TweeError("no proof section")
    lines = text[k:].splitlines()[1:]
    axioms, items, cur, buf = {}, [], None, []

    def flush():
        if cur is not None and buf:
            cur["terms"].append(" ".join(x.strip() for x in buf))
        buf.clear()
    for ln in lines:
        if ln.startswith("RESULT"):
            break
        m = re.match(r"Axiom (\d+) \(([^)]*)\): (.*)$", ln)
        if m:
            flush()
            cur = None
            axioms[int(m.group(1))] = m.group(2)
            continue
        m = re.match(r"(Lemma|Goal) (\d+)(?: \([^)]*\))?: (.*)$", ln)
        if m:
            flush()
            cur = {"kind": m.group(1).lower(), "n": int(m.group(2)), "stmt": m.group(3).rstrip("."), "terms": [], "by": [], "in_proof": False}
            items.append(cur)
            continue
        if cur is None:
            continue
        if ln.strip() == "Proof:":
            cur["in_proof"] = True
            continue
        if not cur["in_proof"]:
            if ln.strip():
                cur["stmt"] = (cur["stmt"] + " " + ln.strip()).rstrip(".")
            continue
        m = re.match(r"=\s*\{ by (axiom|lemma) (\d+)", ln)
        if m:
            flush()
            cur["by"].append((m.group(1), int(m.group(2))))
        elif ln.strip():
            buf.append(ln)
    flush()
    return {"axioms": axioms, "items": items}


def rewrite_steps(A, B, L, R):
    """[(position, substitution)] turning A into B by rewriting instances of L into R (in order), or None."""
    if A == B:
        return []
    s = {}
    if S.match(L, A, s) and S.match(R, B, s):
        return [((), s)]
    if isinstance(A, int) or isinstance(B, int) or A[0] != B[0] or len(A) != len(B):
        return None
    out = []
    for i, (a, b) in enumerate(zip(A[1:], B[1:])):
        sub = rewrite_steps(a, b, L, R)
        if sub is None:
            return None
        out += [((i,) + p, s2) for p, s2 in sub]
    return out


# -------------------------------------------------------------------------------------------- Twee on the remote
def twee_remote(problem: str, secs: float) -> str:
    cmd = (f". ~/atp/env.sh; f=$(mktemp /tmp/qp5_XXXXXX.p); cat > $f; timeout {int(secs)} twee $f 2>&1; rm -f $f")
    r = subprocess.run(LR.ssh_base() + [LR.host(), cmd], input=problem, capture_output=True, text=True, timeout=secs + 60)
    return r.stdout


def build_certificate(p, final_rows, cited):
    """Folded certificate: the prover's lines needed by `cited`, then the rebuilt lines; the last one is the collapse."""
    rows = {}
    for i in sorted(cited):
        for row in p.folded(i)["eqs"]:
            rows[row["id"]] = row
    out = [rows[i] for i in sorted(rows)] + final_rows
    need_ids = {r["id"] for r in out}
    return {"eqs": out, "final": {"kind": "collapse", "id": final_rows[-1]["id"]}, "version": VERSION,
            "definitions": {sy: {"arity": k, "body": Q.show(b)} for sy, (k, b) in p.defs.items() if p.def_eq[sy] in need_ids},
            "inverses": {m["sym"]: Q.show(m["t"]) for m in p.maps if m["inj_id"] in need_ids}, "equational_engine": "Twee 2.6.1, rebuilt"}


def with_twee(p, secs):
    """Give the active lines of the prover p to Twee; return a folded certificate or raise TweeError."""
    act = [p.eqs[i] for i in p.active]
    if not act:
        raise TweeError("no active line")
    prob = "\n".join(f"cnf(e{e.id}, axiom, {tptp(e.l)} = {tptp(e.r)})." for e in act) + "\ncnf(goal, negated_conjecture, c1 != c2).\n"
    out = twee_remote(prob, secs)
    if "RESULT: Unsatisfiable" not in out and "RESULT: Theorem" not in out:
        m = re.search(r"RESULT: (\w+)", out)
        raise TweeError("twee: " + (m.group(1) if m else "no result (time)"))
    pf = parse_proof(out)
    line_of = {}                                           # ("axiom", n) / ("lemma", n) -> (id, l, r)
    for n, name in pf["axioms"].items():
        i = int(name[1:])
        line_of[("axiom", n)] = (i, p.eqs[i].l, p.eqs[i].r)
    next_id = p.counter + 1
    rows, cited = [], set()
    for it in pf["items"]:
        names = {}
        consts = {"c1": 0, "c2": 1} if it["kind"] == "goal" else {}
        if " = " not in it["stmt"]:
            raise TweeError("statement without =")
        ls, rs = it["stmt"].split(" = ", 1)
        l, r = parse_term(ls, names, consts), parse_term(rs, names, consts)
        terms = [parse_term(tx, names, consts) for tx in it["terms"]]
        if len(terms) != len(it["by"]) + 1:
            raise TweeError("proof with a different number of terms and steps")
        if not ((terms[0] == l and terms[-1] == r) or (terms[0] == r and terms[-1] == l)):
            raise TweeError("proof does not connect the two sides of its statement")
        if terms[0] != l:
            l, r = r, l
        steps = []
        for (kind, n), A, B in zip(it["by"], terms, terms[1:]):
            if (kind, n) not in line_of:
                raise TweeError(f"step cites unknown {kind} {n}")
            ref, L, R = line_of[(kind, n)]
            got, d = rewrite_steps(A, B, L, R), "f"
            if got is None:
                got, d = rewrite_steps(A, B, R, L), "b"
            if got is None:
                raise TweeError(f"cannot rebuild a step by {kind} {n}")
            if kind == "axiom":
                cited.add(ref)
            need = Q.tvars(L) | Q.tvars(R)
            for pos, sb in got:
                if not need <= set(sb):
                    raise TweeError("a step leaves a variable of the cited line unbound")
                steps.append([ref, d, list(pos), [[v, Q.to_json(u)] for v, u in sorted(sb.items())]])
        row = {"id": next_id, "l": Q.to_json(l), "r": Q.to_json(r), "just": {"rule": "chain", "start": Q.to_json(l), "steps": steps}}
        rows.append(row)
        if it["kind"] == "lemma":
            line_of[("lemma", it["n"])] = (next_id, l, r)
        next_id += 1
    if not rows or pf["items"][-1]["kind"] != "goal":
        raise TweeError("no goal proof")
    return build_certificate(p, rows, cited)


def prove(law, secs=12.0, twee=60.0, both=True, max_maps=6, **kw):
    """Try the law, then its mirror image.  On success the result carries 'folded' and 'via' (python | twee)."""
    from p8 import fintheory as F
    best = None
    for orient, L in (("law", law), ("dual", F.dual_law(law))) if both else (("law", law),):
        per = secs / (2 if both else 1)
        c0 = time.process_time()
        maps, stats = qp4.discover(L, max_maps, budget=per * 0.6)
        p = qp4.ProverInj(L, maps, secs=max(per - (time.process_time() - c0), 1.0), **kw)
        res = p.run()
        res.update(orientation=orient, maps=[Q.show(m["t"]) for m in maps], discovery=stats, via="python")
        if res["status"] == "PROVED":
            res["folded"] = p.folded(res["final"])
            return res
        try:
            fd = with_twee(p, twee)
            res.update(status="PROVED", folded=fd, via="twee")
            return res
        except TweeError as ex:
            res["twee"] = str(ex)[:120]
        except subprocess.TimeoutExpired:
            res["twee"] = "ssh timeout"
        if best is None:
            best = res
    return best


# ---------------------------------------------------------------------------------------------------- commands
_G = {}


def _task(it):
    from p8 import fintheory as F
    c0 = time.time()
    rec = {"id": it["id"], "law": it["law"], "set": it.get("set"), "expect": it.get("expect")}
    try:
        res = prove(F.parse(it["law"]), secs=_G["secs"], twee=_G["twee"])
    except MemoryError:
        rec.update(status="MEMORY")
        return rec
    rec.update({k: res[k] for k in ("status", "orientation", "active", "maps", "via", "twee") if k in res})
    if res["status"] == "PROVED":
        ck = qp4.checked(res, it["law"])
        fd = res["folded"]
        rec.update(ok=ck["ok"], checks={k: v for k, v in ck.items() if k not in ("ok", "info")}, lines=len(fd["eqs"]),
                   rules=dict(collections.Counter(e["just"]["rule"] for e in fd["eqs"])))
        if not ck["ok"]:
            rec["check_info"] = ck["info"]
        if _G.get("keep") and ck["ok"]:
            rec["folded"] = fd
    rec["wall"] = round(time.time() - c0, 1)
    return rec


def _run(a, items, head):
    from p9 import pool9
    _G.update(secs=a.secs, twee=a.twee, keep=a.keep)
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = Q.rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": Q.now(), **head, "n": len(items), "secs": a.secs, "twee": a.twee, "version": VERSION,
                                 "host": os.uname().nodename, "sha256": {f: Q.sha(LAB / f) for f in ("p9/qp5.py", "p9/qp4.py", "p9/qprover.py", "p9/qcheck.py")}}) + "\n")
    todo = [it for it in items if it["id"] not in done]
    print(f"{Q.now()} {len(items)} laws, {len(done)} done, {len(todo)} to do; {a.secs} s local, Twee {a.twee} s per orientation", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "law": item["law"], "set": item.get("set"), "expect": item.get("expect"),
                   "status": "KILLED" if res.get("killed") else "CRASHED", **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    dn, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.secs * 2 + 2 * a.twee + 90, on_result=on_result, mem_gb=a.mem_gb)
    fh.close()
    print(f"{Q.now()} this call: {dn} laws, {k} killed, {'wall limit' if st else 'complete'}", flush=True)
    cmd_table(a)


def cmd_dev(a):
    import random
    ds = json.loads((LAB / "runs8/swarm/A4/devsets.json").read_text())
    items = []
    for name, expect in (("NO_FINITE_MODEL", None), ("KNOWN_AUSTIN_10", None), ("HAS_FINITE_MODEL", "not proved")):
        rows = [{"id": f"{name}:{k}", "law": d["law"], "set": name, "expect": expect} for k, d in enumerate(ds["sets"][name])]
        if name == "HAS_FINITE_MODEL":
            random.Random(0).shuffle(rows)
            rows = rows[:a.n]
        items += rows
    _run(a, items, {"dev": True})


def cmd_run(a):
    laws = json.loads((LAB / a.laws).read_text())
    laws = laws["laws"] if isinstance(laws, dict) else laws
    _run(a, laws, {"laws_file": a.laws})


def cmd_table(a):
    rows = [r for r in Q.rj(LAB / a.out) if "id" in r]
    head = next((r for r in Q.rj(LAB / a.out) if r.get("header")), {})
    print(f"file {a.out}: laws {len(rows)} of {head.get('n')}; killed or crashed {sum(1 for r in rows if r.get('status') in ('KILLED', 'CRASHED'))}")
    by = collections.defaultdict(list)
    for r in rows:
        by[r.get("set") or "?"].append(r)
    for name, rs in sorted(by.items()):
        pr = [r for r in rs if r.get("status") == "PROVED"]
        ok = [r for r in pr if r.get("ok")]
        print(f"  {name[:56]:56} laws {len(rs):4d} | proved, both checkers accept {len(ok):4d} (by Twee's search {sum(1 for r in ok if r.get('via') == 'twee'):4d}, "
              f"with the injectivity rule {sum(1 for r in ok if (r.get('rules') or {}).get('inj')):4d}) | proved but a checker rejects {len(pr) - len(ok)} | "
              f"{dict(collections.Counter((r.get('twee') or r.get('status'))[:28] for r in rs if r.get('status') != 'PROVED'))}")
    al = [r for r in rows if r.get("expect")]
    if al:
        print(f"ALARM SET (a law with a nontrivial finite model proved to collapse): {sum(1 for r in al if r.get('status') == 'PROVED')} of {len(al)}")
    ids = sorted(r["id"] for r in rows if r.get("status") == "PROVED" and r.get("ok") and not r.get("expect"))
    if ids and len(ids) <= 120:
        print("ids proved:", " ".join(ids))


def cmd_one(a):
    from p8 import fintheory as F
    res = prove(F.parse(a.law_text[0]), secs=a.secs, twee=a.twee)
    print({k: v for k, v in res.items() if k not in ("folded", "stats")})
    if res["status"] == "PROVED":
        print("checkers:", qp4.checked(res, a.law_text[0]))
        print("rules:", dict(collections.Counter(e["just"]["rule"] for e in res["folded"]["eqs"])))


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.qp5")
    ap.add_argument("cmd", choices=["one", "dev", "run", "table"])
    ap.add_argument("law_text", nargs="*")
    ap.add_argument("--laws", default="")
    ap.add_argument("--out", default="runs9/qprover/dev_v5.jsonl")
    ap.add_argument("--secs", type=float, default=12.0)
    ap.add_argument("--twee", type=float, default=60.0)
    ap.add_argument("--n", type=int, default=150)
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--wall", type=float, default=270.0)
    ap.add_argument("--mem-gb", dest="mem_gb", type=float, default=3.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()

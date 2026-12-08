"""p9.finhint: instance hints for A4's prover of finite collapse, by unification of the law's own subterms.

BACKGROUND.  p8/fintheory.py (role A4, 2026-11-20) proves "every finite model of the law is trivial" by completion
plus the finite inverse rule T1: from an equation  b = f[c := g]  (b a variable, every occurrence of b inside copies
of the subterm g) conclude  g[b := f] = c  in every finite model.  T1 needs ALL occurrences of b to lie in copies of
ONE subterm.  A4's prover applies T1 to the equations it derives, and has a proposer channel that was never used:
    Prover(law, inst_hints=[{var: term}, ...])     T1 on the given substitution instances of the law.
Its only enumerated source of instances so far is variable identification (FIR-I), which "did not pay".

THIS MODULE.  A substitution that makes two different subterms containing x syntactically EQUAL creates exactly the
repetition T1 needs.  u_hints(law) = the most general unifiers of pairs of subterms of the right side that contain
x (x itself stays a variable), smallest instances first.  It is general machinery: nothing in it depends on a
particular law.  Soundness is untouched: a hint only adds an instance of the law (a chain-justified equation) and
its T1 facts, every one replayed by fintheory's independent checker.

  python -m p9.finhint dev   --out runs9/fin/hint_dev.jsonl   [--secs 6]     A4's development sets, with and without hints
  python -m p9.finhint run   --laws runs9/fin/open_models.json --out runs9/fin/hint_open.jsonl [--secs 20]
  python -m p9.finhint table --out ...
p8/fintheory.py is used unchanged (sha256 as frozen by A4).  Human-written machinery (rule A1): this module (Claude,
lab agent, 2026-11-30); the prover, its checker and the Lean export are A4's.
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

LAB = Path(__file__).resolve().parents[1]
FROZEN_SHA = "93543ca498b3b8a8b275e1ee65c78986786f347f77f8e3d8517e9930989872ea"
MAX_HINTS = 40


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


def u_hints(law, max_hints=MAX_HINTS):
    """Substitutions {var: term} of the law's variables that unify two different subterms of the right side, each
    containing the left-side variable x, with x mapped to a variable.  Sorted by the size of the instance."""
    from p8 import fintheory as F
    x, t = law
    if not F.is_var(x) or F.is_var(t):
        return []
    subs = []
    for p in F.positions(t):
        g = F.at(t, p)
        if g == t or F.is_var(g) or x not in F.tvars(g):
            continue
        subs.append((tuple(p), g))
    vs = sorted(F.tvars(t) | {x})
    out, seen = [], set()
    for i in range(len(subs)):
        for j in range(i + 1, len(subs)):
            (p1, g1), (p2, g2) = subs[i], subs[j]
            if g1 == g2:
                continue
            if p1 == p2[:len(p1)] or p2 == p1[:len(p2)]:
                continue                                    # nested: a term never unifies with a proper subterm
            mu = F.unify(g1, g2)
            if mu is None:
                continue
            sg = {v: F._walk_full(mu.get(v, v), mu) if v in mu else v for v in vs}
            if not F.is_var(sg[x]):
                continue
            if all(sg[v] == v for v in vs):
                continue
            inst = F.subst(t, sg)
            key = json.dumps(F.to_json(inst))
            if key in seen:
                continue
            seen.add(key)
            out.append((F.tsize(inst), {v: s for v, s in sg.items() if s != v}))
    out.sort(key=lambda z: z[0])
    return [sg for _, sg in out[:max_hints]]


def r_hints(law, n=30, seed=0):
    """The enumerable-by-sampling control of the hint channel beyond unifiers: n random substitutions.  One or two
    variables other than the left-side variable x get a random term with 2 or 3 leaves over the law's variables;
    with probability 1/3 x is renamed to another variable instead.  Seeded by the law's text, so a run repeats."""
    import random
    from p8 import fintheory as F
    x, t = law
    vs = sorted(F.tvars(t) | {x})
    rng = random.Random(f"rhints:{seed}:{F.show_eq(x, t)}")

    def term(k):
        if k == 1:
            return rng.choice(vs)
        a = rng.randint(1, k - 1)
        return (term(a), term(k - a))
    out, seen = [], set()
    tries = 0
    while len(out) < n and tries < 40 * n:
        tries += 1
        sg = {}
        others = [v for v in vs if v != x]
        if others and rng.random() < 1 / 3:
            sg[x] = rng.choice(others)
        for v in rng.sample(others, min(len(others), rng.choice((1, 1, 2)))) if others else []:
            sg[v] = term(rng.choice((2, 2, 3)))
        if not sg:
            continue
        key = json.dumps(sorted((k, F.to_json(v)) for k, v in sg.items()))
        if key in seen:
            continue
        seen.add(key)
        out.append(sg)
    return out


def e_hints(law, batch=0, nbatch=2):
    """The enumerated control between the unifiers and the random draws: EVERY substitution of one variable other
    than x by a term with two leaves over the law's variables (v := a*b), in a fixed order, split into nbatch
    batches so that one prover call is not swamped.  (O0133's proof needs w := y*y, which is one of these.)"""
    from p8 import fintheory as F
    x, t = law
    vs = sorted(F.tvars(t) | {x})
    out = []
    for v in vs:
        if v == x:
            continue
        for a in vs:
            for b in vs:
                out.append({v: (a, b)})
    return [h for k, h in enumerate(out) if k % nbatch == batch]


_G = {}


def _task(i):
    from p8 import fintheory as F
    it = _G["laws"][i]
    law = F.parse(it["law"])
    row = {"id": it["id"], "law": it["law"], "set": it.get("set"), "held_out": it.get("held_out")}
    for arm in _G["arms"]:
        c0 = time.process_time()
        kw = dict(_G["prover"])
        nh = 0
        res = None
        for orient, L in (("law", law), ("dual", F.dual_law(law))):
            if arm == "uhints":
                hints = u_hints(L)
            elif arm.startswith("ehints"):               # "ehints:<batch>/<nbatch>"
                b, n = (int(z) for z in arm.split(":")[1].split("/"))
                hints = u_hints(L) + e_hints(L, b, n)
            elif arm.startswith("rhints"):               # "rhints" or "rhints:<seed>"
                hints = u_hints(L) + r_hints(L, seed=int(arm.split(":")[1]) if ":" in arm else 0)
            else:
                hints = []
            nh += len(hints)
            r = F.Prover(L, secs=_G["secs"] / 2, inst_hints=hints, **kw).run()
            r["orientation"] = orient
            if r["status"] == "PROVED" or res is None:
                res = r
            if r["status"] == "PROVED":
                break
        rec = {"status": res["status"], "orientation": res["orientation"], "secs": res["secs"], "hints": nh,
               "fir": res.get("fir"), "active": res.get("active")}
        if res["status"] == "PROVED":
            der = res["derivation"]
            ok, why = F.check(der, it["law"], res["orientation"])
            rec.update(checked=bool(ok), check=str(why)[:160], n_eqs=len(der["eqs"]))
            if ok and _G.get("keep"):
                rec["derivation"] = der
        rec["cpu"] = round(time.process_time() - c0, 2)
        row[arm] = rec
    row["time"] = now()
    return row


def _run(a, laws, tag):
    from p9 import pool9
    if sha(LAB / "p8" / "fintheory.py") != FROZEN_SHA:
        raise SystemExit("p8/fintheory.py is not the file A4 froze on 2026-11-20")
    st = json.loads((LAB / "runs8" / "swarm" / "A4" / "target_settings.json").read_text(encoding="utf-8"))
    if a.config != "v1":                                 # another of A4's configurations (developed on development laws)
        from p8 import fintheory as F
        st = dict(st, config=a.config, prover=dict(F.CONFIGS[a.config]))
    _G.update(laws=laws, secs=a.secs, prover=dict(st["prover"]), arms=a.arms.split(","), keep=a.keep)
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "what": tag, "n": len(laws), "secs_per_law_and_arm": a.secs,
                                 "arms": a.arms, "config": st.get("config", "v1"), "prover": st["prover"], "max_hints": MAX_HINTS,
                                 "fintheory_sha256": FROZEN_SHA, "host": os.uname().nodename,
                                 "python": sys.version.split()[0],
                                 "sha256": {"p9/finhint.py": sha(LAB / "p9" / "finhint.py")}}) + "\n")
    todo = [i for i, l in enumerate(laws) if l["id"] not in done]
    print(f"{now()} {tag}: {len(laws)} laws, {len(done)} done, {len(todo)} to do; arms {a.arms}; {a.secs} CPU-s per law "
          f"and arm", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": laws[item]["id"], "law": laws[item]["law"], "set": laws[item].get("set"), **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    n_arms = len(_G["arms"])
    dn, k, stp = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.secs * 1.5 * n_arms + 40,
                           on_result=on_result)
    fh.close()
    print(f"{now()} this call: {dn} laws, {k} killed, {'wall limit' if stp else 'complete'}, {time.time() - t0:.1f} s")
    cmd_table(a)


def cmd_dev(a):
    ds = json.loads((LAB / "runs8" / "swarm" / "A4" / "devsets.json").read_text(encoding="utf-8"))
    laws = []
    for name in a.sets.split(","):
        for k, d in enumerate(ds["sets"][name]):
            laws.append({"id": f"{name}:{k}", "law": d["law"], "set": name, "held_out": d["held_out"]})
    if a.limit:
        import random
        random.Random(0).shuffle(laws)
        laws = laws[:a.limit]
    _run(a, laws, "A4 development sets " + a.sets)


def cmd_run(a):
    laws = json.loads((LAB / a.laws).read_text(encoding="utf-8"))["laws"]
    laws = [dict(l, set="open_all with a model") for l in laws]
    _run(a, laws, "ALPS-OPEN classes with a model: " + a.laws)


def cmd_table(a):
    rows = rj(LAB / a.out)
    head = rows[0] if rows and rows[0].get("header") else {}
    rows = [r for r in rows if "id" in r]
    arms = (head.get("arms") or "plain,uhints").split(",")
    print(f"file {a.out}: {head.get('what')}; started {head.get('time')}; laws {len(rows)} of {head.get('n')}; "
          f"{head.get('secs_per_law_and_arm')} CPU-s per law and arm; fintheory {str(head.get('fintheory_sha256'))[:12]}")
    sets = sorted({r.get("set") or "-" for r in rows})
    for s in sets:
        rs = [r for r in rows if (r.get("set") or "-") == s and all(arm in r for arm in arms)]
        line = f"[{s}] laws {len(rs)}"
        for arm in arms:
            st = collections.Counter(r[arm]["status"] for r in rs)
            pr = sum(1 for r in rs if r[arm]["status"] == "PROVED" and r[arm].get("checked"))
            line += f" | {arm}: proved+checked {pr}, " + ", ".join(f"{k} {v}" for k, v in sorted(st.items()) if k != "PROVED")
        print(line)
        if len(arms) == 2:
            a0, a1 = arms
            only1 = [r for r in rs if r[a1]["status"] == "PROVED" and r[a1].get("checked") and r[a0]["status"] != "PROVED"]
            only0 = [r for r in rs if r[a0]["status"] == "PROVED" and r[a0].get("checked") and r[a1]["status"] != "PROVED"]
            print(f"     proved only by {a1}: {len(only1)}; only by {a0}: {len(only0)}; hints per law (median) "
                  f"{sorted(r[a1].get('hints', 0) for r in rs)[len(rs) // 2] if rs else 0}")
            for r in only1[:12]:
                print(f"       {r['id']} {r['law']}  ({r[a1]['secs']} s, {r[a1].get('n_eqs')} equations)")
    print(f"killed or crashed: {sum(1 for r in rows if r.get('killed') or r.get('crashed'))}")


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.finhint")
    ap.add_argument("cmd", choices=["dev", "run", "table"])
    ap.add_argument("--out", required=True)
    ap.add_argument("--laws", default="runs9/fin/open_models.json")
    ap.add_argument("--sets", default="NO_FINITE_MODEL,KNOWN_AUSTIN_10")
    ap.add_argument("--arms", default="plain,uhints")
    ap.add_argument("--secs", type=float, default=6.0)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--keep", action="store_true", help="store the checked derivations")
    ap.add_argument("--config", default="v1", help="a configuration of p8.fintheory.CONFIGS")
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--wall", type=float, default=280.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()

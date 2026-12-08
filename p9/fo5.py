"""p9.fo5: finite collapse by FIRST-ORDER provers with sound finiteness axioms (Dedekind schemas), on the cloud VM.

"Every finite model of the law has one element" is not first-order, but each of these is, and each holds in every
FINITE magma M, for every term-defined map and every value of its parameters p:

  ded_is   a map  x -> t(x, p)  of M that is injective is surjective
  ded_si   a map  x -> t(x, p)  of M that is surjective is injective
  ded2_is  a map  (x, y) -> (s(x, y, p), t(x, y, p))  of M x M that is injective is surjective
  ded2_si  ... surjective is injective
  pair     if  (x, y) -> s(x, y, p)  is injective on M x M, then M has one element          (|M|^2 <= |M|)

ALPS's screening (its section 3.2) used ONE instance of ded_is, for one subterm of the law.  p9.qprover / p9.qp4 know
unary maps only and need Python-speed search.  Here a real prover (Vampire, E) gets a MENU of instances and finds by
itself which maps are injective, in any order and combination; pair maps make sense of laws with x in both root
factors, where no unary argument on the law applies.

A problem file = the law + one axiom set (a "tier") + the conjecture  forall a b, a = b.
  t0   the law alone (is it trivial outright?)
  t1   left and right multiplication, squaring
  t2   t1 + every map with at most three leaves in x and two parameters
  t3   t1 + the subterms of the law as maps of each of their variables
  t4   t3 + pair maps and pairing axioms from the product nodes of the law
  t5   t2 + t4
  w1   IDEMPOTENT POWERS for left and right multiplication and squaring;  w3  the same plus the law's subterm maps.
       In a finite magma with n elements, f^(n!) is idempotent for EVERY self-map f, with the same exponent N = n!.
       For a map x -> t(x, p) two new operations e(x, p) = t^N and q(x, p) = t^(2N-1) are introduced, with
         e e = e,  t e = e t,  t q = q t = e,  q e = e q = q;   t(x) = x implies e(x) = x;
         t injective implies e = identity;  t surjective implies e = identity   (so the Dedekind axioms follow);
         t t = t implies e = t;  t constant implies e = t;
         extensionality: two maps of the menu that are equal as functions (for some parameters) have equal e and q;
         absorption: u t = u implies u e = u, and t u = u implies e u = u, for maps u of the menu;
         commutation: u t = t u implies u e = e u.
       These say more than the Dedekind axioms: they speak about maps that are NOT injective (the eventual image),
       which is where a law with x in both root factors lives.
Soundness rests on the axioms being true in finite models, so the ALARM SET is essential: no law with a nontrivial
finite model may ever be proved.  (A finite model of the law satisfies every axiom; the prover then cannot refute.)

A proof found here is the PROVER'S WORD plus the list of axiom instances it used.  It becomes a certificate only
through p9.qp4 (restricted to the maps used) and Lean, or at least a second prover on the used axioms.

  python -m p9.fo5 gen  --laws <file.json> --name <run> [--tiers t1,t2,t3,t4,t5]
  python -m p9.fo5 run  --name <run> --secs 60 --jobs 16 [--prover vampire|eprover]      (on the VM, detached)
  python -m p9.fo5 status --name <run>
  python -m p9.fo5 pull --name <run>          -> runs9/fo5/<run>/results.jsonl and a table
  python -m p9.fo5 dev  --name dev1           (gen for the development sets with the alarm set)
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import argparse
import collections
import itertools
import json
import re
import subprocess
import sys
import time
from pathlib import Path

from p9 import lean_remote as LR
from p9 import satmod as S
from p9.injx import menu

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs9" / "fo5"
TIERS = ("t0", "t1", "t2", "t3", "t4", "t5", "w1", "w3", "sat")
REMOTE = "fo5_work"

RUNNER = r"""#!/bin/bash
# atp_run.sh <dir with .p files> <seconds> <parallel jobs> <prover>
. ~/atp/env.sh
D="$1"; T="$2"; J="$3"; P="$4"
one() {
  f="$1"; b=$(basename "$f" .p); o="$D/$b.$P.out"
  [ -s "$D/$b.$P.done" ] && return 0
  s=$(date +%s%N)
  if [ "$P" = vampire ]; then
    timeout $((T + 20)) vampire --mode casc --cores 1 -t ${T}s -p tptp "$f" > "$o" 2>&1
  elif [ "$P" = eprover ]; then
    timeout $((T + 20)) eprover --auto-schedule --cpu-limit=$T -s --proof-object "$f" > "$o" 2>&1
  elif [ "$P" = vsat ]; then      # is the problem satisfiable: finite model building and saturation strategies
    timeout $((T + 20)) vampire --mode portfolio --schedule casc_sat --cores 1 -t ${T}s "$f" > "$o" 2>&1
  elif [ "$P" = vfmb ]; then      # finite model building only, sizes 2, 3, ...
    timeout $((T + 20)) vampire -sa fmb -t ${T}s "$f" > "$o" 2>&1
  elif [ "$P" = twee ]; then      # unfailing completion; "CounterSatisfiable" = the completion finished without the goal
    timeout $T twee "$f" > "$o" 2>&1
  fi
  echo "$? $(( ($(date +%s%N) - s) / 1000000 ))" > "$D/$b.$P.done"
}
export -f one; export D T P
find "$D" -maxdepth 1 -name '*.p' | sort | xargs -P "$J" -I{} bash -c 'one "$@"' _ {}
echo "finished $(ls "$D"/*.$P.done 2>/dev/null | wc -l)"
"""


def rj(p):
    p = Path(p)
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()] if p.exists() else []


# ---------------------------------------------------------------------------------------------------- TPTP text
def pr(t, env):
    """Term (p9.satmod form) with variable v printed as env[v]."""
    if isinstance(t, int):
        return env[t]
    return "m(" + ",".join(pr(a, env) for a in t[1:]) + ")"


def _q(vs):
    return f"![{','.join(vs)}] : " if vs else ""


def unary_axioms(k, t):
    """The two Dedekind axioms for the map  x0 -> t  with parameters x1.. (variables of t numbered 0, 1, ..)."""
    ps = sorted(S.tvars(t) - {0})
    P = {p: f"P{p}" for p in ps}
    def T(x):
        return pr(t, {0: x, **P})
    inj = f"(![A,B] : ({T('A')} = {T('B')} => A = B))"
    sur = f"(![U] : ?[V] : {T('V')} = U)"
    q = _q(list(P.values()))
    return [f"fof(ded_is_{k}, axiom, {q}({inj} => {sur})).", f"fof(ded_si_{k}, axiom, {q}({sur} => {inj}))."]


def pair_axioms(k, s, t):
    """Dedekind axioms for the map (x0, x1) -> (s, t) of M x M (parameters x2..)."""
    ps = sorted((S.tvars(s) | S.tvars(t)) - {0, 1})
    P = {p: f"P{p}" for p in ps}
    def F(u, x, y):
        return pr(u, {0: x, 1: y, **P})
    inj = (f"(![A1,B1,A2,B2] : (({F(s, 'A1', 'B1')} = {F(s, 'A2', 'B2')} & {F(t, 'A1', 'B1')} = {F(t, 'A2', 'B2')}) "
           f"=> (A1 = A2 & B1 = B2)))")
    sur = f"(![U,W] : ?[A,B] : ({F(s, 'A', 'B')} = U & {F(t, 'A', 'B')} = W))"
    q = _q(list(P.values()))
    return [f"fof(ded2_is_{k}, axiom, {q}({inj} => {sur})).", f"fof(ded2_si_{k}, axiom, {q}({sur} => {inj}))."]


def pairing_axiom(k, s):
    """If (x0, x1) -> s is injective on M x M, then M has one element."""
    ps = sorted(S.tvars(s) - {0, 1})
    P = {p: f"P{p}" for p in ps}
    def F(x, y):
        return pr(s, {0: x, 1: y, **P})
    inj = f"(![A1,B1,A2,B2] : ({F('A1', 'B1')} = {F('A2', 'B2')} => (A1 = A2 & B1 = B2)))"
    return [f"fof(pair_{k}, axiom, {_q(list(P.values()))}({inj} => (![A,B] : A = B)))."]


def omega_axioms(maps):
    """Idempotent-power axioms for the unary maps `maps` (terms over 0 = x and parameters 1..): TPTP lines and names."""
    out, names = [], {}
    info = []
    for k, t in enumerate(maps):
        ps = sorted(S.tvars(t) - {0})
        P = [f"P{p}" for p in ps]
        env = {p: f"P{p}" for p in ps}

        def T(x, env=env, t=t):
            return pr(t, {0: x, **env})

        def E(x, P=P, k=k):
            return f"e{k}(" + ",".join([x] + P) + ")"

        def Qm(x, P=P, k=k):
            return f"q{k}(" + ",".join([x] + P) + ")"
        q = _q(P)
        qx = _q(P + ["X"])
        ax = [("idem", f"{qx}{E(E('X'))} = {E('X')}"),
              ("comm", f"{qx}{T(E('X'))} = {E(T('X'))}"),
              ("tq", f"{qx}{T(Qm('X'))} = {E('X')}"),
              ("qt", f"{qx}{Qm(T('X'))} = {E('X')}"),
              ("qe", f"{qx}{Qm(E('X'))} = {Qm('X')}"),
              ("eq", f"{qx}{E(Qm('X'))} = {Qm('X')}"),
              ("fix", f"{qx}({T('X')} = X => {E('X')} = X)"),
              ("inj", f"{q}((![A,B] : ({T('A')} = {T('B')} => A = B)) => (![X] : {E('X')} = X))"),
              ("sur", f"{q}((![U] : ?[V] : {T('V')} = U) => (![X] : {E('X')} = X))"),
              ("tt", f"{q}((![X] : {T(T('X'))} = {T('X')}) => (![X] : {E('X')} = {T('X')}))"),
              ("const", f"{q}((![A,B] : {T('A')} = {T('B')}) => (![X] : {E('X')} = {T('X')}))")]
        for nm, body in ax:
            out.append(f"fof(om_{nm}_{k}, axiom, {body}).")
            names[f"om_{nm}_{k}"] = f"idempotent power of x -> {S.show(t)} ({nm})"
        info.append((k, t, ps))
    for k, t, ps in info:                                  # pairs of maps: extensionality, absorption, commutation
        for l, u, qs in info:
            Pk = {p: f"P{p}" for p in ps}
            Ql = {p: f"Q{p}" for p in qs}
            allq = _q(list(Pk.values()) + list(Ql.values()))

            def Tk(x):
                return pr(t, {0: x, **Pk})

            def Ul(x):
                return pr(u, {0: x, **Ql})

            def Ek(x):
                return f"e{k}(" + ",".join([x] + list(Pk.values())) + ")"

            def El(x):
                return f"e{l}(" + ",".join([x] + list(Ql.values())) + ")"

            def Qk(x):
                return f"q{k}(" + ",".join([x] + list(Pk.values())) + ")"

            def Ql_(x):
                return f"q{l}(" + ",".join([x] + list(Ql.values())) + ")"
            if (k, l) != (l, k) or ps:                     # the same map with other parameters is a case too
                if k <= l:
                    out.append(f"fof(om_ext_{k}_{l}, axiom, {allq}((![X] : {Tk('X')} = {Ul('X')}) => (![X] : ({Ek('X')} = {El('X')} & {Qk('X')} = {Ql_('X')}))))."
                               .replace(allq + "((", allq + "((", 1))
                    names[f"om_ext_{k}_{l}"] = f"equal maps have equal idempotent powers: {S.show(t)} / {S.show(u)}"
            out.append(f"fof(om_absr_{k}_{l}, axiom, {allq}((![X] : {Ul(Tk('X'))} = {Ul('X')}) => (![X] : {Ul(Ek('X'))} = {Ul('X')}))).")
            out.append(f"fof(om_absl_{k}_{l}, axiom, {allq}((![X] : {Tk(Ul('X'))} = {Ul('X')}) => (![X] : {Ek(Ul('X'))} = {Ul('X')}))).")
            names[f"om_absr_{k}_{l}"] = names[f"om_absl_{k}_{l}"] = f"absorption: {S.show(u)} and the idempotent power of {S.show(t)}"
            if k < l or (k == l and ps):
                out.append(f"fof(om_cmt_{k}_{l}, axiom, {allq}((![X] : {Ul(Tk('X'))} = {Tk(Ul('X'))}) => (![X] : {Ul(Ek('X'))} = {Ek(Ul('X'))}))).")
                names[f"om_cmt_{k}_{l}"] = f"commutation: {S.show(u)} and the idempotent power of {S.show(t)}"
    return out, names


# ---------------------------------------------------------------------------------------------------- the menus
def _ren(u, first):
    """u with the variables `first` renamed 0, 1, .. in that order and the others after them."""
    ren = {v: i for i, v in enumerate(first)}
    for w in sorted(S.tvars(u) - set(first)):
        ren[w] = len(ren)
    return S.subst(u, ren)


def menus(t):
    """{'basic', 'generic', 'own', 'pairs', 'pairing'}: lists of maps, deduplicated; t is the law's right side."""
    basic = [("*", 0, 1), ("*", 1, 0), ("*", 0, 0)]
    generic = [u for u, _ in menu(0, 3) if u not in basic]
    own, seen = [], set(basic)
    nodes = [u for p, u in S.positions(t) if not isinstance(u, int)]
    for u in nodes:
        if u == t:
            continue                                   # the whole right side as a map of x is the identity
        for v in sorted(S.tvars(u)):
            k = _ren(u, [v])
            if k not in seen:
                seen.add(k)
                own.append(k)
    pairs, pseen = [], set()
    pairing, qseen = [], set()
    for u in nodes:
        a, b = u[1], u[2]
        for v, w in itertools.permutations(sorted(S.tvars(u)), 2):
            if v > w:
                continue                               # an unordered pair of variables is enough
            ks = (_ren2(a, b, v, w))
            if ks not in pseen and not (isinstance(ks[0], int) and isinstance(ks[1], int)):
                pseen.add(ks)
                pairs.append(ks)
            kq = _ren(u, [v, w])
            if kq not in qseen:
                qseen.add(kq)
                pairing.append(kq)
    return {"basic": basic, "generic": generic, "own": own, "pairs": pairs, "pairing": pairing}


def _ren2(a, b, v, w):
    ren = {v: 0, w: 1}
    for z in sorted((S.tvars(a) | S.tvars(b)) - {v, w}):
        ren[z] = len(ren)
    return S.subst(a, ren), S.subst(b, ren)


def problem(law, tier):
    """(TPTP text, {axiom name: description}) for the law (x, magma term) and the tier."""
    x, t = law[0], S.from_magma(law[1])
    vs = sorted(S.tvars(t) | {x})
    env = {v: f"X{v}" for v in vs}
    lines = [f"fof(law, axiom, ![{','.join(env[v] for v in vs)}] : {env[x]} = {pr(t, env)})."]
    names = {}
    if tier == "sat":                                  # the law with two distinct elements: any model, finite or not
        return "\n".join(lines + ["fof(two, axiom, ?[A,B] : A != B)."]) + "\n", names
    M = menus(t)
    un = []
    if tier in ("t1", "t2", "t3", "t4", "t5"):
        un += M["basic"]
    if tier in ("t2", "t5"):
        un += M["generic"]
    if tier in ("t3", "t4", "t5"):
        un += [u for u in M["own"] if u not in un]
    for k, u in enumerate(un):
        lines += unary_axioms(k, u)
        names[f"ded_is_{k}"] = names[f"ded_si_{k}"] = "x -> " + S.show(u)
    if tier in ("w1", "w3"):
        wm = list(M["basic"]) + ([u for u in M["own"] if u not in M["basic"]] if tier == "w3" else [])
        ax, nm = omega_axioms(wm)
        lines += ax
        names.update(nm)
    if tier in ("t4", "t5"):
        for k, (s, u) in enumerate(M["pairs"]):
            lines += pair_axioms(k, s, u)
            names[f"ded2_is_{k}"] = names[f"ded2_si_{k}"] = f"(x, y) -> ({S.show(s)}, {S.show(u)})"
        for k, s in enumerate(M["pairing"]):
            lines += pairing_axiom(k, s)
            names[f"pair_{k}"] = f"(x, y) -> {S.show(s)} injective on pairs"
    lines.append("fof(goal, conjecture, ![A,B] : A = B).")
    return "\n".join(lines) + "\n", names


# ---------------------------------------------------------------------------------------------------- commands
def cmd_gen(a, items=None):
    from protected.phase5.terms5 import parse_law
    if items is None:
        laws = json.loads((LAB / a.laws).read_text())
        items = laws["laws"] if isinstance(laws, dict) else laws
    d = OUT / a.name
    (d / "p").mkdir(parents=True, exist_ok=True)
    idx = []
    for it in items:
        law = parse_law(it["law"])
        for tier in a.tiers.split(","):
            txt, names = problem(law, tier)
            fid = f"{str(it['id']).replace(':', '_')}__{tier}"
            (d / "p" / f"{fid}.p").write_text(txt)
            idx.append({"file": fid, "id": it["id"], "law": it["law"], "set": it.get("set"), "expect": it.get("expect"), "tier": tier,
                        "axioms": len(names), "names": names})
    (d / "index.json").write_text(json.dumps(idx))
    print(f"{a.name}: {len(items)} laws x {len(a.tiers.split(','))} tiers = {len(idx)} problems; axioms per tier "
          f"{dict(sorted(collections.Counter((r['tier'], r['axioms']) for r in idx[:len(a.tiers.split(','))]).items()))}")


def cmd_dev(a):
    import random
    ds = json.loads((LAB / "runs8/swarm/A4/devsets.json").read_text())
    items = []
    for name, expect, n in (("NO_FINITE_MODEL", None, 10 ** 6), ("KNOWN_AUSTIN_10", None, 10 ** 6), ("HAS_FINITE_MODEL", "not proved", a.n)):
        rows = [{"id": f"{name}:{k}", "law": dd["law"], "set": name, "expect": expect} for k, dd in enumerate(ds["sets"][name])]
        if len(rows) > n:
            random.Random(0).shuffle(rows)
            rows = rows[:n]
        items += rows
    cmd_gen(a, items)


def cmd_run(a):
    d = OUT / a.name
    files = sorted((d / "p").glob("*.p"))
    LR.ssh(f"mkdir -p ~/{REMOTE}/{a.name}", check=True)
    p = subprocess.run(LR.ssh_base() + [LR.host(), f"cat > ~/{REMOTE}/atp_run.sh && chmod +x ~/{REMOTE}/atp_run.sh"], input=RUNNER, text=True,
                       capture_output=True, timeout=60)
    r = LR.tar_push(files, f"{REMOTE}/{a.name}")
    print(f"pushed {len(files)} problems, exit {r.returncode} {r.stderr.strip()[-200:]}")
    c = (f"cd ~/{REMOTE} && (nohup ./atp_run.sh {a.name} {int(a.secs)} {int(a.jobs)} {a.prover} > {a.name}.{a.prover}.log 2>&1 < /dev/null &)")
    LR.ssh(c, check=True, timeout=60)
    print(f"started {a.prover}: {a.jobs} jobs, {int(a.secs)} s each")


def cmd_status(a):
    r = LR.ssh(f"cd ~/{REMOTE}/{a.name} && echo problems $(ls *.p | wc -l) done $(ls *.{a.prover}.done 2>/dev/null | wc -l) "
               f"theorem $(grep -l 'SZS status Theorem' *.{a.prover}.out 2>/dev/null | wc -l); uptime | sed 's/.*load/load/'")
    print(r.stdout.strip().replace("\n", " | "))


def parse_out(txt, prover):
    m = re.search(r"SZS status (\w+)", txt) or re.search(r"RESULT: (\w+)", txt)
    status = m.group(1) if m else ("Timeout" if ("Time limit" in txt or "time limit" in txt or not txt.strip()) else "Unknown")
    if status == "Satisfiable":
        status = "Satisfiable:finite" if ("Finite Model Found" in txt or "FiniteModel" in txt) else "Satisfiable:saturation"
    used = sorted(set(re.findall(r"file\([^,]*,\s*'?([A-Za-z0-9_]+)'?\)", txt))) if status == "Theorem" else []
    return status, used


def cmd_pull(a):
    d = OUT / a.name
    loc = d / f"out_{a.prover}"
    loc.mkdir(parents=True, exist_ok=True)
    prod = subprocess.Popen(LR.ssh_base() + [LR.host(), f"cd ~/{REMOTE}/{a.name} && tar cf - --exclude='*.p' ."], stdout=subprocess.PIPE)
    subprocess.run(["tar", "xf", "-", "-C", str(loc)], stdin=prod.stdout, capture_output=True, timeout=1800)
    prod.wait()
    idx = json.loads((d / "index.json").read_text())
    rows = []
    for it in idx:
        o = loc / f"{it['file']}.{a.prover}.out"
        dn = loc / f"{it['file']}.{a.prover}.done"
        if not dn.exists():
            continue
        txt = o.read_text(errors="replace") if o.exists() else ""
        status, used = parse_out(txt, a.prover)
        code, ms = dn.read_text().split()
        rows.append({k: it[k] for k in ("file", "id", "law", "set", "expect", "tier", "axioms")} |
                    {"prover": a.prover, "status": status, "seconds": round(int(ms) / 1000, 1),
                     "used": [u for u in used if u not in ("law", "goal")], "used_maps": sorted({it["names"][u] for u in used if u in it["names"]})})
    (d / f"results_{a.prover}.jsonl").write_text("\n".join(json.dumps(r) for r in rows) + "\n")
    table(rows)


def table(rows):
    by = collections.defaultdict(lambda: collections.defaultdict(list))
    for r in rows:
        by[r.get("set") or "?"][r["id"]].append(r)
    tiers = sorted({r["tier"] for r in rows})
    for name, laws in sorted(by.items()):
        proved = {i for i, rs in laws.items() if any(r["status"] == "Theorem" for r in rs)}
        sat = {i: sorted({r["status"] for r in rs if r["status"].startswith("Satisfiable")}) for i, rs in laws.items()}
        if any(sat.values()):
            print(f"  {name[:46]:46} satisfiable: {dict((i, v) for i, v in sat.items() if v)}")
        per = {t: sum(1 for rs in laws.values() if any(r["tier"] == t and r["status"] == "Theorem" for r in rs)) for t in tiers}
        st = collections.Counter(r["status"] for rs in laws.values() for r in rs)
        print(f"  {name[:46]:46} laws {len(laws):4d} | proved by some tier {len(proved):4d} | per tier {per} | statuses {dict(st)}")
    al = {r["id"] for r in rows if r.get("expect")}
    bad = sorted({r["id"] for r in rows if r.get("expect") and r["status"] == "Theorem"})
    if al:
        print(f"ALARM SET (a law with a nontrivial finite model proved to collapse): {len(bad)} of {len(al)}  {bad[:8]}")


def cmd_table(a):
    table(rj(OUT / a.name / f"results_{a.prover}.jsonl"))


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.fo5")
    ap.add_argument("cmd", choices=["gen", "dev", "run", "status", "pull", "table"])
    ap.add_argument("--laws", default="")
    ap.add_argument("--name", required=True)
    ap.add_argument("--tiers", default="t1,t2,t3,t4,t5")
    ap.add_argument("--secs", type=float, default=60.0)
    ap.add_argument("--jobs", type=int, default=12)
    ap.add_argument("--prover", default="vampire")
    ap.add_argument("--n", type=int, default=150)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()

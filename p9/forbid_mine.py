"""p9/forbid_mine.py (2026-12-03 07:3x): mine FORBIDDEN CONFIGURATIONS of a law with Prover9 (pyprover9's bundled
binary, disclosed in the report).

A configuration is a ground equation t1(a,b) = t2(a,b) between small terms in two constants a, b.  If
    law  +  { t1(a,b) = t2(a,b) }   |-   x = y        (Prover9 proof; the goal x = y is denied as c1 != c2)
then in EVERY nontrivial model of the law, for ALL elements a, b (equal or not), t1(a,b) != t2(a,b).  Such a lemma
is sound for every model search, finite or not.  p9.gen1sat --forbid FILE turns each PROVED line into the clause
family  "for all (a, b) and v: not (t1 = v and t2 = v)"  (value literals forward-defined, used only negatively).
Known instances: no idempotent (a*a = a), no left fixed point (a*b = b), no right fixed point (a*b = a) for E23357.

Candidates: all pairs of terms over {a, b} with s1 + s2 <= SMAX multiplications (each side <= SIDE), not both
leaves, canonical under t1 <-> t2 and the renaming a <-> b.
Output: one JSON line per candidate {"law", "t1", "t2", "s1", "s2", "status", "secs"}; only status PROVED is a lemma.
Provenance: Prover9 result, agent-derived (rule A1); not Lean.

  python -m p9.forbid_mine LAWNAME OUT.jsonl SECS WORKERS [SMAX] [SIDE]
"""
import json
import os
import resource
import subprocess
import sys
import tempfile
import time

P9 = ("/home/<user>/Documents/LoRA_project/LoRA/venv/lib/python3.14/site-packages/pyprover9/executables/"
      "prover9-linux-elf-64")
SCR = "/tmp/claude-1001/-home-<user>-Documents/35cffed7-2294-4883-996c-bef7da20816e/scratchpad"
LAWS = {"E23357": "x = ((y*x)*y)*(x*(y*z))", "E23653": "x = ((z*y)*x)*(y*(x*y))",
        "E23337": "x = ((y*x)*x)*(z*(x*z))", "E17260": "x = (y*x)*(z*(x*(z*z)))",
        "E9663": "x = y*((z*y)*(x*(x*y)))", "E20911": "x = (y*y)*(((z*x)*x)*z)",
        "CTRL-E4": "x = y*(y*x)"}
CODES = {0: "PROVED", 1: "FATAL", 2: "SOS_EMPTY", 3: "MAX_MEGS", 4: "TIMEOUT", 5: "MAX_GIVEN", 6: "MAX_KEPT"}


def terms(k):
    """all terms with exactly k multiplications over the leaves a, b (nested tuples ('*', l, r))"""
    if k == 0:
        return ["a", "b"]
    out = []
    for i in range(k):
        for l in terms(i):
            for r in terms(k - 1 - i):
                out.append(("*", l, r))
    return out


def show(t):
    return t if isinstance(t, str) else "(" + show(t[1]) + "*" + show(t[2]) + ")"


def swap(t):
    if isinstance(t, str):
        return {"a": "b", "b": "a"}[t]
    return ("*", swap(t[1]), swap(t[2]))


def size(t):
    return 0 if isinstance(t, str) else 1 + size(t[1]) + size(t[2])


def candidates(smax, side):
    pool = [t for k in range(side + 1) for t in terms(k)]
    seen = set()
    out = []
    for i, t1 in enumerate(pool):
        for t2 in pool[i + 1:]:
            if isinstance(t1, str) and isinstance(t2, str):
                continue
            if size(t1) + size(t2) > smax:
                continue
            s1, s2 = show(t1), show(t2)
            w1, w2 = show(swap(t1)), show(swap(t2))
            key = min(tuple(sorted((s1, s2))), tuple(sorted((w1, w2))))
            if key in seen:
                continue
            seen.add(key)
            out.append((t1, t2))
    return out


def leaves(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, str):
        acc.add(t)
    else:
        leaves(t[1], acc)
        leaves(t[2], acc)
    return acc


def realizable(t1, t2):
    """t = v with v a leaf NOT occurring in t only defines v: always realizable, never a lemma (07:2x root cause 1)"""
    for u, w in ((t1, t2), (t2, t1)):
        if isinstance(w, str) and w not in leaves(u):
            return True
    return False


def match(p, t, sig):
    if isinstance(p, str):
        if p in sig:
            return sig[p] == t
        sig[p] = t
        return True
    return not isinstance(t, str) and match(p[1], t[1], sig) and match(p[2], t[2], sig)


def instance_of(t1, t2, proved):
    """(t1, t2) is a substitution instance of a proved configuration: its clause family is already implied
    (07:2x root cause 2: a*(anything) = a is an instance of a*b = a)"""
    for (p1, p2) in proved:
        for u, w in ((t1, t2), (t2, t1)):
            sig = {}
            if match(p1, u, sig) and match(p2, w, sig):
                return (p1, p2)
    return None


def p9text(law, t1, t2, secs):
    return "\n".join([f"assign(max_seconds, {secs}).", "assign(max_megs, 1200).", "formulas(assumptions).",
                      law.replace("*", " * ") + ".", f"{show(t1)} = {show(t2)}.".replace("*", " * "),
                      "end_of_list.", "formulas(goals).", "x = y.", "end_of_list."]) + "\n"


def run1(item):
    lawname, t1, t2, secs = item
    d = tempfile.mkdtemp(dir=SCR)
    fin, fout = os.path.join(d, "in"), os.path.join(d, "out")
    open(fin, "w").write(p9text(LAWS[lawname], t1, t2, secs))
    t0 = time.time()

    def lim():
        os.nice(19)
        resource.setrlimit(resource.RLIMIT_AS, (2 * 1024 ** 3, 2 * 1024 ** 3))
        import ctypes
        ctypes.CDLL("libc.so.6").prctl(1, 9)              # PR_SET_PDEATHSIG: die with the driver (07:2x orphans)
    with open(fout, "w") as fo:
        try:
            rc = subprocess.call([P9, "-f", fin], stdout=fo, stderr=subprocess.STDOUT, preexec_fn=lim,
                                 timeout=secs + 30)
        except subprocess.TimeoutExpired:
            rc = 4
    st = CODES.get(rc, f"rc{rc}")
    rec = {"law": lawname, "t1": show(t1), "t2": show(t2), "s1": size(t1), "s2": size(t2), "status": st,
           "secs": round(time.time() - t0, 2)}
    if st == "SOS_EMPTY":
        rec["dir"] = d                                   # keep: auto limits may have deleted clauses (not a model)
    else:
        os.remove(fin)
        os.remove(fout)
        os.rmdir(d)
    return rec


def parse_show(u):
    """inverse of show() for the miner's own strings"""
    u = u.replace(" ", "")

    def term(i):
        if u[i] == "(":
            a, i = term(i + 1)
            assert u[i] == "*"
            b, i = term(i + 1)
            assert u[i] == ")"
            return ("*", a, b), i + 1
        return u[i], i + 1
    t, k = term(0)
    assert k == len(u)
    return t


def main():
    lawname, out, secs, W = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    smax = int(sys.argv[5]) if len(sys.argv) > 5 else 4
    side = int(sys.argv[6]) if len(sys.argv) > 6 else 3
    cands = candidates(smax, side)
    done, proved = set(), []
    if os.path.exists(out):
        for r in map(json.loads, open(out)):
            if r["law"] == lawname:
                done.add((r["t1"], r["t2"]))
                if r["status"] == "PROVED":
                    proved.append((parse_show(r["t1"]), parse_show(r["t2"])))
    # levels: total size, then MORE distinct leaves first (a*b = a before its instance a*a = a)
    levels = {}
    nreal = 0
    for (t1, t2) in cands:
        if realizable(t1, t2):
            nreal += 1
            continue
        key = (size(t1) + size(t2), -len(leaves(t1) | leaves(t2)))
        levels.setdefault(key, []).append((t1, t2))
    print(f"# forbid_mine {lawname}: {len(cands)} candidates (smax {smax}, side {side}); {nreal} realizable skipped; "
          f"{len(done)} done before; {secs} s, {W} workers", flush=True)
    from multiprocessing.pool import ThreadPool
    cnt = {}
    nskip = 0
    t0 = time.time()
    with ThreadPool(W) as pool, open(out, "a") as f:
        for key in sorted(levels):
            items = []
            for (t1, t2) in levels[key]:
                if (show(t1), show(t2)) in done:
                    continue
                if instance_of(t1, t2, proved):
                    nskip += 1
                    continue
                items.append((lawname, t1, t2, secs))
            for r in pool.imap_unordered(run1, items):
                f.write(json.dumps(r) + "\n")
                f.flush()
                cnt[r["status"]] = cnt.get(r["status"], 0) + 1
                if r["status"] == "PROVED":
                    proved.append((parse_show(r["t1"]), parse_show(r["t2"])))
                if r["status"] in ("SOS_EMPTY", "FATAL"):
                    print(r["status"], json.dumps(r), flush=True)
            print(f"  level {key}: {len(items)} run, total {cnt}, instances skipped {nskip} ({time.time() - t0:.0f} s)",
                  flush=True)
    print(f"# done {lawname} {cnt}, instances skipped {nskip} ({time.time() - t0:.0f} s)", flush=True)


if __name__ == "__main__":
    main()

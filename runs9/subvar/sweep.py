"""runs9/subvar/sweep.py (2026-12-03 ~01:05): nontrivial models of the four laws open in every record
(E9663, E36487, E23357, E23653: no infinite model anywhere) from a SUBVARIETY THAT COMPLETES.

For a target law T and an extra identity E', run Knuth-Bendix completion (p9.satmod.KB: KBO, all weights 1, new symbols
for equations whose sides have private variables) on the theory {T, E'}.  If it SATURATES with no equation discarded,
the final rules form a convergent system; p9.satmod.verify recomputes termination (every rule KBO-decreasing), every
critical pair (joinable) and the law's two sides (one normal form).  The normal forms of ground terms over generators
c1, c2, ... then form a magma with more than one element that satisfies T: an (infinite) nontrivial model of T.
Any E' is allowed: E' only selects a subvariety; the model satisfies T because the rules prove T.
p9.satmod (2026-12-01) tried anti-instances of a law (more general laws), never conjunctions {T, E'}.

  python runs9/subvar/sweep.py OUT.jsonl MAX_ORDER MAX_VARS SECS WORKERS [targets...]
Controls (in the same run): E17260's law completes alone (positive; it must saturate with many E'), x = (y*x)*z is
trivial (negative; a verified saturation there would be a bug).
Human-written machinery (rule A1): Claude, lab agent.  Symbolic; no model weights."""
import json, os, resource, sys, time
LAB = "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab"
sys.path.insert(0, LAB)
from p9 import satmod as S
from protected.phase5.terms5 import parse_law, mirror as mmirror, canon as mcanon
from protected.phase5.enum5 import equations

LAWS = {"E9663": "x = y*((z*y)*(x*(x*y)))", "E36487": "x = (((y*x)*x)*(y*z))*y",
        "E23357": "x = ((y*x)*y)*(x*(y*z))", "E23653": "x = ((y*z)*x)*(z*(x*z))",
        "CTRL+E17260": "x = (y*x)*(z*(x*(z*z)))", "CTRL-trivial": "x = (y*x)*z"}
_G = {}


def eprimes(max_order, max_vars):
    out, seen = [], set()
    for key, law in equations(max_order, max_vars):
        for L in (law, (mmirror(law[0]), mmirror(law[1]))):
            c = mcanon(*L)
            if c in seen:
                continue
            seen.add(c)
            out.append(c)
    return out


def show(t):
    if isinstance(t, int):
        return "xyzwuv"[t]
    a, b = t
    return f"{show(a) if isinstance(a, int) else '(' + show(a) + ')'}*{show(b) if isinstance(b, int) else '(' + show(b) + ')'}"


def task(it):
    name, ei = it
    law_text = LAWS[name]
    x, t = parse_law(law_text)
    el, er = _G["E"][ei]
    c0 = time.process_time()
    kb = S.KB([(S.from_magma(t), S.from_magma(x)), (S.from_magma(el), S.from_magma(er))], secs=_G["secs"])
    st = kb.run()
    rec = {"target": name, "e": ei, "eprime": f"{show(el)} = {show(er)}", "status": st, "rules": len(kb.rules),
           "nsym": kb.nsym, "cpu": round(time.process_time() - c0, 2)}
    if st == "SATURATED":
        cert = S.make_cert(law_text, "law", "subvariety", [(x, t), (el, er)], kb)
        ok, why = S.verify(cert, (x, t))
        rec["verified"] = ok
        rec["check"] = why
        rec["cert"] = cert
    return rec


def init(E, secs):
    lim = int(2.5 * 1024 ** 3)
    resource.setrlimit(resource.RLIMIT_AS, (lim, lim))
    os.nice(19)
    _G.update(E=E, secs=secs)


if __name__ == "__main__":
    out, mo, mv, secs, W = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
    targets = sys.argv[6:] or list(LAWS)
    E = eprimes(mo, mv)
    done = set()
    if os.path.exists(out):
        for l in open(out):
            r = json.loads(l)
            done.add((r["target"], r["e"]))
    items = [(n, i) for n in targets for i in range(len(E)) if (n, i) not in done]
    print(f"{len(E)} extra identities, {len(items)} tasks, {W} workers, {secs} s each", flush=True)
    from multiprocessing import get_context
    t0 = time.time()
    cnt = {}
    with get_context("fork").Pool(W, initializer=init, initargs=(E, secs)) as pool, open(out, "a") as f:
        for r in pool.imap_unordered(task, items, chunksize=4):
            f.write(json.dumps(r) + "\n"); f.flush()
            k = (r["target"], r["status"] + ("+V" if r.get("verified") else ""))
            cnt[k] = cnt.get(k, 0) + 1
            if r.get("verified") and not r["target"].startswith("CTRL"):
                print("VERIFIED SATURATION", r["target"], r["eprime"], r["check"], flush=True)
    for k in sorted(cnt):
        print(k, cnt[k])
    print(f"done in {time.time() - t0:.0f} s", flush=True)

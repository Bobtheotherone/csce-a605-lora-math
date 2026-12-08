"""runs9/subfin/filter_per.py: Prover9 collapse filter (goal x = y) for PERIODICITY identities f^k(x) = f^j(x),
f in {s: x*x, q: x*(x*x), p: (x*x)*x}, 0 <= j < k <= 6 (j = 0 means = x).  Survivors -> subvariety ladders."""
import json, os, subprocess, sys, tempfile
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from filter import LAWS, P9, p9term


def it(f, k, v="x"):
    t = v
    for _ in range(k):
        t = {"s": f"({t})*({t})", "q": f"({t})*(({t})*({t}))", "p": f"(({t})*({t}))*({t})"}[f]
    return t


def task(item):
    name, f, k, j, secs = item
    ep = f"{it(f, k)} = {it(f, j)}"
    inp = (f"assign(max_seconds, {secs}).\nassign(max_megs, 2000).\nclear(print_given).\nformulas(assumptions).\n"
           f"{p9term(LAWS[name])}.\n{p9term(ep)}.\nend_of_list.\nformulas(goals).\nx = y.\nend_of_list.\n")
    with tempfile.NamedTemporaryFile("w", suffix=".in", delete=False, dir="/tmp/claude-1001") as fh:
        fh.write(inp)
        fn = fh.name
    try:
        r = subprocess.run(["nice", "-n", "19", P9, "-f", fn], capture_output=True, text=True, timeout=secs + 30)
        out = r.stdout
    except subprocess.TimeoutExpired:
        out = ""
    finally:
        os.unlink(fn)
    st = "PROVED" if "THEOREM PROVED" in out else ("SOS_EMPTY" if "sos_empty" in out else "OPEN")
    return {"law": name, "f": f, "k": k, "j": j, "eprime": ep, "status": st}


if __name__ == "__main__":
    secs = int(sys.argv[1])
    items = [(nm, f, k, j, secs) for nm in LAWS for f in "sqp" for k in range(1, 7) for j in range(0, k)]
    with Pool(int(sys.argv[2])) as pool, open(sys.argv[3], "w") as out:
        for rec in pool.imap_unordered(task, items):
            out.write(json.dumps(rec) + "\n")
            out.flush()

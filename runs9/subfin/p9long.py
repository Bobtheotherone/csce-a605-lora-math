"""runs9/subfin/p9long.py: longer Prover9 collapse checks (goal x = y) for subvariety candidates {T, E'}.
  python p9long.py SECS WORKERS OUT 'LAW|EPRIME' ...    (LAW a key of filter.LAWS)"""
import json, os, subprocess, sys, tempfile
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from filter import LAWS, P9, p9term


def task(item):
    name, ep, secs = item
    inp = (f"assign(max_seconds, {secs}).\nassign(max_megs, 4000).\nclear(print_given).\nformulas(assumptions).\n"
           f"{p9term(LAWS[name])}.\n{p9term(ep)}.\nend_of_list.\nformulas(goals).\nx = y.\nend_of_list.\n")
    with tempfile.NamedTemporaryFile("w", suffix=".in", delete=False, dir="/tmp/claude-1001") as fh:
        fh.write(inp)
        fn = fh.name
    try:
        r = subprocess.run(["nice", "-n", "19", P9, "-f", fn], capture_output=True, text=True, timeout=secs + 60)
        out = r.stdout
    except subprocess.TimeoutExpired:
        out = ""
    finally:
        os.unlink(fn)
    st = "PROVED" if "THEOREM PROVED" in out else ("SOS_EMPTY" if "sos_empty" in out else "OPEN")
    plen = None
    for line in out.splitlines():
        if line.startswith("% Length of proof is"):
            plen = int(line.split()[-1].rstrip("."))
    return {"law": name, "eprime": ep, "status": st, "secs": secs, "proof_len": plen}


if __name__ == "__main__":
    secs, W, outp = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    items = [(a.split("|")[0], a.split("|")[1], secs) for a in sys.argv[4:]]
    with Pool(W) as pool, open(outp, "a") as out:
        for rec in pool.imap_unordered(task, items):
            out.write(json.dumps(rec) + "\n")
            out.flush()
            print(json.dumps(rec), flush=True)

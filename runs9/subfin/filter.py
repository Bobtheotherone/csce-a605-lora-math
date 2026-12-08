"""runs9/subfin/filter.py (2026-12-03): which extra identities E' (order <= 3, <= 3 variables, both chiralities) leave
{T, E'} NOT provably trivial (Prover9, 3 s, goal x = y)?  Survivors are subvarieties in which finite models of the
finite-side laws are searched with gen1sat --extra (SAT may reach larger n there).  Agent-derived."""
import json, os, subprocess, sys, tempfile
from multiprocessing import Pool
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/subvar")
import sweep as SW
P9 = "/home/<user>/Documents/LoRA_project/LoRA/venv/lib/python3.14/site-packages/pyprover9/executables/prover9-linux-elf-64"
LAWS = {"E23337": "x = ((y*x)*x)*(z*(x*z))", "E17260": "x = (y*x)*(z*(x*(z*z)))",
        "E23357": "x = ((y*x)*y)*(x*(y*z))", "E20911": "x = (y*y)*(((z*x)*x)*z)"}


def p9term(s):
    return s.replace("*", " * ")


def task(it):
    name, ep = it
    inp = (f"assign(max_seconds, 3).\nassign(max_megs, 1500).\nclear(print_given).\nformulas(assumptions).\n"
           f"{p9term(LAWS[name])}.\n{p9term(ep)}.\nend_of_list.\nformulas(goals).\nx = y.\nend_of_list.\n")
    with tempfile.NamedTemporaryFile("w", suffix=".in", delete=False, dir="/tmp/claude-1001") as f:
        f.write(inp)
        fn = f.name
    try:
        r = subprocess.run(["nice", "-n", "19", P9, "-f", fn], capture_output=True, text=True, timeout=30)
        out = r.stdout
    except subprocess.TimeoutExpired:
        out = ""
    finally:
        os.unlink(fn)
    st = "PROVED" if "THEOREM PROVED" in out else ("SOS_EMPTY" if "sos_empty" in out else "OPEN")
    return {"law": name, "eprime": ep, "status": st}


if __name__ == "__main__":
    E = SW.eprimes(int(sys.argv[1]), int(sys.argv[2]))
    eps = [SW.show(a) + " = " + SW.show(b) for a, b in E]
    items = [(nm, ep) for nm in LAWS for ep in eps]
    with Pool(int(sys.argv[3])) as pool, open(sys.argv[4], "w") as out:
        for rec in pool.imap_unordered(task, items):
            out.write(json.dumps(rec) + "\n")
            out.flush()

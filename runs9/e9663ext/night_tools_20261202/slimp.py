"""slimp.py SRCDIR OUTDIR RESULTS_FILE MODE: slim variants of the OPEN problems of a round (agent-derived, 2026-12-02 ~11:40).
Keeps definitions, structural and creation-time invariants, the step relations (l2_sr_* without time transfer), all
time-free invariants i_st_*, and the conjecture; drops historical lemmas (i_hist_*), L1-decode (i_dchar*), time
definitions (d_*T*) and time-transfer relations (l2_sr_*T*).  MODE SL: no members; SLM: with the members l1_*.
A slim proof is a proof from a subset of the original axioms, so it is valid for the original problem."""
import os, re, sys
src, out, res, mode = sys.argv[1:5]
os.makedirs(out, exist_ok=True)
openp = [l.split()[0] for l in open(res) if "SZS status" in l and "Theorem" not in l and l.startswith("h_")]
KEEP_D = {"d_rt", "d_up", "d_rtp", "d_fv", "d_code", "d_yy", "d_p1", "d_rtw", "d_fvw", "d_l2", "d_p2", "d_bth2",
          "d_old2", "d_lt2", "d_rt2", "d_up2", "d_rtp2", "d_fv2", "d_code2", "d_ct2"}
def keep(nm, role):
    if role == "conjecture": return True
    if nm.startswith("d_"): return nm in KEEP_D
    if nm.startswith(("i_hist_", "i_dchar")): return False
    if nm.startswith("l2_sr_") and re.search(r"T(w|o)$", nm): return False
    if nm.startswith("l1_"): return mode == "SLM"
    return True
idx = []
for p in openp:
    lines = open(os.path.join(src, p + ".p")).read().splitlines()
    kept = []
    for l in lines:
        m = re.match(r"fof\(([A-Za-z0-9_]+),\s*([a-z]+),", l)
        if m and not keep(m.group(1), m.group(2)):
            continue
        kept.append(l)
    nm = p + "__" + mode
    open(os.path.join(out, nm + ".p"), "w").write("\n".join(kept) + "\n")
    idx.append(nm)
open(os.path.join(out, "index.txt"), "a").write("\n".join(idx) + "\n")
print(mode, len(idx), "slim problems; e.g. axioms kept:", sum(1 for l in kept if l.startswith("fof(")))

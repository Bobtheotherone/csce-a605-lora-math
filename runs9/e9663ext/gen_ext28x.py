"""Round g28x: REDUCED-BASE problems built from the pre-image classification (2026-12-02 ~13:40; agent-derived).

Diagnosis (NOTEBOOK 13:30): the Q-cases of round g28q failed at 60 s on the 250-axiom base (0 of 24), although their
pre-images are Lq-instances; d_st_M3T_0__gQ on 23 formulas (step model, definitions, Lq) was proved in 0.9 s. The
large base drowns the prover on conjectures with 15-30 variables.
Change: each case gets exactly the axioms that exclude its pre-images, as computed by classify2.py
(scratchpad g9663): the smallest subsuming known invariant per pre-image, or the post-step creation-time lemmas for
age-pruned cases, or the case's own invariant for "now" cases. A proof on a subset of the base is a proof on the base;
the axiom list of each problem is exactly its citation list for the ledger.
Every problem contains:
  CORE   l2_sr_p2g, d_rt, d_up, d_rtp, d_fv, d_yy, s_new, s_undef, i_dom, i_fun
  HINTS  lem_n2_w, lem_rl_w, lem_x_w, lem_p2old          (proved in round g28h from the full base)
  the case's axioms from the classification (+ d_code if an axiom uses code)
  python3 gen_ext28x.py CLASS_TSV OUTDIR AXFILE... -- CASEDIR...
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path

TAG = "% E9663 GA round g28x (reduced base from the pre-image classification)"
CORE = ["l2_sr_p2g", "d_rt", "d_up", "d_rtp", "d_fv", "d_yy", "s_new", "s_undef", "i_dom", "i_fun"]
HINTS = ["lem_n2_w", "lem_rl_w", "lem_x_w", "lem_p2old"]


def main():
    args = sys.argv[1:]
    cut = args.index("--")
    tsv, out, axfiles, casedirs = Path(args[0]), Path(args[1]), args[2:cut], [Path(d) for d in args[cut + 1:]]
    ax = {}
    for f in axfiles:
        for line in Path(f).read_text().splitlines():
            m = re.match(r"^fof\((\w+), axiom, ", line)
            if m and m.group(1) not in ax:
                ax[m.group(1)] = line.strip() + "\n"
    out.mkdir(exist_ok=True)
    idx, missing = [], set()
    rows = [r.split("\t") for r in tsv.read_text().splitlines()[1:]]
    for r in rows:
        nm, nopen, names = r[0], int(r[2]), [x for x in r[3].split(",") if x]
        if nopen or not names or names == ["SELF"]:
            continue
        src = next((d / f"{nm}.p" for d in casedirs if (d / f"{nm}.p").exists()), None)
        m = re.search(r"(fof\(\w+, conjecture, .*\)\.)\s*$", src.read_text(), re.S)
        want = CORE + HINTS + [n for n in names if n not in HINTS]
        if any("code(" in ax.get(n, "") for n in want):
            want.append("d_code")
        miss = [n for n in want if n not in ax]
        if miss:
            missing.update(miss)
            continue
        body = "".join(ax[n] for n in dict.fromkeys(want))
        (out / f"{nm}.p").write_text(f"{TAG}: {nm}; cites {','.join(names)}\n{body}{m.group(1)}\n")
        idx.append(nm)
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print(f"g28x: {len(idx)} problems; missing axioms: {sorted(missing)}")


if __name__ == "__main__":
    main()

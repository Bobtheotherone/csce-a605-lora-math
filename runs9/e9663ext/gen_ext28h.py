"""Round g28h: the SEARCH failures of round g28d, rerun with the missing lemmas made explicit (2026-12-02 ~13:15;
agent-derived).

classify_open.py (scratchpad g9663) found 70 of the 831 open g28d cases whose exact pre-images are all excluded by
known facts:
  58  pruned by ct_noage_rl AFTER the step (the new element never has both Z*w and w*Z);
   5  pure pre-state instances ("now" cases: no variable is w);
   7  subsumed by RR, Xfv or FV2.
The prover had to re-derive the post-step creation-time facts for w from the M7/M2 members inside every case. Here
they are separate lemmas, each proved once from the full base:
  lem_n2_w  ![S,P,F]: ~(p2(w,S,P) & p2(w,P,F) & S != w & P != w & F != w)          (ct_noage2 at w)
  lem_rl_w  ![Z,V,P]: ~(p2(Z,w,V) & p2(w,Z,P) & Z != w & V != w & P != w)          (ct_noage_rl at w)
  lem_x_w   ![Z,V,P]: ~(p2(Z,w,V) & p2(w,V,P) & Z != w & V != w & P != w)          (ct_noage_x at w)
  lem_p2old ![X,Y,Z]: ((X != w & Y != w & Z != w) => (p2(X,Y,Z) <=> p(X,Y,Z)))     (no new product without w)
  lem_rtpmono ![S,C]: (rtp(S,C) => rtp2(S,C))                                       (the state only grows)
The cases include base.ax (round g28r: g28d base + RR, Xfv) and hints.ax (the five lemmas as axioms).
A case proof is valid once the five lemma problems are proved.
  python3 gen_ext28h.py G28D_DIR G28R_DIR OUTDIR CASES_FILE
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path

TAG = "% E9663 GA round g28h (g28d search failures with explicit post-step lemmas)"
LEMMAS = {
    "lem_n2_w": "![S,P,F]: ~(p2(w,S,P) & p2(w,P,F) & S != w & P != w & F != w)",
    "lem_rl_w": "![Z,V,P]: ~(p2(Z,w,V) & p2(w,Z,P) & Z != w & V != w & P != w)",
    "lem_x_w": "![Z,V,P]: ~(p2(Z,w,V) & p2(w,V,P) & Z != w & V != w & P != w)",
    "lem_p2old": "![X,Y,Z]: ((X != w & Y != w & Z != w) => (p2(X,Y,Z) <=> p(X,Y,Z)))",
    "lem_rtpmono": "![S,C]: (rtp(S,C) => rtp2(S,C))",
}


def main():
    d28, d28r, out, cases = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4]).read_text().split()
    out.mkdir(exist_ok=True)
    (out / "base.ax").write_text((d28r / "base.ax").read_text())
    (out / "hints.ax").write_text("".join(f"fof({n}, axiom, {f}).\n" for n, f in LEMMAS.items()))
    idx = []
    for n, f in LEMMAS.items():
        (out / f"{n}.p").write_text(f"{TAG}: lemma {n}\ninclude('base.ax').\nfof({n}, conjecture, {f}).\n")
        idx.append(n)
    for nm in cases:
        txt = (d28 / f"{nm}.p").read_text()
        m = re.search(r"(fof\(\w+, conjecture, .*\)\.)\s*$", txt, re.S)
        (out / f"{nm}.p").write_text(f"{TAG}: {nm}\ninclude('base.ax').\ninclude('hints.ax').\n{m.group(1)}\n")
        idx.append(nm)
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print(f"g28h: {len(LEMMAS)} lemmas + {len(cases)} cases")


if __name__ == "__main__":
    main()

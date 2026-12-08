"""E9663 extension lemma, round g8: g5 invariants + pp_samex/pp_sameq (round g7) + CREATION-TIME invariants.
ct = creation order (a strict total order on the elements of S; element ids in p9.greedy9663 are creation order).
Simulation (2026-12-02, 1,100 random orders + mixed order, 2.5M decodes): every birth is newer than its parents; every
non-birth s*t = v has s != t and is either
  L1 (s older than t): v older than t                 (decoded when t was born: level 1 of t's step), or
  L2 (t older than s): v older than s and v*s = x, v*x = q, x*q = t for some x, q (level 2 of s's step, the E2 shape).
Outputs g8/q_<lemma>.p (layer-1 lemmas from the g8 invariants) and g8/c_<inv>.p (preservation of the new invariants,
axioms = g8 invariants + layer-1 + layer-2 lemmas).
  python3 gen_ext8.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext5 as g5  # noqa: E402
import gen_ext7 as g7  # noqa: E402

OLD8 = dict(g.OLD, ct="ct"); NEW8 = dict(g.NEW, ct="ct2")
CT = {
    "ct_irr": "![X]: ~{ct}(X,X)",
    "ct_tr": "![X,Y,Z]: (({ct}(X,Y) & {ct}(Y,Z)) => {ct}(X,Z))",
    "ct_tot": "![X,Y]: (({old}(X) & {old}(Y)) => (X = Y | {ct}(X,Y) | {ct}(Y,X)))",
    "ct_dom": "![X,Y]: ({ct}(X,Y) => ({old}(X) & {old}(Y)))",
    "ct_bth": "![X,Y,Z]: ({bth}(X,Y,Z) => ({ct}(X,Z) & {ct}(Y,Z)))",
    "ct_ss": "![S,V]: ~({p}(S,S,V) & ~{bth}(S,S,V))",
    "ct_l1": "![S,T,V]: (({p}(S,T,V) & ~{bth}(S,T,V) & {ct}(S,T)) => {ct}(V,T))",
    "ct_l2": "![S,T,V]: (({p}(S,T,V) & ~{bth}(S,T,V) & {ct}(T,S)) => ({ct}(V,S) & ?[X,Q]: ({p}(V,S,X) & {p}(V,X,Q) & {p}(X,Q,T))))",
}
D_CT2 = "fof(d_ct2, axiom, ![X,Y]: (ct2(X,Y) <=> (ct(X,Y) | (old(X) & Y = w)))).\n"


def base8(with_lemmas):
    b = g.build(g.INV) + D_CT2
    b += "% ---- creation-time invariants of S (round g8)\n" + "".join(f"fof(i_{k}, axiom, {v.format(**OLD8)}).\n" for k, v in CT.items())
    b += "% ---- pending-pair invariants of S (round g7)\n" + "".join(f"fof(i_{k}, axiom, {v}).\n" for k, v in g7.pp7(g.OLD).items())
    if with_lemmas:
        b += "% ---- layer-1 lemmas\n" + g5.ax(g5.L1, "l1") + "% ---- layer-2 lemmas\n" + g5.ax(g5.L2, "l2")
    return b


def main():
    out = HERE / "g8"; out.mkdir(exist_ok=True)
    b0, b1 = base8(False), base8(True)
    todo = [k for k in g5.L1 if k not in ("lx_fww", "lm_M5", "lm_M1", "lm_ubirth", "lm_uyy")]
    for k in todo:
        (out / f"q_{k}.p").write_text(f"% E9663 GA round g8: step lemma {k} from g8 invariants\n" + b0 + f"fof({k}, conjecture, {g5.L1[k]}).\n")
    conj = {k: v.format(**NEW8) for k, v in CT.items()}
    conj.update(g7.pp7(g.NEW))
    for k, f in conj.items():
        (out / f"c_{k}.p").write_text(f"% E9663 GA round g8: is {k} preserved?\n" + b1 + f"fof(c_{k}, conjecture, {f}).\n")
    print("g8:", len(todo), "lemma problems,", len(conj), "preservation problems")


if __name__ == "__main__":
    main()

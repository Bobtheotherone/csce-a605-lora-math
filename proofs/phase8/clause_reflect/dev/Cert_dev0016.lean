import ClauseReflect
open ClauseReflect

/-!
# dev0016: a clause model, kernel-checked by reflection (swarm role B2)
Law as stored: x = (((y*x)*z)*w)*(x*(w*(w*w)))
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) & S(h2,w,h3) => C(h3,<x,<w,<w,w>>>,x)
Provenance: runs8/clause/rows_clause.json[16] (id dev0016, kind archive)
Credit: the program was proposed by the machinery named in the provenance (Trace-Tree single-clause mask
construction, arXiv 2609.05690, when kind = mask); this file only replays it in the Lean kernel.
Criterion: bprem0 (ClauseReflect.check with cfg = { br := true, prem := true, depth := 0, steps := 64, carry := false }).
-/

namespace Cert_dev0016

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 4)), ((.var 4), (.var 2), (.var 5)), ((.var 5), (.var 3), (.var 6))], head := ((.var 6), (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 3)) (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))))
def m0 : MTm := (.opq (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.var 3))
def m1 : MTm := (.free (.var 0) (.free (.var 3) (.free (.var 3) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2)))), (.var (.opq (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 3))))]

def cfg : Cfg := { br := true, prem := true, depth := 0, steps := 64, carry := false }

theorem cert : check 1000000 cfg P 0 t m0 m1 0 τ = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y x) z) w) (f x (f w (f w w))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0016

#print axioms Cert_dev0016.model

import ClauseReflect
open ClauseReflect

/-!
# dev0038: a clause model, kernel-checked by reflection (swarm role B2)
Law as stored: x = (y*y)*((z*(x*x))*z)
Program (stored text, orientation law): => C(<y,y>,<<z,<x,x>>,z>,x)
Provenance: runs8/clause/rows_clause.json[38] (id dev0038, kind archive)
Credit: the program was proposed by the machinery named in the provenance (Trace-Tree single-clause mask
construction, arXiv 2609.05690, when kind = mask); this file only replays it in the Lean kernel.
Criterion: NO-OVERLAP (ClauseReflect.check, br = false).
-/

namespace Cert_dev0038

def P : Program := [{ prem := [], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 2) (.free (.var 0) (.var 0))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2))]

theorem cert : check 1000000 false P 0 t m0 m1 0 τ = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f z (f x x)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0038

#print axioms Cert_dev0038.model

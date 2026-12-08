import ClauseReflect
open ClauseReflect

/-!
# dev0008: a clause model, kernel-checked by reflection (swarm role B2)
Law as stored: x = ((((y*((y*z)*y))*z)*x)*x)*z
Program (stored text, orientation law): S(y,z,h1) & S(<y,<h1,y>>,z,h2) => C(<<h2,x>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[8] (id dev0008, kind archive)
Credit: the program was proposed by the machinery named in the provenance (Trace-Tree single-clause mask
construction, arXiv 2609.05690, when kind = mask); this file only replays it in the Lean kernel.
Criterion: bprem1 (ClauseReflect.check with cfg = { br := true, prem := true, depth := 1, steps := 64, carry := false }).
-/

namespace Cert_dev0008

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.node (.var 1) (.node (.var 3) (.var 1))), (.var 2), (.var 4))], head := ((.node (.node (.var 4) (.var 0)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))) (.var 2)) (.var 0)) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.opq (.free (.var 1) (.free (.opq (.var 1) (.var 2)) (.var 1))) (.var 2)) (.var 0)) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))) (.var 2))))]

def cfg : Cfg := { br := true, prem := true, depth := 1, steps := 64, carry := false }

theorem cert : check 1000000 cfg P 0 t m0 m1 0 τ = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f (f y z) y)) z) x) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0008

#print axioms Cert_dev0008.model

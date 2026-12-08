import ClauseReflect
open ClauseReflect

/-!
# dev0009: a clause model, kernel-checked by reflection (swarm role B2)
Law as stored: x = (y*(((z*z)*(y*(x*y)))*x))*y
Program (stored text, orientation law): S(x,y,h1) & S(y,h1,h2) & S(<z,z>,h2,h3) => C(<y,<h3,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[9] (id dev0009, kind archive)
Credit: the program was proposed by the machinery named in the provenance (Trace-Tree single-clause mask
construction, arXiv 2609.05690, when kind = mask); this file only replays it in the Lean kernel.
Criterion: bprem0 (ClauseReflect.check with cfg = { br := true, prem := true, depth := 0, steps := 64, carry := false }).
-/

namespace Cert_dev0009

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.node (.var 2) (.var 2)), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 2)) (.node (.var 1) (.node (.var 0) (.var 1)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.free (.var 2) (.var 2)) (.opq (.var 1) (.opq (.var 0) (.var 1)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.node (.var 2) (.var 2)) (.node (.var 1) (.node (.var 0) (.var 1))))))]

def cfg : Cfg := { br := true, prem := true, depth := 0, steps := 64, carry := false }

theorem cert : check 1000000 cfg P 0 t m0 m1 0 τ = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z z) (f y (f x y))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0009

#print axioms Cert_dev0009.model

import ClauseReflect
open ClauseReflect

/-!
# dev0007: a clause model, kernel-checked by reflection (swarm role B2)
Law as stored: x = (y*(((z*(x*z))*(z*y))*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(z,h1,h2) & S(z,y,h3) => C(<y,<<h2,h3>,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[7] (id dev0007, kind archive)
Credit: the program was proposed by the machinery named in the provenance (Trace-Tree single-clause mask
construction, arXiv 2609.05690, when kind = mask); this file only replays it in the Lean kernel.
Criterion: branch (ClauseReflect.check with cfg = { br := true, prem := false, depth := 0, steps := 0, carry := false }).
-/

namespace Cert_dev0007

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 2), (.var 1), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 4) (.var 5)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.node (.var 2) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 2) (.opq (.var 0) (.var 2))) (.opq (.var 2) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 2) (.var 1))))]

def cfg : Cfg := { br := true, prem := false, depth := 0, steps := 0, carry := false }

theorem cert : check 1000000 cfg P 0 t m0 m1 0 τ = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z (f x z)) (f z y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0007

#print axioms Cert_dev0007.model

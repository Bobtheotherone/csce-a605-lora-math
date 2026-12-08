import ClauseReflect
open ClauseReflect

/-!
# dev0000: a clause model, kernel-checked by reflection (swarm role B2)
Law as stored: x = y*(x*(x*(y*((z*(y*z))*z))))
Program (stored text, orientation law): S(y,z,h1) & S(<z,h1>,z,h2) => C(y,<x,<x,<y,h2>>>,x)
Provenance: runs8/clause/rows_clause.json[0] (id dev0000, kind archive)
Credit: the program was proposed by the machinery named in the provenance (Trace-Tree single-clause mask
construction, arXiv 2609.05690, when kind = mask); this file only replays it in the Lean kernel.
Criterion: branch (ClauseReflect.check with cfg = { br := true, prem := false, depth := 0, steps := 0, carry := false }).
-/

namespace Cert_dev0000

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.node (.var 2) (.var 3)), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.node (.var 1) (.var 2))) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.opq (.free (.var 2) (.opq (.var 1) (.var 2))) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 2) (.node (.var 1) (.var 2))) (.var 2))))]

def cfg : Cfg := { br := true, prem := false, depth := 0, steps := 0, carry := false }

theorem cert : check 1000000 cfg P 0 t m0 m1 0 τ = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f (f z (f y z)) z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0000

#print axioms Cert_dev0000.model

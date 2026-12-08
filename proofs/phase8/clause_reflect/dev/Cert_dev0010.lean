import ClauseReflect
open ClauseReflect

/-!
# dev0010: a clause model, kernel-checked by reflection (swarm role B2)
Law as stored: x = y*(x*((x*z)*(y*(z*(x*z)))))
Program (stored text, orientation law): S(x,z,h1) & S(x,z,h2) => C(y,<x,<h1,<y,<z,h2>>>>,x)
Provenance: runs8/clause/rows_clause.json[10] (id dev0010, kind archive)
Credit: the program was proposed by the machinery named in the provenance (Trace-Tree single-clause mask
construction, arXiv 2609.05690, when kind = mask); this file only replays it in the Lean kernel.
Criterion: bprem0 (ClauseReflect.check with cfg = { br := true, prem := true, depth := 0, steps := 64, carry := false }).
-/

namespace Cert_dev0010

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 3) (.node (.var 1) (.node (.var 2) (.var 4))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 2)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 0) (.var 2)) (.free (.var 1) (.free (.var 2) (.opq (.var 0) (.var 2))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]

def cfg : Cfg := { br := true, prem := true, depth := 0, steps := 64, carry := false }

theorem cert : check 1000000 cfg P 0 t m0 m1 0 τ = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f x z) (f y (f z (f x z))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0010

#print axioms Cert_dev0010.model

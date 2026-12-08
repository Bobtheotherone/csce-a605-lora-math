import ClauseReflect
open ClauseReflect

/-!
# dev0012: a clause model, kernel-checked by reflection (swarm role B2)
Law as stored: x = (y*(((z*x)*x)*y))*((x*x)*y)
Program (stored text, orientation law): S(z,x,h1) & S(h1,x,h2) => C(<y,<h2,y>>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[12] (id dev0012, kind archive)
Credit: the program was proposed by the machinery named in the provenance (Trace-Tree single-clause mask
construction, arXiv 2609.05690, when kind = mask); this file only replays it in the Lean kernel.
Criterion: bprem1 (ClauseReflect.check with cfg = { br := true, prem := true, depth := 1, steps := 64, carry := false }).
-/

namespace Cert_dev0012

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.node (.var 1) (.node (.var 4) (.var 1))), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 0)) (.var 0)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.opq (.var 2) (.var 0)) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 0))))]

def cfg : Cfg := { br := true, prem := true, depth := 1, steps := 64, carry := false }

theorem cert : check 1000000 cfg P 0 t m0 m1 0 τ = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z x) x) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0012

#print axioms Cert_dev0012.model

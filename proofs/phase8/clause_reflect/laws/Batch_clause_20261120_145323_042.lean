import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145323_042
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H3343
Law as stored: x = ((y*y)*((x*((x*z)*w))*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(h1,w,h2) & S(x,h2,h3) => C(<<y,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3344 (id H3343, kind mask)
-/
namespace Cert_H3343

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 0), (.var 5), (.var 6))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.var 3))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.opq (.opq (.var 0) (.var 2)) (.var 3))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.var 3)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 7], .clashSub [0, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .split 2 [false], .clashSub [0, 2, 5, 7], .clashSub [0, 2, 4, 7, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 3, 4, 5, 6, 7, 8, 10, 11, 13], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 13], .clashSub [0, 2, 3, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y y) (f (f x (f (f x z) w)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3343

/-!
## H3345
Law as stored: x = y*((x*((x*z)*((y*x)*(x*x))))*y)
Program (stored text, orientation law): S(x,z,h1) & S(y,x,h2) => C(y,<<x,<h1,<h2,<x,x>>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3346 (id H3345, kind mask)
-/
namespace Cert_H3345

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 3) (.node (.var 4) (.node (.var 0) (.var 0))))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.node (.node (.var 1) (.var 0)) (.node (.var 0) (.var 0))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 0) (.var 2)) (.free (.opq (.var 1) (.var 0)) (.free (.var 0) (.var 0))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 1, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [0, 1, 2, 7, 8], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 1, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [0, 1, 2, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f x z) (f (f y x) (f x x)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3345

/-!
## H3350
Law as stored: x = ((y*(y*z))*(((x*y)*x)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(x,y,h3) => C(<h2,<<h3,x>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3351 (id H3350, kind mask)
-/
namespace Cert_H3350

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.var 4) (.node (.node (.var 5) (.var 0)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 1 [true], .clashSub [0, 4, 5, 6, 7, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 2, 7, 8, 9, 10, 11, 12, 13], .clashSub [0, 2, 3, 4, 6, 8, 9, 14, 15], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 7, 10, 11, 12], .split 0 [false], .clashSub [0, 1, 3, 5, 12, 13], .clashSub [0, 2, 3, 5, 7, 8, 9, 12, 14, 15], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 12, 13], .clashSub [0, 2, 3, 4, 6, 7, 14, 15], .split 0 [false], .clashSub [0, 1, 3, 7, 14, 15], .clashSub [0, 2, 3, 5, 9, 10, 11, 14, 16, 17], .split 1 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4], .split 1 [true], .clashSub [0, 10, 11, 12], .split 1 [false], .clashSub [0, 1, 2, 13, 14, 15], .clashSub [0, 2, 3, 4, 9, 10, 11, 13, 15, 16, 17], .split 1 [false], .split 0 [true], .clashSub [0, 1, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 5, 7, 9, 11, 13, 14, 15], .clashSub [0, 2, 3, 4, 7, 9, 11, 13, 15, 16, 17], .clashSub [0, 2, 3, 5, 7, 8, 9, 11, 12, 13], .split 0 [false], .split 1 [false], .clashSub [0, 1, 5, 6], .split 1 [true], .clashSub [0, 12, 13, 14], .split 1 [false], .clashSub [0, 1, 2, 15, 16, 17], .clashSub [0, 2, 3, 4, 9, 10, 12, 13, 15, 17, 18, 19], .split 1 [false], .split 0 [true], .clashSub [0, 1, 8, 9], .split 1 [false], .clashSub [0, 1, 2, 5, 7, 11, 13, 15, 16, 17], .clashSub [0, 2, 3, 4, 7, 9, 13, 15, 17, 18, 19], .clashSub [0, 2, 3, 5, 9, 10, 11, 13, 14, 15], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 1 [true], .clashSub [0, 4, 5, 6, 7, 8, 9, 10, 11], .split 1 [false], .clashSub [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14], .clashSub [0, 2, 3, 4, 6, 8, 9, 14, 15, 16], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 10, 11, 12], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 12, 13, 14], .split 1 [true], .clashSub [0, 1, 3, 4, 11, 12, 13], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 14, 15, 16], .clashSub [0, 2, 3, 4, 6, 8, 9, 16, 17, 18], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 1 [true], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .split 4 [false], .clashSub [0, 4, 5, 6, 7, 8, 9, 10], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 9, 10, 11, 12], .split 0 [true], .clashSub [0, 1, 3, 8, 12, 13, 14], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 11, 15, 16, 17], .clashSub [0, 2, 3, 4, 6, 8, 13, 17, 18, 19], .split 0 [false], .clashSub [0, 1, 3, 7, 9, 10, 11, 12, 13, 14, 15, 16], .split 0 [true], .clashSub [0, 1, 3, 10, 14, 15, 16], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 13, 17, 18, 19], .clashSub [0, 2, 3, 4, 6, 8, 15, 19, 20, 21], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 9, 10, 11, 12], .split 4 [true], .clashSub [0, 1, 3, 4, 5, 6, 9, 10, 11, 12], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 12, 13, 14, 15], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 14, 15, 16, 17]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y z)) (f (f (f x y) x) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3350

/-!
## H3351
Law as stored: x = ((((y*(z*w))*y)*((x*x)*w))*y)*y
Program (stored text, orientation law): S(z,w,h1) & S(y,h1,h2) => C(<<<h2,y>,<<x,x>,w>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3352 (id H3351, kind mask)
-/
namespace Cert_H3351

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 3))) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 3))) (.var 1)) (.free (.free (.var 0) (.var 0)) (.var 3))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 3)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 2, 3, 4, 5, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 1, 2, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 2, 3, 4, 5, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 1, 2, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f z w)) y) (f (f x x) w)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3351

/-!
## H3358
Law as stored: x = y*((x*((z*x)*((y*y)*(x*x))))*y)
Program (stored text, orientation law): S(z,x,h1) => C(y,<<x,<h1,<<y,y>,<x,x>>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3359 (id H3358, kind mask)
-/
namespace Cert_H3358

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 3) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0))))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.var 0)) (.free (.free (.var 1) (.var 1)) (.free (.var 0) (.var 0))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.nobr, .clash, .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z x) (f (f y y) (f x x)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3358

/-!
## H3365
Law as stored: x = ((((y*z)*((x*x)*z))*y)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,<<x,x>,z>,h2) => C(<<h2,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3365 (id H3365, kind mask)
-/
namespace Cert_H3365

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.node (.node (.var 0) (.var 0)) (.var 2)), (.var 4))], head := ((.node (.node (.var 4) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 0)) (.var 2))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.var 2)) (.free (.free (.var 0) (.var 0)) (.var 2))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 0)) (.var 2)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 3, 4, 6, 8], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 9], .clashSub [0, 2, 3, 5, 6, 7, 8, 11], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 12], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 12, 14], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 3, 4, 6, 8], .br [false, false], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 7, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 12, 13], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 14, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f (f x x) z)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3365

/-!
## H3368
Law as stored: x = ((((y*z)*y)*(x*y))*(x*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<<<h1,y>,h2>,<x,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3368 (id H3368, kind mask)
-/
namespace Cert_H3368

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 4)) (.node (.var 0) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 0) (.var 1))) (.node (.var 0) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.opq (.var 0) (.var 1))) (.free (.var 0) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clash, .clashSub [0, 1], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 6, 7], .clashSub [0, 2, 3, 8, 9], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 11], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .split 5 [false], .clashSub [0, 1, 6, 8], .clashSub [0, 2, 3, 8, 10], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f x y)) (f x x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3368

/-!
## H3379
Law as stored: x = ((((y*(z*(y*w)))*y)*y)*x)*(y*y)
Program (stored text, orientation law): S(y,w,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<<<h3,y>,y>,x>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:3378 (id H3379, kind mask)
-/
namespace Cert_H3379

def P : Program := [{ prem := [((.var 1), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 6) (.var 1)) (.var 1)) (.var 0)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 3)))) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.opq (.var 1) (.var 3)))) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 3)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 3))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 3))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1], .clashSub [1, 3, 4, 5, 6, 7], .clashSub [1, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 6, 7, 8, 9, 10], .br [false, false], .clashSub [1, 5, 6, 7], .clashSub [1, 6, 7, 8], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 8, 9, 10], .clashSub [1, 7, 8, 9], .clashSub [1, 8, 9, 10], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f z (f y w))) y) y) x) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3379

/-!
## H3395
Law as stored: x = y*((x*(((z*y)*y)*(y*y)))*y)
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(y,<<x,<h2,<y,y>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3393 (id H3395, kind mask)
-/
namespace Cert_H3395

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 4) (.node (.var 1) (.var 1)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.node (.var 1) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.opq (.var 2) (.var 1)) (.var 1)) (.free (.var 1) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z y) y) (f y y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3395

/-!
## H3399
Law as stored: x = (((((y*x)*z)*y)*y)*x)*(y*y)
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) & S(h2,y,h3) => C(<<h3,y>,x>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:3397 (id H3399, kind mask)
-/
namespace Cert_H3399

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.node (.var 5) (.var 1)) (.var 0)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.opq (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2)))), (.var (.opq (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 0 [false], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 7, 8, 9, 10], .clashSub [0, 1, 3, 5, 6, 9, 10, 11, 12], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 9, 10, 11, 12], .clashSub [0, 2, 3, 5, 7, 8, 11, 12, 13, 14], .clashSub [0, 2, 4, 6, 7, 8, 10, 11, 12], .clashSub [0, 1, 3, 6, 7, 8, 9], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10], .clashSub [0, 2, 3, 5, 6, 7, 9, 10, 11, 12], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 1], .split 0 [true], .split 0 [true], .split 0 [true], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12], .clashSub [0, 1, 3, 4, 6, 7, 11, 12, 13, 14], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14], .clashSub [0, 1, 3, 5, 6, 8, 9, 13, 14, 15, 16], .clashSub [0, 1, 4, 5, 9, 10, 11, 12], .split 0 [false], .split 0 [true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12], .clashSub [1, 3, 6, 9], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 14], .clashSub [0, 2, 3, 4, 6, 7, 8, 10, 11, 13, 14, 15, 16], .split 0 [false], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 7, 8, 10, 11, 13, 14, 15, 16], .clashSub [0, 2, 3, 4, 5, 6, 9, 10, 12, 13, 15, 16, 17, 18], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10, 12, 13, 15, 16, 17, 18], .clashSub [0, 2, 3, 4, 6, 7, 8, 11, 12, 14, 15, 17, 18, 19, 20], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10, 12, 13, 15, 16, 17, 18], .clashSub [0, 2, 3, 4, 6, 7, 8, 11, 12, 14, 15, 17, 18, 19, 20], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 11, 12, 14, 15, 17, 18, 19, 20], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 13, 14, 16, 17, 19, 20, 21, 22], .split 3 [false], .clashSub [0, 1, 2, 4, 7, 8, 10, 11, 13, 14, 15, 16], .clashSub [0, 2, 3, 4, 6, 9, 10, 12, 13, 15, 16, 17, 18], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 9, 10, 11, 12], .clashSub [0, 2, 3, 4, 6, 8, 9, 11, 12, 13, 14], .split 0 [false], .split 0 [true], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12], .clashSub [0, 2, 3, 7, 9, 11, 12, 13, 14], .clashSub [1, 3, 4, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 11, 12, 13, 14], .clashSub [0, 2, 3, 9, 11, 13, 14, 15, 16], .clashSub [1, 3, 4, 6, 7, 8], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9, 11, 13, 14, 15, 16], .clashSub [0, 2, 3, 11, 13, 15, 16, 17, 18], .clashSub [1, 3, 4, 5, 6, 9, 10], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 15, 16, 17, 18], .clashSub [0, 2, 3, 13, 15, 17, 18, 19, 20], .clashSub [1, 3, 4, 6, 7, 8, 11, 12], .split 0 [false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 15, 16, 17, 18], .clashSub [0, 2, 3, 13, 15, 17, 18, 19, 20], .clashSub [1, 3, 4, 6, 7, 8, 11, 12], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 12, 13, 15, 17, 18, 19, 20], .clashSub [0, 2, 3, 15, 17, 19, 20, 21, 22], .clashSub [1, 3, 5, 6, 8, 9, 10, 13, 14], .split 2 [false], .split 3 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 9, 10, 12, 14, 15, 16, 17], .clashSub [0, 2, 3, 12, 14, 16, 17, 18, 19], .clashSub [1, 4, 5, 7, 10, 11], .clashSub [0, 1, 3, 4, 6, 8, 9], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 7, 9, 10, 11, 12], .clashSub [0, 2, 3, 7, 9, 11, 12, 13, 14], .clashSub [1, 3, 4, 6], .br [false, true], .split 0 [false], .split 2 [false], .split 3 [false], .clashSub [0, 4, 7, 9], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 12], .split 0 [true], .split 0 [false], .clashSub [0, 2, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16], .clashSub [0, 1, 3, 11, 12, 13, 14], .split 0 [false], .split 1 [false], .clashSub [0, 2, 9, 12, 14, 17, 19], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 15, 16, 17, 18], .clashSub [0, 2, 3, 5, 6, 7, 17, 18, 19, 20], .clashSub [0, 1, 3, 13, 14, 15, 16], .clashSub [0, 1, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 11], .clashSub [0, 1, 3, 5, 6, 8, 9], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 8, 9, 10, 11, 13, 15], .clashSub [0, 1, 3, 8, 10, 11, 12, 13, 15, 17], .split 0 [false], .clashSub [0, 1, 3, 8, 10, 11, 12, 13, 15, 17], .clashSub [0, 2, 3, 5, 10, 12, 13, 14, 15, 17, 19], .clashSub [0, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 15], .clashSub [0, 1, 4, 5, 6, 7, 9, 11], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 1], .split 3 [false], .split 4 [false], .clashSub [0, 4, 6, 8], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 11], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 13], .clashSub [0, 1, 4, 5, 6, 7, 9], .br [false, false], .br [false, true], .split 0 [false], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 7, 11, 15], .clashSub [0, 1, 3, 4, 13, 17], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 15, 19], .clashSub [0, 1, 3, 4, 5, 8, 17, 21], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 8, 17, 21], .clashSub [0, 2, 3, 5, 6, 7, 10, 19, 23], .clashSub [0, 1, 3, 6, 15, 19], .clashSub [0, 1, 11, 15], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1], .clashSub [1, 2, 3, 4, 5], .br [false, true], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1], .clashSub [1, 2, 3, 4, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) z) y) y) x) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3399

/-!
## H3414
Law as stored: x = (((((y*y)*(z*x))*(y*y))*y)*x)*y
Program (stored text, orientation law): S(z,x,h1) & S(<y,y>,h1,h2) => C(<<<h2,<y,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3412 (id H3414, kind mask)
-/
namespace Cert_H3414

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.node (.var 1) (.var 1)), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 0))) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 0))) (.free (.var 1) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 3, 5], .clashSub [0, 1, 2, 4, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 3, 5, 6, 10], .clashSub [0, 1], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 2, 4, 5, 8], .clashSub [0, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1], .clashSub [0, 3, 7], .clashSub [0, 1, 2, 4, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 3, 5, 6, 12], .clashSub [0, 1], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 2, 4, 5, 10], .clashSub [0, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) (f z x)) (f y y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3414

/-!
## H3415
Law as stored: x = y*(x*(y*(y*((x*(z*w))*y))))
Program (stored text, orientation law): S(z,w,h1) & S(x,h1,h2) & S(h2,y,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:3413 (id H3415, kind mask)
-/
namespace Cert_H3415

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 4), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 6)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 3))) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 0) (.opq (.var 2) (.var 3))) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 3))))), (.var (.opq (.node (.node (.var 0) (.node (.var 2) (.var 3))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f y (f y (f (f x (f z w)) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3415

/-!
## H3416
Law as stored: x = y*((x*((z*((x*y)*y))*y))*y)
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) & S(z,h2,h3) => C(y,<<x,<h3,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3414 (id H3416, kind mask)
-/
namespace Cert_H3416

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 5) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.node (.var 0) (.var 1)) (.var 1))) (.var 1))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.opq (.opq (.var 0) (.var 1)) (.var 1))) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.node (.var 0) (.var 1)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [1, 3, 4], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 8, 9, 10], .clashSub [1, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 8, 9, 10, 11, 12], .clashSub [1, 2, 4, 5, 10, 11, 12, 13, 14], .clashSub [0, 1, 2, 3], .clashSub [2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z (f (f x y) y)) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3416

/-!
## H3433
Law as stored: x = y*((x*(y*y))*((z*(x*x))*y))
Program (stored text, orientation law): S(<z,<x,x>>,y,h1) => C(y,<<x,<y,y>>,h1>,x)
Provenance: runs8/sweep/clause.jsonl:3431 (id H3433, kind mask)
-/
namespace Cert_H3433

def P : Program := [{ prem := [((.node (.var 2) (.node (.var 0) (.var 0))), (.var 1), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 3)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 1) (.var 1))) (.opq (.free (.var 2) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 1))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y y)) (f (f z (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3433

/-!
## H3448
Law as stored: x = (((y*(z*x))*y)*((x*y)*x))*y
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) & S(x,y,h3) => C(<<h2,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3445 (id H3448, kind mask)
-/
namespace Cert_H3448

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.var 4) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 1)) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 0))) (.var 1)) (.free (.opq (.var 0) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 5, 6, 7, 8, 9], .clashSub [0, 1, 3, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f z x)) y) (f (f x y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3448

/-!
## H3456
Law as stored: x = y*(y*((x*(((z*x)*y)*x))*y))
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) & S(h2,x,h3) => C(y,<y,<<x,h3>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3453 (id H3456, kind mask)
-/
namespace Cert_H3456

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.var 5)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 0)) (.var 1)) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.opq (.opq (.var 2) (.var 0)) (.var 1)) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 0)) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 7, 8, 9], .clashSub [1, 2, 3, 4, 6, 8, 9, 10], .br [false, false], .br [false, false], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 6, 7, 8, 10], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 7, 8, 9, 11], .clashSub [0, 1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x (f (f (f z x) y) x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3456

#print axioms Cert_H3343.model
#print axioms Cert_H3345.model
#print axioms Cert_H3350.model
#print axioms Cert_H3351.model
#print axioms Cert_H3358.model
#print axioms Cert_H3365.model
#print axioms Cert_H3368.model
#print axioms Cert_H3379.model
#print axioms Cert_H3395.model
#print axioms Cert_H3399.model
#print axioms Cert_H3414.model
#print axioms Cert_H3415.model
#print axioms Cert_H3416.model
#print axioms Cert_H3433.model
#print axioms Cert_H3448.model
#print axioms Cert_H3456.model

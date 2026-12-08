import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145339_043
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H3458
Law as stored: x = y*((x*y)*((z*(x*(y*x)))*y))
Program (stored text, orientation law): S(x,y,h1) & S(y,x,h2) => C(y,<h1,<<z,<x,h2>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3455 (id H3458, kind mask)
-/
namespace Cert_H3458

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.node (.var 2) (.node (.var 0) (.var 4))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 2) (.node (.var 0) (.node (.var 1) (.var 0)))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.free (.var 2) (.free (.var 0) (.opq (.var 1) (.var 0)))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 8], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 6, 8], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f (f z (f x (f y x))) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3458

/-!
## H3459
Law as stored: x = (((y*((y*z)*y))*((x*y)*x))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<<<y,<h1,y>>,<h2,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3456 (id H3459, kind mask)
-/
namespace Cert_H3459

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.node (.var 1) (.node (.var 3) (.var 1))) (.node (.var 4) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.free (.opq (.var 1) (.var 2)) (.var 1))) (.free (.opq (.var 0) (.var 1)) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 5], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 6, 7], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 5], .clashSub [0, 2, 5, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 6, 7], .clashSub [0, 2, 7, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f y z) y)) (f (f x y) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3459

/-!
## H3464
Law as stored: x = ((y*y)*(((y*x)*(y*z))*x))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) => C(<<y,y>,<<h1,h2>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3461 (id H3464, kind mask)
-/
namespace Cert_H3464

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.var 1) (.var 1)) (.node (.node (.var 3) (.var 4)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.var 2))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.free (.opq (.var 1) (.var 0)) (.opq (.var 1) (.var 2))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 2, 3, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 4, 5, 6, 8, 10], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [0, 1, 2, 3, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f (f y x) (f y z)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3464

/-!
## H3466
Law as stored: x = (y*(((y*y)*(y*z))*((x*x)*x)))*y
Program (stored text, orientation law): S(y,z,h1) => C(<y,<<<y,y>,h1>,<<x,x>,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3463 (id H3466, kind mask)
-/
namespace Cert_H3466

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.node (.node (.var 0) (.var 0)) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))) (.node (.node (.var 0) (.var 0)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 2))) (.free (.free (.var 0) (.var 0)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .nobr, .clashSub [0, 2], .clashSub [0, 1], .clashSub [0, 2], .clash, .clashSub [0, 1, 2, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y y) (f y z)) (f (f x x) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3466

/-!
## H3469
Law as stored: x = y*((y*(x*(y*y)))*((z*y)*y))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(y,<<y,<x,<y,y>>>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:3466 (id H3469, kind mask)
-/
namespace Cert_H3469

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 1) (.node (.var 0) (.node (.var 1) (.var 1)))) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 1) (.node (.var 0) (.node (.var 1) (.var 1)))) (.node (.node (.var 2) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 1) (.free (.var 0) (.free (.var 1) (.var 1)))) (.opq (.opq (.var 2) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.clash, .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f y (f x (f y y))) (f (f z y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3469

/-!
## H3470
Law as stored: x = ((((y*y)*z)*y)*((x*y)*(x*x)))*y
Program (stored text, orientation law): S(x,y,h1) => C(<<<<y,y>,z>,y>,<h1,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3467 (id H3470, kind mask)
-/
namespace Cert_H3470

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 1)) (.node (.var 3) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 1)) (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.var 1)) (.free (.opq (.var 0) (.var 1)) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) z) y) (f (f x y) (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3470

/-!
## H3471
Law as stored: x = ((((y*(x*z))*(x*y))*y)*x)*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(x,y,h3) & S(h2,h3,h4) => C(<<h4,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3468 (id H3471, kind mask)
-/
namespace Cert_H3471

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5)), ((.var 4), (.var 5), (.var 6))], head := ((.node (.node (.var 6) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.var 0) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.opq (.var 0) (.var 2))) (.opq (.var 0) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .br [false, true], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5, 7, 8, 9, 11], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5, 7, 8, 9, 10, 11, 16, 17], .clashSub [0, 1, 3, 4, 5, 10, 11], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .br [false, true], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4], .br [false, false], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 8], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5, 7, 8, 9, 13], .clashSub [0, 1, 3, 5, 6, 7, 9, 10, 11], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 2, 3, 4, 9, 10, 11], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 3, 4, 7, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f x z)) (f x y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3471

/-!
## H3488
Law as stored: x = (((y*z)*((x*y)*x))*((y*x)*y))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) & S(y,x,h3) => C(<<h1,<h2,x>>,<h3,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3484 (id H3488, kind mask)
-/
namespace Cert_H3488

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.node (.var 3) (.node (.var 4) (.var 0))) (.node (.var 5) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 1)) (.var 0))) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 0) (.var 1)) (.var 0))) (.free (.opq (.var 1) (.var 0)) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clash, .clashSub [0, 1, 3, 4, 5, 6, 7], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .br [false, true], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [1, 2, 6, 7], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .br [false, true], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [1, 2, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) (f (f x y) x)) (f (f y x) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3488

/-!
## H3490
Law as stored: x = ((y*y)*(((y*x)*(y*(z*x)))*x))*y
Program (stored text, orientation law): S(y,x,h1) & S(z,x,h2) & S(y,h2,h3) => C(<<y,y>,<<h1,h3>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3486 (id H3490, kind mask)
-/
namespace Cert_H3490

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 1) (.var 1)) (.node (.node (.var 3) (.var 5)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.node (.var 2) (.var 0)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.free (.opq (.var 1) (.var 0)) (.opq (.var 1) (.opq (.var 2) (.var 0)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 5, 6, 7, 9], .br [false, false], .clashSub [0, 1, 2, 6], .split 2 [false], .clashSub [0, 1, 3, 4, 8], .clashSub [0, 2, 3, 5, 6, 10], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 3, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 10], .clashSub [0, 2, 3, 5, 6, 7, 12], .clashSub [0, 1, 2, 3, 10, 11], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 3, 6, 7, 9], .clashSub [1, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2, 6, 7], .split 2 [false], .split 5 [false], .clashSub [0, 1, 2, 4, 5, 9, 10], .clashSub [0, 1, 4, 5, 6, 11, 13], .clashSub [0, 2, 3, 5, 6, 10, 11], .clashSub [0, 1, 2, 3, 8, 9, 11], .clashSub [0, 1, 2, 3, 8, 9], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 10, 11], .clashSub [0, 1, 3, 5, 6, 7, 12, 13], .clashSub [0, 1, 2, 3, 10, 11, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f (f y x) (f y (f z x))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3490

/-!
## H3491
Law as stored: x = (((y*(y*z))*y)*(x*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<h2,y>,<x,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3487 (id H3491, kind mask)
-/
namespace Cert_H3491

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.var 4) (.var 1)) (.node (.var 0) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1)) (.free (.var 0) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 4, 6], .clashSub [0, 2, 3, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y z)) y) (f x x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3491

/-!
## H3494
Law as stored: x = ((((y*y)*(x*z))*x)*(y*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(y,x,h2) => C(<<<<y,y>,h1>,x>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:3490 (id H3494, kind mask)
-/
namespace Cert_H3494

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 0)) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 2))) (.var 0)) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 2))) (.var 0)) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .split 1 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .split 0 [true], .clashSub [0, 1, 3, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 8], .clashSub [0, 2, 3, 5, 6, 8, 10], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 6], .clashSub [0, 2, 3, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 5, 9], .br [false, false], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 1, 2, 3, 5, 6, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f x z)) x) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3494

/-!
## H3503
Law as stored: x = y*((x*((((y*z)*z)*y)*y))*y)
Program (stored text, orientation law): S(y,z,h1) & S(h1,z,h2) => C(y,<<x,<<h2,y>,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3499 (id H3503, kind mask)
-/
namespace Cert_H3503

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 4) (.var 1)) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.var 1)) (.var 1))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.opq (.opq (.var 1) (.var 2)) (.var 2)) (.var 1)) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .clash, .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3], .clash, .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f (f y z) z) y) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3503

/-!
## H3507
Law as stored: x = ((((y*y)*((y*y)*z))*y)*x)*y
Program (stored text, orientation law): S(<y,y>,z,h1) => C(<<<<y,y>,h1>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3503 (id H3507, kind mask)
-/
namespace Cert_H3507

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 2))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.free (.var 1) (.var 1)) (.var 2))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 2))))]
def I : List Ins := [.clash, .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 5], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 2, 7], .clashSub [0, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f (f y y) z)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3507

/-!
## H3510
Law as stored: x = y*(x*(y*((z*z)*(x*(z*y)))))
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) & S(<z,z>,h2,h3) => C(y,<x,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:3506 (id H3510, kind mask)
-/
namespace Cert_H3510

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.node (.var 2) (.var 2)), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 2)) (.node (.var 0) (.node (.var 2) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.free (.var 2) (.var 2)) (.opq (.var 0) (.opq (.var 2) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.node (.var 2) (.var 2)) (.node (.var 0) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 3, 4], .split 0 [false], .clash, .clashSub [0, 1, 4, 5, 6], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14], .clashSub [1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16], .clashSub [0, 1, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16], .clashSub [1, 2, 3, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18], .clashSub [0, 1, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 3, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], .clashSub [0, 1, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 2, 3, 8, 9, 10, 11, 12], .clashSub [1, 2, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15], .clashSub [1, 2, 3, 4, 5], .br [false, true], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 11], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 9, 10, 11], .clashSub [1, 2, 3, 4, 7, 8, 9, 11, 12, 13], .split 1 [false], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10, 11], .clashSub [1, 2, 3, 4, 6, 7, 8, 11, 12, 13], .clashSub [1, 2, 3, 5, 6, 7], .br [false, false], .br [false, false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], .clashSub [0, 1, 4, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 11], .clash, .split 0 [false], .clash, .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6, 7, 10, 11, 12], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 15], .clashSub [0, 1, 4, 5, 7, 8, 9, 12, 13, 14], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 8, 10, 11, 12, 14], .clashSub [1, 2, 3, 8, 9, 10, 12, 13, 14, 16], .clashSub [0, 1, 3, 7, 8, 9, 11, 12, 13, 15], .split 0 [false], .split 0 [false], .clashSub [0, 1, 8, 9, 10, 12, 13, 14, 16], .clashSub [1, 2, 3, 10, 11, 12, 14, 15, 16, 18], .clashSub [0, 1, 4, 5, 9, 10, 11, 13, 14, 15, 17], .clashSub [0, 1, 3, 4], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 8, 9, 10, 12, 13, 14, 16], .clashSub [1, 2, 3, 10, 11, 12, 14, 15, 16, 18], .clashSub [0, 1, 3, 9, 10, 11, 13, 14, 15, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 10, 11, 12, 14, 15, 16, 18], .clashSub [1, 2, 3, 12, 13, 14, 16, 17, 18, 20], .clashSub [0, 1, 4, 5, 11, 12, 13, 15, 16, 17, 19], .clashSub [0, 1, 4, 5, 6], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 8, 9, 10, 12, 13, 14, 16], .clashSub [1, 2, 3, 10, 11, 12, 14, 15, 16, 18], .clashSub [0, 1, 3, 9, 10, 11, 13, 14, 15, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 10, 11, 12, 14, 15, 16, 18], .clashSub [1, 2, 3, 12, 13, 14, 16, 17, 18, 20], .clashSub [0, 1, 4, 5, 11, 12, 13, 15, 16, 17, 19], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 10, 11, 12, 14, 15, 16, 18], .clashSub [1, 2, 3, 12, 13, 14, 16, 17, 18, 20], .clashSub [0, 1, 3, 11, 12, 13, 15, 16, 17, 19], .split 0 [false], .split 0 [false], .clashSub [0, 1, 12, 13, 14, 16, 17, 18, 20], .clashSub [1, 2, 3, 14, 15, 16, 18, 19, 20, 22], .clashSub [0, 1, 4, 5, 13, 14, 15, 17, 18, 19, 21], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 10, 11, 12, 14, 15, 16, 18], .clashSub [1, 2, 3, 12, 13, 14, 16, 17, 18, 20], .clashSub [0, 1, 3, 11, 12, 13, 15, 16, 17, 19], .split 0 [false], .split 0 [false], .clashSub [0, 1, 12, 13, 14, 16, 17, 18, 20], .clashSub [1, 2, 3, 14, 15, 16, 18, 19, 20, 22], .clashSub [0, 1, 4, 5, 13, 14, 15, 17, 18, 19, 21], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18], .clashSub [0, 1, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 8], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 11], .clashSub [1, 2, 3, 5, 6, 7, 8, 10, 11, 13], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 12, 13, 14], .clashSub [1, 2, 3, 4, 7, 8, 9, 14, 15, 16], .clashSub [0, 1, 2, 4, 5, 7, 8, 10], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10, 11, 13], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 15], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 9, 10, 12, 13, 15], .clashSub [1, 2, 3, 4, 7, 8, 9, 11, 12, 14, 15, 17]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f z z) (f x (f z y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3510

/-!
## H3512
Law as stored: x = y*(x*(y*(((z*w)*x)*y)))
Program (stored text, orientation law): S(z,w,h1) & S(h1,x,h2) & S(h2,y,h3) => C(y,<x,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:3508 (id H3512, kind mask)
-/
namespace Cert_H3512

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 0), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 6))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.node (.var 2) (.var 3)) (.var 0)) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.opq (.var 2) (.var 3)) (.var 0)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 0)))), (.var (.opq (.node (.node (.node (.var 2) (.var 3)) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 4, 5, 7, 8, 9, 11], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 4, 5, 7, 8, 9, 11], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 4, 5, 7, 8, 9, 11], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 4, 5, 7, 8, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f y (f (f (f z w) x) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3512

/-!
## H3518
Law as stored: x = (y*((y*((x*(x*y))*x))*z))*z
Program (stored text, orientation law): S(x,y,h1) & S(x,h1,h2) => C(<y,<<y,<h2,x>>,z>>,z,x)
Provenance: runs8/sweep/clause.jsonl:3514 (id H3518, kind mask)
-/
namespace Cert_H3518

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 1) (.node (.var 4) (.var 0))) (.var 2))), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 0))) (.var 2))) (.var 2))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 1) (.free (.opq (.var 0) (.opq (.var 0) (.var 1))) (.var 0))) (.var 2)))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 2, 3], .clash, .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f (f x (f x y)) x)) z)) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3518

/-!
## H3520
Law as stored: x = y*(y*(x*((z*((w*x)*x))*(y*y))))
Program (stored text, orientation law): S(w,x,h1) & S(h1,x,h2) & S(z,h2,h3) => C(y,<y,<x,<h3,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3516 (id H3520, kind mask)
-/
namespace Cert_H3520

def P : Program := [{ prem := [((.var 3), (.var 0), (.var 4)), ((.var 4), (.var 0), (.var 5)), ((.var 2), (.var 5), (.var 6))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 6) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.node (.node (.var 3) (.var 0)) (.var 0))) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.var 2) (.opq (.opq (.var 3) (.var 0)) (.var 0))) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 0)))), (.var (.opq (.node (.node (.var 3) (.var 0)) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.node (.var 3) (.var 0)) (.var 0)))))]
def I : List Ins := [.nobr, .nobr, .nobr, .clash, .clashSub [1, 2], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [1, 3, 4], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 8], .clashSub [1, 3, 5, 6, 8, 9, 10], .clashSub [0, 1, 4, 5, 7, 8, 9], .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f y (f x (f (f z (f (f w x) x)) (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3520

/-!
## H3522
Law as stored: x = y*((x*((z*x)*(((y*x)*y)*x)))*y)
Program (stored text, orientation law): S(z,x,h1) & S(y,x,h2) & S(h2,y,h3) => C(y,<<x,<h1,<h3,x>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3518 (id H3522, kind mask)
-/
namespace Cert_H3522

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 3) (.node (.var 5) (.var 0)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.var 0)) (.free (.opq (.opq (.var 1) (.var 0)) (.var 1)) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [0, 1, 2, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 9, 10], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 7, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [0, 1, 2, 9, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z x) (f (f (f y x) y) x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3522

/-!
## H3525
Law as stored: x = (((((y*z)*z)*y)*(y*x))*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,z,h2) & S(y,x,h3) => C(<<<h2,y>,h3>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3521 (id H3525, kind mask)
-/
namespace Cert_H3525

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 5)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.var 1)) (.node (.var 1) (.var 0))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 2)) (.var 2)) (.var 1)) (.opq (.var 1) (.var 0))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .br [false, false], .split 2 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 2, 3, 6, 7, 8], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 6, 7, 8], .clashSub [0, 2, 3, 8, 9, 10], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8, 9], .clash, .br [false, true], .clash, .split 2 [false], .clashSub [0, 1, 3, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 5, 7, 8, 9, 10, 11], .split 5 [false], .split 2 [false], .clashSub [0, 1, 3, 7, 9], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 9, 13, 15], .clashSub [0, 1, 2, 3, 6, 8, 11, 15, 17], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 11, 15, 17], .clashSub [0, 2, 3, 5, 8, 10, 13, 17, 19], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 11, 15, 17], .clashSub [0, 1, 2, 3, 8, 10, 13, 17, 19], .split 0 [false], .clashSub [0, 1, 2, 8, 10, 13, 17, 19], .clashSub [0, 2, 3, 5, 10, 12, 15, 19, 21], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 11, 15, 17], .clashSub [0, 1, 2, 3, 8, 10, 13, 17, 19], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10, 13, 17, 19], .clashSub [0, 2, 3, 5, 10, 12, 15, 19, 21], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 15, 17], .clashSub [0, 1, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 3, 5, 6, 8, 9], .clashSub [0, 2, 3, 5, 7, 8, 10, 11], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .split 2 [false], .clashSub [0, 1, 3, 7, 8, 10, 11], .clashSub [0, 2, 3, 5, 9, 10, 12, 13], .clashSub [0, 1, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 7, 8, 9, 11, 12], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 10], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 2, 3, 5, 9, 10, 11, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y z) z) y) (f y x)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3525

#print axioms Cert_H3458.model
#print axioms Cert_H3459.model
#print axioms Cert_H3464.model
#print axioms Cert_H3466.model
#print axioms Cert_H3469.model
#print axioms Cert_H3470.model
#print axioms Cert_H3471.model
#print axioms Cert_H3488.model
#print axioms Cert_H3490.model
#print axioms Cert_H3491.model
#print axioms Cert_H3494.model
#print axioms Cert_H3503.model
#print axioms Cert_H3507.model
#print axioms Cert_H3510.model
#print axioms Cert_H3512.model
#print axioms Cert_H3518.model
#print axioms Cert_H3520.model
#print axioms Cert_H3522.model
#print axioms Cert_H3525.model

import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145034_031
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H2493
Law as stored: x = y*((x*((y*y)*x))*(z*(y*(y*y))))
Program (stored text, orientation law): S(<y,y>,x,h1) => C(y,<<x,h1>,<z,<y,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:2506 (id H2493, kind mask)
-/
namespace Cert_H2493

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 0), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.var 2) (.node (.var 1) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.var 0))) (.node (.var 2) (.node (.var 1) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.free (.var 1) (.var 1)) (.var 0))) (.free (.var 2) (.free (.var 1) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 5], .split 0 [false], .clashSub [0, 2, 3, 7], .clashSub [1, 2, 4, 5, 9], .clashSub [1, 2, 3, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 7], .split 0 [false], .clashSub [0, 2, 3, 9], .clashSub [1, 2, 4, 5, 11], .clashSub [1, 2, 3, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y y) x)) (f z (f y (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2493

/-!
## H2495
Law as stored: x = y*((y*z)*((x*((w*z)*x))*(y*y)))
Program (stored text, orientation law): S(y,z,h1) & S(w,z,h2) & S(h2,x,h3) => C(y,<h1,<<x,h3>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2508 (id H2495, kind mask)
-/
namespace Cert_H2495

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 3), (.var 2), (.var 5)), ((.var 5), (.var 0), (.var 6))], head := ((.var 1), (.node (.var 4) (.node (.node (.var 0) (.var 6)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.node (.node (.var 3) (.var 2)) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 0) (.opq (.opq (.var 3) (.var 2)) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 3) (.var 2)))), (.var (.opq (.node (.node (.var 3) (.var 2)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 4, 5, 7, 8, 10, 11], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .split 0 [true], .clashSub [0, 1, 2, 4, 6, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 7, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 9, 11, 12], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 4, 5, 7, 8, 10, 11], .clashSub [0, 1, 2, 3, 9], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 4, 5, 7, 8, 10, 11], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .split 0 [true], .clashSub [0, 1, 2, 4, 6, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 7, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 9, 11, 12], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 4, 5, 7, 8, 10, 11], .clashSub [0, 1, 2, 3, 11], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 10], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 4, 5, 7, 8, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .split 0 [true], .clashSub [0, 1, 2, 4, 6, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 7, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 9, 11, 12], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 4, 5, 7, 8, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f y z) (f (f x (f (f w z) x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2495

/-!
## H2499
Law as stored: x = ((((y*(x*z))*y)*(y*y))*x)*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) => C(<<<h2,y>,<y,y>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2512 (id H2499, kind mask)
-/
namespace Cert_H2499

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.node (.var 1) (.var 1))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.var 1)) (.node (.var 1) (.var 1))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.var 1)) (.free (.var 1) (.var 1))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f x z)) y) (f y y)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2499

/-!
## H2500
Law as stored: x = (((y*y)*y)*((x*z)*x))*(y*y)
Program (stored text, orientation law): S(x,z,h1) => C(<<<y,y>,y>,<h1,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2513 (id H2500, kind mask)
-/
namespace Cert_H2500

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.var 3) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) (f (f x z) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2500

/-!
## H2506
Law as stored: x = (((y*((y*y)*(z*x)))*y)*x)*y
Program (stored text, orientation law): S(z,x,h1) & S(<y,y>,h1,h2) => C(<<<y,h2>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2519 (id H2506, kind mask)
-/
namespace Cert_H2506

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.node (.var 1) (.var 1)), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 4)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 0)))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.opq (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 0)))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 8], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 8], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f y y) (f z x))) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2506

/-!
## H2510
Law as stored: x = (((y*(z*y))*(y*y))*((x*w)*x))*y
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) & S(x,w,h3) => C(<<h2,<y,y>>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2523 (id H2510, kind mask)
-/
namespace Cert_H2510

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 0), (.var 3), (.var 6))], head := ((.node (.node (.var 5) (.node (.var 1) (.var 1))) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.var 3)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.free (.var 1) (.var 1))) (.free (.opq (.var 0) (.var 3)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 0) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 5, 7, 8], .clashSub [0, 2, 3, 7, 9, 10], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 7, 9, 10], .clashSub [0, 2, 3, 9, 11, 12], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 7, 8], .clashSub [0, 2, 3, 9, 10], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 7, 8], .clashSub [0, 2, 3, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y (f z y)) (f y y)) (f (f x w) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2510

/-!
## H2511
Law as stored: x = ((((y*z)*x)*((x*x)*y))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) => C(<<h2,<<x,x>,y>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2524 (id H2511, kind mask)
-/
namespace Cert_H2511

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.node (.node (.var 4) (.node (.node (.var 0) (.var 0)) (.var 1))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.node (.node (.var 0) (.var 0)) (.var 1))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.var 2)) (.var 0)) (.free (.free (.var 0) (.var 0)) (.var 1))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 2, 3, 5, 6, 8], .br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [0, 2, 3, 5, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) x) (f (f x x) y)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2511

/-!
## H2512
Law as stored: x = (((y*y)*(z*y))*((x*w)*x))*(y*y)
Program (stored text, orientation law): S(z,y,h1) & S(x,w,h2) => C(<<<y,y>,h1>,<h2,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2525 (id H2512, kind mask)
-/
namespace Cert_H2512

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 0), (.var 3), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 4)) (.node (.var 5) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 1))) (.node (.node (.var 0) (.var 3)) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 1))) (.free (.opq (.var 0) (.var 3)) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 3))))]
def I : List Ins := [.clash, .br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 2, 3, 7, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) (f z y)) (f (f x w) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2512

/-!
## H2514
Law as stored: x = ((y*z)*(x*x))*(((y*y)*(w*y))*y)
Program (stored text, orientation law): S(y,z,h1) & S(w,y,h2) => C(<h1,<x,x>>,<<<y,y>,h2>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2527 (id H2514, kind mask)
-/
namespace Cert_H2514

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 3), (.var 1), (.var 5))], head := ((.node (.var 4) (.node (.var 0) (.var 0))), (.node (.node (.node (.var 1) (.var 1)) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 0))) (.node (.node (.node (.var 1) (.var 1)) (.node (.var 3) (.var 1))) (.var 1)))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 3) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [1, 2], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 2, 3, 4, 5, 9], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [1, 2], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 2, 3, 4, 5, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y z) (f x x)) (f (f (f y y) (f w y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2514

/-!
## H2515
Law as stored: x = y*((x*(((z*y)*(y*x))*(y*y)))*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) & S(h1,h2,h3) => C(y,<<x,<h3,<y,y>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2528 (id H2515, kind mask)
-/
namespace Cert_H2515

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 5) (.node (.var 1) (.var 1)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.var 0))) (.node (.var 1) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.opq (.var 2) (.var 1)) (.opq (.var 1) (.var 0))) (.free (.var 1) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 6, 7, 9], .clashSub [0, 1, 2, 9, 10], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5, 6], .split 1 [false], .split 1 [false], .clashSub [0, 1, 4, 5, 8], .clashSub [1, 3, 6, 7, 10], .clashSub [1, 4, 5, 6, 7, 9], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 6, 7, 9], .clashSub [0, 1, 2, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z y) (f y x)) (f y y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2515

/-!
## H2526
Law as stored: x = y*((x*(z*x))*((y*y)*y))
Program (stored text, orientation law): S(z,x,h1) => C(y,<<x,h1>,<<y,y>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2539 (id H2526, kind mask)
-/
namespace Cert_H2526

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.node (.var 1) (.var 1)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.node (.var 1) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.free (.var 1) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f z x)) (f (f y y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2526

/-!
## H2538
Law as stored: x = y*((x*((z*(x*((x*y)*y)))*y))*y)
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) => C(y,<<x,<<z,<x,h2>>,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2550 (id H2538, kind mask)
-/
namespace Cert_H2538

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 0) (.var 4))) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.var 1)))) (.var 1))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.var 2) (.free (.var 0) (.opq (.opq (.var 0) (.var 1)) (.var 1)))) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 8, 9], .clash, .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z (f x (f (f x y) y))) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2538

/-!
## H2541
Law as stored: x = (((y*(y*y))*y)*((x*z)*x))*y
Program (stored text, orientation law): S(x,z,h1) => C(<<<y,<y,y>>,y>,<h1,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2553 (id H2541, kind mask)
-/
namespace Cert_H2541

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.var 1)) (.node (.var 3) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.var 1)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.free (.var 1) (.var 1))) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .clash, .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y y)) y) (f (f x z) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2541

/-!
## H2547
Law as stored: x = ((y*(x*z))*(((y*y)*y)*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) => C(<h2,<<<y,y>,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2559 (id H2547, kind mask)
-/
namespace Cert_H2547

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 4) (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f x z)) (f (f (f y y) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2547

/-!
## H2550
Law as stored: x = ((y*z)*(((y*y)*(x*x))*y))*y
Program (stored text, orientation law): S(y,z,h1) => C(<h1,<<<y,y>,<x,x>>,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2562 (id H2550, kind mask)
-/
namespace Cert_H2550

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.var 3) (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.free (.var 1) (.var 1)) (.free (.var 0) (.var 0))) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 2, 3, 4, 5, 9], .clashSub [0, 1], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f (f y y) (f x x)) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2550

/-!
## H2551
Law as stored: x = (((((y*y)*y)*(y*(y*z)))*x)*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<<<<y,y>,y>,h2>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2563 (id H2551, kind mask)
-/
namespace Cert_H2551

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 4)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.var 1) (.node (.var 1) (.var 2)))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.opq (.var 1) (.opq (.var 1) (.var 2)))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.clash, .clashSub [0, 2], .nobr, .nobr, .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) y) (f y (f y z))) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2551

/-!
## H2556
Law as stored: x = y*(x*(y*((z*x)*(x*y))))
Program (stored text, orientation law): S(z,x,h1) & S(x,y,h2) & S(h1,h2,h3) => C(y,<x,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:2568 (id H2556, kind mask)
-/
namespace Cert_H2556

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.var 0) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 2) (.var 0)) (.opq (.var 0) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 5], .clash, .clashSub [0, 1, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2, 4, 5, 7], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 12], .clashSub [0, 1, 4, 5, 6, 8, 9, 11], .br [false, false], .br [false, false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 10], .clashSub [1, 2, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 3, 5, 7], .split 4 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 6, 7, 8, 9, 11], .clashSub [0, 1, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [0, 1, 2, 4, 5, 7], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 12], .clashSub [0, 1, 4, 5, 6, 8, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f z x) (f x y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2556

/-!
## H2557
Law as stored: x = ((((y*z)*(y*x))*((x*x)*w))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<<<h1,h2>,<<x,x>,w>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2569 (id H2557, kind mask)
-/
namespace Cert_H2557

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 5)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 0))) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.opq (.var 1) (.var 0))) (.free (.free (.var 0) (.var 0)) (.var 3))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 1 [true], .clash, .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 8], .clashSub [0, 2, 3, 4, 5, 8, 10], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11, 12], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 1 [false], .clashSub [0, 1, 5, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 8, 9], .clashSub [0, 2, 3, 4, 5, 8, 10, 11], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 10, 11], .clashSub [0, 2, 3, 4, 5, 8, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) (f y x)) (f (f x x) w)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2557

#print axioms Cert_H2493.model
#print axioms Cert_H2495.model
#print axioms Cert_H2499.model
#print axioms Cert_H2500.model
#print axioms Cert_H2506.model
#print axioms Cert_H2510.model
#print axioms Cert_H2511.model
#print axioms Cert_H2512.model
#print axioms Cert_H2514.model
#print axioms Cert_H2515.model
#print axioms Cert_H2526.model
#print axioms Cert_H2538.model
#print axioms Cert_H2541.model
#print axioms Cert_H2547.model
#print axioms Cert_H2550.model
#print axioms Cert_H2551.model
#print axioms Cert_H2556.model
#print axioms Cert_H2557.model

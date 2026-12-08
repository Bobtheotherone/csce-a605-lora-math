import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145048_032
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H2558
Law as stored: x = y*(y*((x*(y*x))*(x*(z*y))))
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) & S(x,h2,h3) => C(y,<y,<<x,h1>,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:2570 (id H2558, kind mask)
-/
namespace Cert_H2558

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.var 3)) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 0) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.opq (.var 0) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .split 0 [false], .clash, .clashSub [0, 1, 3, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 7, 8], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 4], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 5, 7, 8], .split 0 [false], .clashSub [0, 2, 3, 4, 7, 8], .clashSub [0, 1, 4, 5, 6, 9, 10], .br [false, true], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 7, 9, 10], .clashSub [1, 2, 3, 5, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x (f y x)) (f x (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2558

/-!
## H2564
Law as stored: x = ((((y*z)*(y*z))*y)*(x*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,z,h2) => C(<<<h1,h2>,y>,<x,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2576 (id H2564, kind mask)
-/
namespace Cert_H2564

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 4)) (.var 1)) (.node (.var 0) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 2))) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.opq (.var 1) (.var 2))) (.var 1)) (.free (.var 0) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.nobr, .nobr, .clash, .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f y z)) y) (f x x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2564

/-!
## H2567
Law as stored: x = y*(x*((((y*z)*x)*(y*y))*y))
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) => C(y,<x,<<h2,<y,y>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2579 (id H2567, kind mask)
-/
namespace Cert_H2567

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.node (.var 4) (.node (.var 1) (.var 1))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.node (.var 1) (.var 1))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.free (.opq (.opq (.var 1) (.var 2)) (.var 0)) (.free (.var 1) (.var 1))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0))))]
def I : List Ins := [.nobr, .nobr, .clash, .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clash, .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f (f (f y z) x) (f y y)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2567

/-!
## H2570
Law as stored: x = (((y*y)*((y*x)*y))*((x*z)*x))*y
Program (stored text, orientation law): S(y,x,h1) & S(x,z,h2) => C(<<<y,y>,<h1,y>>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2582 (id H2570, kind mask)
-/
namespace Cert_H2570

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.node (.var 3) (.var 1))) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 1) (.var 0)) (.var 1))) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 1) (.var 0)) (.var 1))) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 5, 8], .clashSub [0, 2, 3, 7, 10], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 7, 10], .clashSub [0, 2, 3, 9, 12], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f (f y x) y)) (f (f x z) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2570

/-!
## H2571
Law as stored: x = y*((x*y)*(x*(y*((z*z)*y))))
Program (stored text, orientation law): S(x,y,h1) & S(<z,z>,y,h2) => C(y,<h1,<x,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:2583 (id H2571, kind mask)
-/
namespace Cert_H2571

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.node (.var 2) (.var 2)), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 2)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.var 0) (.free (.var 1) (.opq (.free (.var 2) (.var 2)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 8], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 9, 11], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f x (f y (f (f z z) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2571

/-!
## H2578
Law as stored: x = y*(x*(y*(y*(z*((x*y)*y)))))
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) & S(z,h2,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:2590 (id H2578, kind mask)
-/
namespace Cert_H2578

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.var 2) (.node (.node (.var 0) (.var 1)) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.var 2) (.opq (.opq (.var 0) (.var 1)) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.node (.var 0) (.var 1)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [1, 2, 3, 4], .clash, .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 10, 11], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 6], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3, 4, 7, 8, 9], .clashSub [0, 1, 3], .clashSub [0, 1, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 3, 7, 8], .split 0 [false], .split 0 [false], .split 1 [false], .split 1 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 8, 9, 12], .clashSub [1, 2, 3, 4, 5, 6, 7, 10, 11, 14], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 10, 11, 14], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 12, 13, 16], .clashSub [0, 1, 3], .clashSub [0, 1, 7, 8, 11], .clashSub [0, 1, 3], .clashSub [0, 1, 5, 6, 7, 9], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f z (f (f x y) y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2578

/-!
## H2594
Law as stored: x = y*(x*((y*y)*(y*((z*x)*y))))
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) => C(y,<x,<<y,y>,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:2605 (id H2594, kind mask)
-/
namespace Cert_H2594

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.free (.var 1) (.var 1)) (.free (.var 1) (.opq (.opq (.var 2) (.var 0)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 9], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f y y) (f y (f (f z x) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2594

/-!
## H2598
Law as stored: x = (((((y*y)*z)*y)*y)*x)*(y*y)
Program (stored text, orientation law): S(<y,y>,z,h1) => C(<<<h1,y>,y>,x>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2609 (id H2598, kind mask)
-/
namespace Cert_H2598

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 1)) (.var 0)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.opq (.free (.var 1) (.var 1)) (.var 2)) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 2, 3], .clash, .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1], .clashSub [1, 3, 5], .clashSub [1, 4, 6], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [1, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) z) y) y) x) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2598

/-!
## H2603
Law as stored: x = ((((y*z)*(w*y))*((x*x)*w))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(w,y,h2) & S(h1,h2,h3) => C(<<h3,<<x,x>,w>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2614 (id H2603, kind mask)
-/
namespace Cert_H2603

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 3), (.var 1), (.var 5)), ((.var 4), (.var 5), (.var 6))], head := ((.node (.node (.var 6) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 3) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.var 2)) (.opq (.var 3) (.var 1))) (.free (.free (.var 0) (.var 0)) (.var 3))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 3) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 3) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 4], .split 3 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 9], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 2, 3, 5, 7, 9], .clashSub [0, 1, 3, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 2, 3, 4, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11, 12], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 7, 9], .clashSub [0, 2, 3, 4, 5, 6, 9, 11], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 9, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 11, 13], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4], .split 0 [false], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 3, 5, 7, 8, 9, 12], .split 3 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 19], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 18, 21], .clashSub [0, 2, 3, 5, 7, 8, 10, 12, 13, 14, 17], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 13], .clashSub [0, 2, 3, 5, 7, 9], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4], .split 0 [false], .split 4 [false], .split 4 [true], .clashSub [0, 1, 2, 3, 5, 7, 8, 9, 14], .split 6 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 21], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 18, 23], .clashSub [0, 2, 3, 5, 7, 8, 10, 12, 13, 14, 19], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 15], .clashSub [0, 2, 3, 5, 7, 9], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 4, 5, 8, 9, 10], .clashSub [0, 1, 2, 3, 9, 10], .br [false, false], .br [false, true], .clashSub [0, 1], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 4], .split 3 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 9], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 2, 3, 5, 7, 9], .clashSub [0, 1, 3, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 3, 5, 9, 10, 11, 12], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3, 7, 8, 9, 10], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 7, 9, 10], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 9, 11, 12], .clashSub [0, 2, 3, 5, 6, 7, 8, 11, 13, 14], .clashSub [1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4], .split 0 [false], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 3, 5, 7, 8, 9, 12], .split 3 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 19], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 18, 21], .clashSub [0, 2, 3, 5, 7, 8, 10, 12, 13, 14, 17], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 13], .clashSub [0, 2, 3, 5, 7, 9], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4], .split 0 [false], .split 4 [false], .split 4 [true], .clashSub [0, 1, 2, 3, 5, 7, 8, 9, 14], .split 6 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 21], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 18, 23], .clashSub [0, 2, 3, 5, 7, 8, 10, 12, 13, 14, 19], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 15], .clashSub [0, 2, 3, 5, 7, 9], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 4, 5, 8, 9, 10, 11], .clashSub [0, 1, 2, 3, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) (f w y)) (f (f x x) w)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2603

/-!
## H2606
Law as stored: x = (((y*(y*(z*x)))*x)*y)*(y*y)
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<<h3,x>,y>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2617 (id H2606, kind mask)
-/
namespace Cert_H2606

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.var 0)) (.var 1)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 0)))) (.var 0)) (.var 1)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 0)))) (.var 0)) (.var 1))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 0))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clash, .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 7], .split 5 [false], .clashSub [0, 2, 6], .clashSub [0, 2, 4, 8], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clash, .clashSub [1, 4, 5, 6, 7], .clashSub [1, 5, 6, 7, 8], .br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 1, 3, 4], .split 1 [true], .clashSub [0, 1, 2], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11, 12], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 7], .split 5 [false], .clashSub [0, 2, 6], .clashSub [0, 2, 4, 8], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .clashSub [1, 4, 5, 6, 7], .clashSub [1, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y (f z x))) x) y) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2606

/-!
## H2616
Law as stored: x = y*((x*(y*x))*((z*y)*(y*y)))
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) => C(y,<<x,h1>,<h2,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2627 (id H2616, kind mask)
-/
namespace Cert_H2616

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.var 4) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.free (.opq (.var 2) (.var 1)) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y x)) (f (f z y) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2616

/-!
## H2617
Law as stored: x = y*(x*(y*((x*y)*((z*x)*y))))
Program (stored text, orientation law): S(x,y,h1) & S(z,x,h2) & S(h2,y,h3) => C(y,<x,<y,<h1,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:2628 (id H2617, kind mask)
-/
namespace Cert_H2617

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 3) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 2) (.var 0)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.opq (.opq (.var 2) (.var 0)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 8], .br [false, false], .clashSub [0, 1, 2, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 8], .clashSub [0, 1, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2, 4, 8], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 10], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7], .split 2 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 7, 8, 9, 11, 12], .clashSub [1, 2, 3, 4, 5, 6, 9, 10, 14], .clashSub [1, 2, 3, 8, 9, 13], .clashSub [0, 1, 4, 5, 7, 8, 12], .clashSub [0, 1, 2, 3, 4, 6, 7], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9], .clashSub [1, 2, 4, 5, 6, 7, 9, 11], .clashSub [1, 2, 3, 5, 6], .br [false, true], .split 0 [false], .split 5 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 9, 11, 12], .clashSub [1, 2, 3, 4, 7, 8, 9, 11, 13, 14], .clashSub [1, 2, 3, 6, 7, 13], .clashSub [0, 1, 3, 5, 6, 12], .split 5 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 7, 8, 9, 11, 13, 14], .clashSub [1, 2, 3, 4, 9, 10, 11, 13, 15, 16], .clashSub [1, 2, 3, 8, 9, 15], .clashSub [0, 1, 4, 5, 7, 8, 14], .clashSub [0, 1, 2, 3, 4, 6, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 10, 11], .clashSub [0, 1, 4, 5, 6, 11, 13], .clashSub [1, 2, 3, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f x y) (f (f z x) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2617

/-!
## H2620
Law as stored: x = ((y*y)*(((y*x)*(y*(y*z)))*x))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) & S(y,h2,h3) => C(<<y,y>,<<h1,h3>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2631 (id H2620, kind mask)
-/
namespace Cert_H2620

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 1) (.var 1)) (.node (.node (.var 3) (.var 5)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 2)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.free (.opq (.var 1) (.var 0)) (.opq (.var 1) (.opq (.var 1) (.var 2)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 8], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 3, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 10], .clashSub [0, 2, 3, 5, 6, 7, 12], .clashSub [0, 1, 2, 3, 10, 11], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 3, 6, 7, 9], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 11, 12], .clashSub [0, 1, 2, 3, 8, 9, 11], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10, 11], .clashSub [0, 1, 2, 3, 10, 11, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f (f y x) (f y (f y z))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2620

/-!
## H2625
Law as stored: x = ((((y*z)*((y*y)*z))*y)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(<y,y>,z,h2) => C(<<<h1,h2>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2636 (id H2625, kind mask)
-/
namespace Cert_H2625

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.node (.var 1) (.var 1)), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 4)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.var 1)) (.var 2))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.opq (.free (.var 1) (.var 1)) (.var 2))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .clash, .split 1 [false], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 2, 3, 4, 5, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11], .clashSub [0, 1], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 5, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 9, 10], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 5, 7, 8, 9, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f (f y y) z)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2625

/-!
## H2629
Law as stored: x = (((y*y)*y)*x)*(y*(y*z))
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<<y,y>,y>,x>,h2,x)
Provenance: runs8/sweep/clause.jsonl:2640 (id H2629, kind mask)
-/
namespace Cert_H2629

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 2))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.var 1) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f y (f y z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2629

/-!
## H2631
Law as stored: x = (y*y)*(y*((x*(z*x))*(y*(w*y))))
Program (stored text, orientation law): S(z,x,h1) & S(w,y,h2) => C(<y,y>,<y,<<x,h1>,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:2642 (id H2631, kind mask)
-/
namespace Cert_H2631

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 4)), ((.var 3), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 1)), (.node (.var 1) (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.node (.var 3) (.var 1))))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.var 1) (.opq (.var 3) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 8, 9], .clashSub [0, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 6], .clashSub [0, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 8, 9, 11], .clashSub [0, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y y) (f y (f (f x (f z x)) (f y (f w y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2631

/-!
## H2638
Law as stored: x = y*((x*(((z*y)*y)*(y*(y*y))))*y)
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(y,<<x,<h2,<y,<y,y>>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2649 (id H2638, kind mask)
-/
namespace Cert_H2638

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 4) (.node (.var 1) (.node (.var 1) (.var 1))))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.node (.var 1) (.node (.var 1) (.var 1))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.opq (.var 2) (.var 1)) (.var 1)) (.free (.var 1) (.free (.var 1) (.var 1))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 5, 7], .clashSub [0, 1, 2, 3, 6, 7, 8, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z y) y) (f y (f y y)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2638

#print axioms Cert_H2558.model
#print axioms Cert_H2564.model
#print axioms Cert_H2567.model
#print axioms Cert_H2570.model
#print axioms Cert_H2571.model
#print axioms Cert_H2578.model
#print axioms Cert_H2594.model
#print axioms Cert_H2598.model
#print axioms Cert_H2603.model
#print axioms Cert_H2606.model
#print axioms Cert_H2616.model
#print axioms Cert_H2617.model
#print axioms Cert_H2620.model
#print axioms Cert_H2625.model
#print axioms Cert_H2629.model
#print axioms Cert_H2631.model
#print axioms Cert_H2638.model

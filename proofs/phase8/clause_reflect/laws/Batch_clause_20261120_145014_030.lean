import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145014_030
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H2422
Law as stored: x = y*((x*((z*(x*y))*(x*(y*y))))*y)
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) => C(y,<<x,<h2,<x,<y,y>>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2437 (id H2422, kind mask)
-/
namespace Cert_H2422

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 4) (.node (.var 0) (.node (.var 1) (.var 1))))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.node (.var 0) (.node (.var 1) (.var 1))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.opq (.var 0) (.var 1))) (.free (.var 0) (.free (.var 1) (.var 1))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 6, 7], .clashSub [1, 2, 3, 5, 7, 8], .clashSub [0, 1, 2, 8, 9], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 8, 9], .clashSub [1, 2, 3, 4, 5, 7, 8, 10], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z (f x y)) (f x (f y y)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2422

/-!
## H2425
Law as stored: x = (((((y*y)*(x*z))*(y*y))*y)*x)*y
Program (stored text, orientation law): S(x,z,h1) => C(<<<<<y,y>,h1>,<y,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2440 (id H2425, kind mask)
-/
namespace Cert_H2425

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 2))) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 2))) (.free (.var 1) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .nobr, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 3, 5], .clashSub [0, 1], .clashSub [0, 3, 4], .clashSub [0, 2, 4, 5], .clashSub [0, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) (f x z)) (f y y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2425

/-!
## H2432
Law as stored: x = ((y*z)*(((y*x)*(y*y))*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<h1,<<h2,<y,y>>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2447 (id H2432, kind mask)
-/
namespace Cert_H2432

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.var 3) (.node (.node (.var 4) (.node (.var 1) (.var 1))) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.opq (.var 1) (.var 0)) (.free (.var 1) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 9], .clashSub [0, 2, 3, 7, 8, 9, 11], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 9], .clashSub [0, 2, 3, 4, 5, 9, 10, 11], .br [false, false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f (f y x) (f y y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2432

/-!
## H2438
Law as stored: x = ((y*(((x*x)*z)*y))*(y*x))*y
Program (stored text, orientation law): S(y,x,h1) => C(<<y,<<<x,x>,z>,y>>,h1>,y,x)
Provenance: runs8/sweep/clause.jsonl:2453 (id H2438, kind mask)
-/
namespace Cert_H2438

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.var 2)) (.var 1))) (.var 3)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.var 2)) (.var 1))) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.free (.var 0) (.var 0)) (.var 2)) (.var 1))) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 2, 3], .clashSub [0, 1, 2], .nobr, .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f x x) z) y)) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2438

/-!
## H2442
Law as stored: x = ((y*(y*z))*((y*y)*x))*(y*z)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(y,z,h3) => C(<h2,<<y,y>,x>>,h3,x)
Provenance: runs8/sweep/clause.jsonl:2457 (id H2442, kind mask)
-/
namespace Cert_H2442

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.var 4) (.node (.node (.var 1) (.var 1)) (.var 0))), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.node (.var 1) (.var 1)) (.var 0))) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.free (.var 1) (.var 1)) (.var 0)))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .br [false, true], .clashSub [0, 1, 7], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .br [true, false], .clashSub [0, 5, 6], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .br [true, false], .clashSub [0, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y z)) (f (f y y) x)) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2442

/-!
## H2443
Law as stored: x = ((((y*z)*y)*((y*y)*(y*x)))*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<<<h1,y>,<<y,y>,h2>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2458 (id H2443, kind mask)
-/
namespace Cert_H2443

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 4))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 0)))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 0)))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 7, 8], .clashSub [0, 2, 3, 5, 9, 10], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 1, 2, 5, 6, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 9, 10, 11], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [0, 1, 2, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f (f y y) (f y x))) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2443

/-!
## H2444
Law as stored: x = y*((x*(y*y))*((z*x)*y))
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) => C(y,<<x,<y,y>>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:2459 (id H2444, kind mask)
-/
namespace Cert_H2444

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.node (.var 2) (.var 0)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 1) (.var 1))) (.opq (.opq (.var 2) (.var 0)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.clash, .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y y)) (f (f z x) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2444

/-!
## H2448
Law as stored: x = y*((x*((x*(z*y))*(y*x)))*y)
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) & S(y,x,h3) => C(y,<<x,<h2,h3>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2463 (id H2448, kind mask)
-/
namespace Cert_H2448

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 4) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 0) (.node (.var 2) (.var 1))) (.node (.var 1) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 0) (.opq (.var 2) (.var 1))) (.opq (.var 1) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6], .br [false, true], .split 5 [false], .split 1 [false], .split 6 [false], .clashSub [0, 1, 4, 5, 11], .clashSub [0, 1, 3, 6, 7, 13], .split 0 [false], .clashSub [0, 1, 2, 6, 7, 9, 10, 11, 13], .clashSub [1, 2, 3, 4, 8, 9, 11, 12, 13, 15], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 4, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f x (f z y)) (f y x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2448

/-!
## H2450
Law as stored: x = (((y*(y*y))*(y*y))*((x*z)*x))*y
Program (stored text, orientation law): S(x,z,h1) => C(<<<y,<y,y>>,<y,y>>,<h1,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2465 (id H2450, kind mask)
-/
namespace Cert_H2450

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.node (.var 1) (.var 1))) (.node (.var 3) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.free (.var 1) (.var 1))) (.free (.var 1) (.var 1))) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .clash, .clashSub [0, 1], .clashSub [0, 1, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y y)) (f y y)) (f (f x z) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2450

/-!
## H2455
Law as stored: x = ((y*z)*((x*(y*(x*y)))*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) & S(y,h2,h3) => C(<h1,<<x,h3>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2470 (id H2455, kind mask)
-/
namespace Cert_H2455

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 3) (.node (.node (.var 0) (.var 5)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.node (.var 1) (.node (.var 0) (.var 1)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 0) (.opq (.var 1) (.opq (.var 0) (.var 1)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 2 [true], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12], .clashSub [0, 2, 3, 4], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 7], .split 1 [true], .split 1 [true], .split 0 [false], .clashSub [0, 1, 3, 7, 8, 9], .clashSub [0, 2, 3, 5, 9, 10, 11], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 7, 11, 12, 13], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 7, 11, 12, 13], .clashSub [0, 2, 3, 5, 6, 7, 9, 13, 14, 15], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, false], .split 1 [true], .split 1 [true], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 9], .split 4 [true], .clashSub [0, 1, 3, 4, 5, 6, 10, 11, 12], .split 0 [false], .split 5 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5, 7, 9, 10, 11, 12, 16, 17, 18], .split 1 [false], .clashSub [0, 1, 3, 4, 7, 9, 10, 11, 12, 16, 17, 18], .clashSub [0, 2, 3, 5, 6, 9, 11, 12, 13, 14, 18, 19, 20], .split 0 [false], .split 5 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 10, 11], .split 5 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 10, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12], .clashSub [0, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14], .split 2 [false], .split 3 [false], .clashSub [0, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15], .split 3 [false], .split 4 [true], .clashSub [0, 6, 8, 9, 10, 11, 17, 18, 19], .split 0 [false], .split 5 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5, 12, 14, 15, 16, 17, 23, 24, 25], .split 1 [false], .clashSub [0, 1, 3, 4, 12, 14, 15, 16, 17, 23, 24, 25], .clashSub [0, 2, 3, 5, 6, 14, 16, 17, 18, 19, 25, 26, 27], .clashSub [0, 2, 7, 9, 10, 11, 12, 18, 19, 20], .clashSub [0, 2, 3, 5, 6, 7, 8, 11, 12, 13, 14, 16], .br [false, false], .br [false, true], .split 2 [true], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .split 1 [true], .clashSub [0, 4, 5, 6, 7, 8, 10, 11], .split 0 [false], .split 1 [true], .clashSub [0, 1, 2, 9, 10, 11], .split 4 [false], .clashSub [0, 4, 5, 6], .split 0 [false], .split 2 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 2, 3, 7, 8, 10, 11, 18, 19, 20], .split 1 [false], .clashSub [0, 1, 3, 7, 10, 11, 18, 19, 20], .clashSub [0, 2, 3, 5, 9, 12, 13, 20, 21, 22], .split 1 [false], .clashSub [0, 1, 3, 4, 11, 12, 13], .clashSub [0, 2, 3, 5, 6, 13, 14, 15], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, false], .split 1 [true], .split 1 [true], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 9, 10], .split 4 [false], .clashSub [0, 1, 3, 4, 5, 6, 10, 11, 12, 13], .clashSub [0, 2, 3, 5, 6, 7, 8, 12, 13, 14, 15], .split 0 [false], .split 5 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 10, 11], .split 5 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 10, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 11, 12], .split 7 [false], .clashSub [0, 1, 3, 4, 5, 6, 12, 13, 14, 15], .clashSub [0, 2, 3, 5, 6, 7, 8, 14, 15, 16, 17]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f x (f y (f x y))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2455

/-!
## H2463
Law as stored: x = (((y*y)*(x*z))*(y*((y*y)*x)))*y
Program (stored text, orientation law): S(x,z,h1) => C(<<<y,y>,h1>,<y,<<y,y>,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2476 (id H2463, kind mask)
-/
namespace Cert_H2463

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 2))) (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 2))) (.free (.var 1) (.free (.free (.var 1) (.var 1)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .nobr, .clashSub [0, 2], .clashSub [0, 1], .clashSub [0, 4], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f x z)) (f y (f (f y y) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2463

/-!
## H2464
Law as stored: x = y*(x*(y*(y*((z*w)*y))))
Program (stored text, orientation law): S(z,w,h1) & S(h1,y,h2) => C(y,<x,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:2477 (id H2464, kind mask)
-/
namespace Cert_H2464

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 2) (.var 3)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f y (f y (f (f z w) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2464

/-!
## H2465
Law as stored: x = y*((x*x)*((y*x)*(y*((x*z)*y))))
Program (stored text, orientation law): S(y,x,h1) & S(x,z,h2) & S(h2,y,h3) => C(y,<<x,x>,<h1,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:2478 (id H2465, kind mask)
-/
namespace Cert_H2465

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 3) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.opq (.var 1) (.var 0)) (.free (.var 1) (.opq (.opq (.var 0) (.var 2)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 7], .clashSub [1, 2, 4, 5, 6, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [1, 2, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 9], .clashSub [1, 2, 4, 5, 6, 11], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 9], .clashSub [0, 1, 2, 3, 4, 6, 10, 11], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9, 10], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 10, 11, 12], .clashSub [0, 1, 3, 4, 5, 11, 13, 14], .clashSub [0, 1, 2, 4], .split 3 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 2, 4, 5, 8], .clashSub [0, 1, 2, 3, 4, 6, 11, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x x) (f (f y x) (f y (f (f x z) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2465

/-!
## H2467
Law as stored: x = y*(x*(y*((y*y)*((z*y)*y))))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(y,<x,<y,<<y,y>,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:2480 (id H2467, kind mask)
-/
namespace Cert_H2467

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.free (.var 1) (.var 1)) (.opq (.opq (.var 2) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 4, 8], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f y y) (f (f z y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2467

/-!
## H2475
Law as stored: x = (y*y)*(((x*z)*(x*(z*z)))*(z*z))
Program (stored text, orientation law): S(x,z,h1) => C(<y,y>,<<h1,<x,<z,z>>>,<z,z>>,x)
Provenance: runs8/sweep/clause.jsonl:2488 (id H2475, kind mask)
-/
namespace Cert_H2475

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 3) (.node (.var 0) (.node (.var 2) (.var 2)))) (.node (.var 2) (.var 2))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.node (.var 2) (.var 2)))) (.node (.var 2) (.var 2))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.opq (.var 0) (.var 2)) (.free (.var 0) (.free (.var 2) (.var 2)))) (.free (.var 2) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 5], .clashSub [0, 4], .clashSub [1, 2], .split 0 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 2, 4, 5, 8], .clashSub [0, 7], .clashSub [1, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f (f x z) (f x (f z z))) (f z z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2475

/-!
## H2476
Law as stored: x = (((((y*y)*z)*x)*(y*x))*y)*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<<<y,y>,z>,x>,h1>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2489 (id H2476, kind mask)
-/
namespace Cert_H2476

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 3)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 0)) (.node (.var 1) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.var 0)) (.opq (.var 1) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 3, 4, 5, 6, 7], .clashSub [0, 2, 4, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) z) x) (f y x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2476

/-!
## H2482
Law as stored: x = y*((x*(((z*w)*x)*x))*((y*y)*y))
Program (stored text, orientation law): S(z,w,h1) & S(h1,x,h2) & S(h2,x,h3) => C(y,<<x,h3>,<<y,y>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2495 (id H2482, kind mask)
-/
namespace Cert_H2482

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 0), (.var 5)), ((.var 5), (.var 0), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 6)) (.node (.node (.var 1) (.var 1)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 3)) (.var 0)) (.var 0))) (.node (.node (.var 1) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.opq (.var 2) (.var 3)) (.var 0)) (.var 0))) (.free (.free (.var 1) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 0)))), (.var (.opq (.node (.node (.node (.var 2) (.var 3)) (.var 0)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 9, 10, 11, 13], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 9, 10, 11, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f (f z w) x) x)) (f (f y y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2482

/-!
## H2485
Law as stored: x = y*((x*z)*((y*(x*x))*(z*z)))
Program (stored text, orientation law): S(x,z,h1) => C(y,<h1,<<y,<x,x>>,<z,z>>>,x)
Provenance: runs8/sweep/clause.jsonl:2498 (id H2485, kind mask)
-/
namespace Cert_H2485

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.var 1), (.node (.var 3) (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 2)) (.free (.free (.var 1) (.free (.var 0) (.var 0))) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x z) (f (f y (f x x)) (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2485

/-!
## H2492
Law as stored: x = ((((((y*x)*x)*z)*y)*x)*y)*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,x,h2) & S(h2,z,h3) => C(<<<h3,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2505 (id H2492, kind mask)
-/
namespace Cert_H2492

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 0)) (.var 2)) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.opq (.var 1) (.var 0)) (.var 0)) (.var 2)) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 0)))), (.var (.opq (.node (.node (.node (.var 1) (.var 0)) (.var 0)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 3, 4, 5, 7, 8, 9], .clashSub [0, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 7], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10], .clashSub [0, 2, 3, 5, 6, 7, 9, 10, 11, 12], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 6, 7, 9, 10, 11, 12], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 11, 12], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 3, 4, 5, 6, 7, 8], .clashSub [0, 3, 4, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 6, 8], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [0, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 8, 10], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 2, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 3, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 6, 7, 9, 10], .clashSub [0, 1, 2, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f (f y x) x) z) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2492

#print axioms Cert_H2422.model
#print axioms Cert_H2425.model
#print axioms Cert_H2432.model
#print axioms Cert_H2438.model
#print axioms Cert_H2442.model
#print axioms Cert_H2443.model
#print axioms Cert_H2444.model
#print axioms Cert_H2448.model
#print axioms Cert_H2450.model
#print axioms Cert_H2455.model
#print axioms Cert_H2463.model
#print axioms Cert_H2464.model
#print axioms Cert_H2465.model
#print axioms Cert_H2467.model
#print axioms Cert_H2475.model
#print axioms Cert_H2476.model
#print axioms Cert_H2482.model
#print axioms Cert_H2485.model
#print axioms Cert_H2492.model

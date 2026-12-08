import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145115_034
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H2737
Law as stored: x = y*((x*(((z*x)*y)*(x*y)))*y)
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) & S(x,y,h3) => C(y,<<x,<h2,h3>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2747 (id H2737, kind mask)
-/
namespace Cert_H2737

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 4) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 0)) (.var 1)) (.node (.var 0) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.opq (.var 2) (.var 0)) (.var 1)) (.opq (.var 0) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 5, 6], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 10], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 5, 6], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7, 8, 10], .clashSub [1, 2, 4, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z x) y) (f x y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2737

/-!
## H2741
Law as stored: x = y*((x*(((z*y)*(x*y))*(y*x)))*y)
Program (stored text, orientation law): S(z,y,h1) & S(x,y,h2) & S(y,x,h3) => C(y,<<x,<<h1,h2>,h3>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2751 (id H2741, kind mask)
-/
namespace Cert_H2741

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 3) (.var 4)) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 1))) (.node (.var 1) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.opq (.var 2) (.var 1)) (.opq (.var 0) (.var 1))) (.opq (.var 1) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 4, 5], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 4, 5, 7], .br [false, true], .split 1 [false], .clashSub [0, 2, 3, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z y) (f x y)) (f y x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2741

/-!
## H2742
Law as stored: x = (((y*x)*z)*((x*(y*y))*x))*(y*y)
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) & S(x,<y,y>,h3) => C(<h2,<h3,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2752 (id H2742, kind mask)
-/
namespace Cert_H2742

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 0), (.node (.var 1) (.var 1)), (.var 5))], head := ((.node (.var 4) (.node (.var 5) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.free (.opq (.var 0) (.free (.var 1) (.var 1))) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .br [false, false], .split 2 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 3], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 8], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 11, 13], .clashSub [0, 2, 3, 4, 13, 15], .clashSub [0, 2, 3, 12, 14], .clashSub [1, 3, 5, 6, 10, 12], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 11, 13], .clashSub [0, 2, 3, 4, 13, 15], .clashSub [0, 2, 3, 12, 14], .clashSub [1, 3, 4, 6, 10, 11, 12, 13], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 13, 15], .clashSub [0, 2, 3, 4, 15, 17], .clashSub [0, 2, 3, 14, 16], .clashSub [1, 3, 5, 6, 8, 12, 13, 14, 15], .clashSub [1, 2, 3, 4], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .br [false, false], .split 2 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 3], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .split 8 [false], .clashSub [0, 2, 8, 10], .clashSub [0, 2, 4, 10, 12], .clashSub [1, 2, 3, 4], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .br [false, false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .br [false, true], .split 2 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 3], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 10], .clashSub [0, 2, 3, 4, 6, 12], .clashSub [0, 2, 3, 5, 11], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 4, 6, 12], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 5, 10], .clashSub [0, 2, 3, 4, 9], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 10], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 21], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 20], .split 0 [true], .clashSub [0, 1, 3, 4, 6, 8, 14], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 9, 11, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 8, 10, 11, 13, 15, 21], .clashSub [0, 2, 3, 7, 14], .split 0 [false], .clashSub [0, 1, 3, 7, 8, 10, 12, 13, 15, 17, 23], .clashSub [0, 2, 3, 5, 9, 10, 12, 14, 15, 17, 19, 25], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .br [false, true], .split 2 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 3], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 12], .clashSub [0, 2, 3, 4, 6, 14], .clashSub [0, 2, 3, 5, 13], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 4, 6, 14], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 5, 10], .clashSub [0, 2, 3, 4, 9], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 10], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 23], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 22], .split 0 [true], .clashSub [0, 1, 3, 4, 6, 8, 16], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 9, 11, 19], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 9, 11, 12, 14, 16, 24], .clashSub [0, 2, 3, 8, 15], .split 0 [false], .clashSub [0, 1, 3, 8, 9, 11, 13, 14, 16, 18, 26], .clashSub [0, 2, 3, 5, 10, 11, 13, 15, 16, 18, 20, 28], .clashSub [1, 6, 8, 9, 11, 12, 14, 16, 17, 18, 20, 22, 23, 24]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y x) z) (f (f x (f y y)) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2742

/-!
## H2744
Law as stored: x = (((y*(x*z))*((x*x)*(x*y)))*y)*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(x,y,h3) => C(<<h2,<<x,x>,h3>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2754 (id H2744, kind mask)
-/
namespace Cert_H2744

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.var 4) (.node (.node (.var 0) (.var 0)) (.var 5))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.node (.var 0) (.var 0)) (.node (.var 0) (.var 1)))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.free (.free (.var 0) (.var 0)) (.opq (.var 0) (.var 1)))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 5, 6, 7], .br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f x z)) (f (f x x) (f x y))) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2744

/-!
## H2747
Law as stored: x = y*((z*y)*(x*(y*y)))
Program (stored text, orientation law): S(z,y,h1) => C(y,<h1,<x,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2757 (id H2747, kind mask)
-/
namespace Cert_H2747

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 2) (.var 1)) (.free (.var 0) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clash, .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f z y) (f x (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2747

/-!
## H2754
Law as stored: x = (y*y)*((x*(z*x))*((y*y)*y))
Program (stored text, orientation law): S(z,x,h1) => C(<y,y>,<<x,h1>,<<y,y>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2764 (id H2754, kind mask)
-/
namespace Cert_H2754

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.var 3)) (.node (.node (.var 1) (.var 1)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.node (.var 1) (.var 1)) (.var 1))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.free (.var 1) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 5], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 7], .clashSub [0, 4, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f z x)) (f (f y y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2754

/-!
## H2762
Law as stored: x = ((y*x)*((((x*z)*(x*z))*y)*x))*y
Program (stored text, orientation law): S(y,x,h1) & S(x,z,h2) & S(x,z,h3) => C(<h1,<<<h2,h3>,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2772 (id H2762, kind mask)
-/
namespace Cert_H2762

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 0), (.var 2), (.var 5))], head := ((.node (.var 3) (.node (.node (.node (.var 4) (.var 5)) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 0)) (.node (.node (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 2))) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 0)) (.free (.free (.free (.opq (.var 0) (.var 2)) (.opq (.var 0) (.var 2))) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 3], .br [true, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 10, 11], .clashSub [0, 1, 2, 11], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 1, 2, 4, 6, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 3], .br [true, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 6, 7, 10, 11], .split 0 [false], .clashSub [0, 1, 3, 4, 8, 9, 12, 13], .clashSub [0, 2, 3, 4, 5, 6, 10, 11], .clashSub [0, 1, 2, 3, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y x) (f (f (f (f x z) (f x z)) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2762

/-!
## H2772
Law as stored: x = (((((y*y)*z)*(y*y))*(y*x))*x)*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<<<y,y>,z>,<y,y>>,h1>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2782 (id H2772, kind mask)
-/
namespace Cert_H2772

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 1))) (.var 3)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 1))) (.node (.var 1) (.var 0))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.free (.var 1) (.var 1))) (.opq (.var 1) (.var 0))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5], .clashSub [0, 1], .clashSub [0, 1, 3], .nobr, .clashSub [0, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 2, 3, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) z) (f y y)) (f y x)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2772

/-!
## H2788
Law as stored: x = ((((y*z)*y)*(x*x))*y)*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,y>,<x,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2798 (id H2788, kind mask)
-/
namespace Cert_H2788

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.node (.var 0) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 0) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.var 0) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 3, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 3, 4, 5], .clashSub [0, 2, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f x x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2788

/-!
## H2789
Law as stored: x = (((y*(y*z))*y)*((x*w)*x))*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(x,w,h3) => C(<<h2,y>,<h3,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2799 (id H2789, kind mask)
-/
namespace Cert_H2789

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 0), (.var 3), (.var 6))], head := ((.node (.node (.var 5) (.var 1)) (.node (.var 6) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)) (.node (.node (.var 0) (.var 3)) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1)) (.free (.opq (.var 0) (.var 3)) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 0) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 3, 4, 5, 6], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .clashSub [1, 7, 8, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [1, 9, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y (f y z)) y) (f (f x w) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2789

/-!
## H2790
Law as stored: x = ((y*(x*z))*(((x*x)*y)*(x*y)))*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(x,y,h3) => C(<h2,<<<x,x>,y>,h3>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2800 (id H2790, kind mask)
-/
namespace Cert_H2790

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.var 4) (.node (.node (.node (.var 0) (.var 0)) (.var 1)) (.var 5))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.node (.node (.var 0) (.var 0)) (.var 1)) (.node (.var 0) (.var 1)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.free (.free (.free (.var 0) (.var 0)) (.var 1)) (.opq (.var 0) (.var 1))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [0, 1], .clashSub [0, 1, 2, 4, 5, 6], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 6, 7, 8], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 6, 7, 8, 9, 10], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 6, 7], .split 1 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f x z)) (f (f (f x x) y) (f x y))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2790

/-!
## H2799
Law as stored: x = y*((x*(y*(z*(x*z))))*y)
Program (stored text, orientation law): S(x,z,h1) & S(z,h1,h2) & S(y,h2,h3) => C(y,<<x,h3>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2809 (id H2799, kind mask)
-/
namespace Cert_H2799

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 2))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 2))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 2))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clash, .clashSub [0, 1, 2, 3], .split 5 [false], .clashSub [0, 5, 6, 7], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 8, 9, 10, 12, 13, 14], .clashSub [1, 2, 3, 7, 8, 14, 15, 16], .split 0 [false], .clashSub [0, 2, 3, 7, 8, 9, 14, 15, 16], .clashSub [0, 1, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 10, 11, 12, 14, 15, 16], .clashSub [1, 2, 3, 9, 10, 16, 17, 18], .split 0 [false], .clashSub [0, 2, 3, 9, 10, 11, 16, 17, 18], .clashSub [0, 1, 4, 5], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 10, 11, 12, 14, 15, 16], .clashSub [1, 2, 3, 9, 10, 16, 17, 18], .split 0 [false], .clashSub [0, 2, 3, 9, 10, 11, 16, 17, 18], .clashSub [0, 1, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9, 10, 12, 13, 14, 16, 17, 18], .clashSub [1, 2, 3, 11, 12, 18, 19, 20], .split 0 [false], .clashSub [0, 2, 3, 11, 12, 13, 18, 19, 20], .clashSub [0, 1, 4, 5], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 10, 11, 12, 14, 15, 16], .clashSub [1, 2, 3, 9, 10, 16, 17, 18], .split 0 [false], .clashSub [0, 2, 3, 9, 10, 11, 16, 17, 18], .clashSub [0, 1, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9, 10, 12, 13, 14, 16, 17, 18], .clashSub [1, 2, 3, 11, 12, 18, 19, 20], .split 0 [false], .clashSub [0, 2, 3, 11, 12, 13, 18, 19, 20], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12], .clashSub [1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14], .clashSub [0, 1, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [0, 1, 2, 4, 5, 6, 8, 9], .br [false, true], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3], .split 8 [false], .clashSub [0, 1, 2, 3, 5, 6, 8, 9], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 7, 8, 9, 11, 12, 13, 14, 15], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 15, 16, 17, 19], .clashSub [1, 2, 3, 4, 5, 17, 18, 19, 21], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 13, 14, 15, 17, 18, 19, 20, 21], .clashSub [0, 1, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 9, 10, 11, 13, 14, 15, 16, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 17, 18, 19, 21], .clashSub [1, 2, 3, 5, 6, 7, 8, 10, 11, 15, 16, 17, 19, 20, 22, 23], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15, 16, 17, 19, 20, 21, 22, 23], .clashSub [0, 1, 4, 5], .split 0 [false], .split 2 [false], .clashSub [0, 1, 9, 10, 11, 13, 14, 15, 16, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 17, 18, 19, 21], .clashSub [1, 2, 3, 4, 5, 19, 20, 21, 23], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 15, 16, 17, 19, 20, 21, 22, 23], .clashSub [0, 1, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 7, 11, 12, 13, 15, 16, 17, 18, 19], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 19, 20, 21, 23], .clashSub [1, 2, 3, 5, 6, 7, 8, 11, 12, 13, 17, 18, 19, 21, 22, 24, 25], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 17, 18, 19, 21, 22, 23, 24, 25], .clashSub [0, 1, 4, 5], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 9, 10, 11, 13, 14, 15, 16, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 17, 18, 19, 21], .clashSub [1, 2, 3, 4, 5, 19, 20, 21, 23], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 15, 16, 17, 19, 20, 21, 22, 23], .clashSub [0, 1, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 11, 12, 13, 15, 16, 17, 18, 19], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 19, 20, 21, 23], .clashSub [1, 2, 3, 4, 5, 21, 22, 23, 25], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 18, 19, 21, 22, 23, 24, 25], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y (f z (f x z)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2799

/-!
## H2801
Law as stored: x = (((((y*y)*z)*(y*y))*y)*x)*(y*w)
Program (stored text, orientation law): S(<y,y>,z,h1) & S(y,w,h2) => C(<<<h1,<y,y>>,y>,x>,h2,x)
Provenance: runs8/sweep/clause.jsonl:2811 (id H2801, kind mask)
-/
namespace Cert_H2801

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 2), (.var 4)), ((.var 1), (.var 3), (.var 5))], head := ((.node (.node (.node (.var 4) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)) (.node (.var 1) (.var 3)))
def m0 : MTm := (.free (.free (.free (.opq (.free (.var 1) (.var 1)) (.var 2)) (.free (.var 1) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 3))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 2)))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .br [false, false], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 2, 3, 5, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 3, 5, 6, 9], .br [false, false], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 2, 3, 4, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [0, 2, 3, 4, 5, 7, 8, 10], .clashSub [0, 2, 3, 5, 6], .br [false, true], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 10, 12], .clashSub [0, 2, 5, 12, 14], .clashSub [0, 4, 11, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f (f y y) z) (f y y)) y) x) (f y w) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2801

/-!
## H2803
Law as stored: x = ((y*y)*((x*((z*z)*w))*x))*y
Program (stored text, orientation law): S(x,<<z,z>,w>,h1) => C(<<y,y>,<h1,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2813 (id H2803, kind mask)
-/
namespace Cert_H2803

def P : Program := [{ prem := [((.var 0), (.node (.node (.var 2) (.var 2)) (.var 3)), (.var 4))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 2) (.var 2)) (.var 3))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.free (.free (.var 2) (.var 2)) (.var 3))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.node (.node (.var 2) (.var 2)) (.var 3)))))]
def I : List Ins := [.clash, .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 7], .clashSub [0, 2, 3, 9], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y y) (f (f x (f (f z z) w)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2803

/-!
## H2809
Law as stored: x = (((y*((x*y)*z))*((x*x)*x))*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(h1,z,h2) & S(y,h2,h3) => C(<<h3,<<x,x>,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2819 (id H2809, kind mask)
-/
namespace Cert_H2809

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.node (.node (.var 0) (.var 0)) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 2))) (.node (.node (.var 0) (.var 0)) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.opq (.var 0) (.var 1)) (.var 2))) (.free (.free (.var 0) (.var 0)) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 2 [false], .clashSub [0, 1, 5, 6, 7], .clashSub [0, 2, 3, 7, 8, 9], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 6, 8], .split 2 [false], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 2, 3, 4, 5, 8], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 8 [false], .clashSub [0, 1, 2, 3, 5, 6, 9, 11], .clashSub [0, 2, 3, 4, 5, 7, 8, 11, 13], .clashSub [0, 1, 2, 3, 6, 7, 8, 9, 11], .br [false, false], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 9, 10], .clashSub [0, 1, 2, 3, 10, 11], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 10, 11], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 11, 12], .clashSub [0, 1, 2, 3, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f x y) z)) (f (f x x) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2809

/-!
## H2810
Law as stored: x = (y*y)*(((x*x)*(z*((y*y)*x)))*y)
Program (stored text, orientation law): S(<y,y>,x,h1) & S(z,h1,h2) => C(<y,y>,<<<x,x>,h2>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2820 (id H2810, kind mask)
-/
namespace Cert_H2810

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.node (.var 0) (.var 0)) (.var 4)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 0) (.var 0)) (.node (.var 2) (.node (.node (.var 1) (.var 1)) (.var 0)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.free (.var 0) (.var 0)) (.opq (.var 2) (.opq (.free (.var 1) (.var 1)) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.node (.var 1) (.var 1)) (.var 0)))))]
def I : List Ins := [.split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5], .clashSub [1, 2, 3, 5, 7, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 7], .clashSub [1, 2, 4, 5, 7, 9], .clashSub [0, 1, 3, 4], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5], .clashSub [1, 2, 3, 5, 7, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 7], .clashSub [1, 2, 4, 5, 7, 9], .clashSub [0, 1, 3, 4], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5], .clashSub [1, 2, 3, 5, 7, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 7], .clashSub [1, 2, 4, 5, 7, 9], .clashSub [0, 1, 3, 4], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 6], .split 0 [false], .split 0 [true], .clashSub [0, 1, 4, 5, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5], .clashSub [1, 2, 3, 5, 6, 7, 10, 11, 14], .split 0 [false], .clashSub [0, 2, 3, 5, 7], .clashSub [1, 2, 4, 5, 7, 9], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 10], .clashSub [1, 2, 4, 5, 8, 9, 12], .br [false, false], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [0, 2, 3, 4, 6, 8], .clashSub [0, 1, 2, 4, 5, 7, 9], .clashSub [0, 2, 3, 5, 6, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f (f x x) (f z (f (f y y) x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2810

/-!
## H2811
Law as stored: x = y*((x*(((y*z)*y)*x))*(y*y))
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) & S(h2,x,h3) => C(y,<<x,h3>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2821 (id H2811, kind mask)
-/
namespace Cert_H2811

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.opq (.var 1) (.var 2)) (.var 1)) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f y z) y) x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2811

#print axioms Cert_H2737.model
#print axioms Cert_H2741.model
#print axioms Cert_H2742.model
#print axioms Cert_H2744.model
#print axioms Cert_H2747.model
#print axioms Cert_H2754.model
#print axioms Cert_H2762.model
#print axioms Cert_H2772.model
#print axioms Cert_H2788.model
#print axioms Cert_H2789.model
#print axioms Cert_H2790.model
#print axioms Cert_H2799.model
#print axioms Cert_H2801.model
#print axioms Cert_H2803.model
#print axioms Cert_H2809.model
#print axioms Cert_H2810.model
#print axioms Cert_H2811.model

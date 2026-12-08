import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144633_022
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H1738
Law as stored: x = y*(x*((z*y)*((w*x)*(y*y))))
Program (stored text, orientation law): S(z,y,h1) & S(w,x,h2) => C(y,<x,<h1,<h2,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1763 (id H1738, kind mask)
-/
namespace Cert_H1738

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 0), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 4) (.node (.var 5) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.node (.var 3) (.var 0)) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 2) (.var 1)) (.free (.opq (.var 3) (.var 0)) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 3) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 1 [true], .clashSub [0, 2, 3], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [1, 2, 3, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9], .clashSub [1, 2, 4, 5, 7, 8, 10, 11], .clashSub [0, 1, 2, 3, 5], .split 1 [true], .clashSub [0, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 2, 5, 6, 7, 8, 10], .clashSub [1, 2, 4, 7, 8, 9, 10, 12], .clashSub [0, 1], .split 1 [true], .clashSub [0, 2, 3], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [1, 2, 3, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9], .clashSub [1, 2, 4, 5, 7, 8, 10, 11], .clashSub [0, 1, 2, 3, 7], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 9], .split 1 [false], .clashSub [0, 2, 4, 5, 6, 7, 8, 11, 12], .clashSub [1, 2, 4, 6, 7, 8, 9, 10, 13, 14], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 11], .clashSub [1, 2, 3, 5, 6, 8, 9, 13], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 13], .clashSub [1, 2, 4, 5, 7, 8, 10, 11, 15], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .split 2 [true], .clashSub [0, 3, 4, 5, 6, 10], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 14], .clashSub [1, 2, 3, 5, 6, 9, 10, 11, 12, 16], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 9, 10, 11, 12, 16], .clashSub [1, 2, 4, 5, 7, 8, 11, 12, 13, 14, 18], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7, 13], .clashSub [1, 2, 3, 5, 6, 8, 9, 15], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 15], .clashSub [1, 2, 4, 5, 7, 8, 10, 11, 17], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 8], .split 4 [false], .clashSub [0, 5, 6, 7, 8, 14], .split 1 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 8, 9, 10, 11, 12, 15, 18], .clashSub [1, 2, 3, 5, 6, 10, 11, 12, 13, 14, 17, 20], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 10, 11, 12, 13, 14, 17, 20], .clashSub [1, 2, 4, 5, 7, 8, 12, 13, 14, 15, 16, 19, 22]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f (f z y) (f (f w x) (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1738

/-!
## H1739
Law as stored: x = y*(x*(((y*x)*(z*x))*(y*y)))
Program (stored text, orientation law): S(y,x,h1) & S(z,x,h2) => C(y,<x,<<h1,h2>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:1764 (id H1739, kind mask)
-/
namespace Cert_H1739

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 0), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.node (.var 3) (.var 4)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.free (.opq (.var 1) (.var 0)) (.opq (.var 2) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 7], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6, 7, 11], .br [false, false], .split 2 [false], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f (f y x) (f z x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1739

/-!
## H1754
Law as stored: x = y*(((x*x)*((z*y)*(x*(y*x))))*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) & S(x,h2,h3) => C(y,<<<x,x>,<h1,h3>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1779 (id H1754, kind mask)
-/
namespace Cert_H1754

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.node (.var 0) (.var 0)) (.node (.var 3) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.node (.var 1) (.var 0))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.free (.var 0) (.var 0)) (.free (.opq (.var 2) (.var 1)) (.opq (.var 0) (.opq (.var 1) (.var 0))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 14], .clashSub [1, 2, 3, 5, 6, 8, 9, 10, 13, 14, 15, 16], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 15, 16], .clashSub [1, 2, 4, 5, 7, 8, 11, 12, 13, 15, 16, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 9, 10, 13, 14, 15], .clashSub [1, 2, 3, 7, 8, 10, 11, 12, 15, 16, 17, 18], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11, 12, 15, 16, 17, 18], .clashSub [1, 2, 4, 5, 9, 10, 13, 14, 15, 17, 18, 19], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 11, 12, 13, 14], .clashSub [1, 2, 4, 5, 6, 8, 9, 10, 13, 14, 15, 16], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 11, 12, 13, 14], .clashSub [1, 2, 3, 4, 5, 8, 9, 10, 13, 14, 15, 16], .clashSub [0, 1, 4, 5], .clashSub [1, 2, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 2, 3, 8], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .split 1 [true], .clashSub [0, 4, 5, 6, 7, 8, 9, 10], .split 3 [false], .split 0 [false], .clashSub [0, 1, 3, 9, 10, 11, 13], .clashSub [1, 2, 3, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 6, 8], .clashSub [0, 1, 2, 6, 7, 9], .clashSub [1, 2, 3, 5], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 1, 2, 3, 4, 5], .split 5 [false], .clashSub [0, 3, 4, 7], .split 4 [false], .split 3 [false], .clashSub [0, 1, 3, 4, 7, 8, 11], .clashSub [1, 2, 3, 5, 6, 9, 10, 13], .clashSub [1, 2, 4, 5, 8, 9, 12], .br [false, true], .split 0 [false], .split 3 [false], .split 3 [false], .clashSub [0, 4, 5, 8], .clashSub [1, 3, 4, 5, 6, 7, 9, 10, 11, 13], .clashSub [0, 1, 4, 5, 6, 7, 8, 10, 12], .clashSub [1, 2, 3, 4, 5, 7, 8, 9, 11], .clashSub [0, 1, 2, 3, 4, 6, 10], .clashSub [0, 1, 2, 6, 7, 11], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x x) (f (f z y) (f x (f y x)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1754

/-!
## H1769
Law as stored: x = y*(y*(x*(((y*x)*y)*(z*y))))
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) & S(z,y,h3) => C(y,<y,<x,<h2,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:1794 (id H1769, kind mask)
-/
namespace Cert_H1769

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 4) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.opq (.var 1) (.var 0)) (.var 1)) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 2, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [0, 1, 2, 9, 10], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 4, 6, 8, 9], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 6, 8, 10, 11], .clashSub [0, 1, 2, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f (f y x) y) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1769

/-!
## H1776
Law as stored: x = y*((x*(((z*x)*y)*x))*(y*y))
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) & S(h2,x,h3) => C(y,<<x,h3>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1801 (id H1776, kind mask)
-/
namespace Cert_H1776

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 0)) (.var 1)) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.opq (.var 2) (.var 0)) (.var 1)) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 0)) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [1, 2, 5, 6, 7, 8, 9, 10], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 6, 7, 8, 10], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 8, 9, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z x) y) x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1776

/-!
## H1785
Law as stored: x = ((((y*(z*x))*y)*x)*y)*y
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) => C(<<<h2,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1810 (id H1785, kind mask)
-/
namespace Cert_H1785

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 0))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z x)) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1785

/-!
## H1795
Law as stored: x = y*(x*(y*(((z*y)*(w*x))*(y*y))))
Program (stored text, orientation law): S(z,y,h1) & S(w,x,h2) & S(h1,h2,h3) => C(y,<x,<y,<h3,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1820 (id H1795, kind mask)
-/
namespace Cert_H1795

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 0), (.var 5)), ((.var 4), (.var 5), (.var 6))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 6) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.node (.var 2) (.var 1)) (.node (.var 3) (.var 0))) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.opq (.opq (.var 2) (.var 1)) (.opq (.var 3) (.var 0))) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 3) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.node (.var 3) (.var 0)))))]
def I : List Ins := [.nobr, .nobr, .nobr, .clash, .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 2, 4, 6, 7], .clashSub [0, 1, 4, 5, 6, 8, 9], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7], .clashSub [0, 1, 3, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 2, 5, 6, 8, 9], .clashSub [0, 1, 4, 5, 7, 8, 10, 11], .clashSub [1, 2, 3], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 8, 9, 10, 11], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 2, 8, 9, 10, 11], .clashSub [1, 2, 4, 5, 10, 11, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f y (f (f (f z y) (f w x)) (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1795

/-!
## H1805
Law as stored: x = (y*y)*(y*((x*(z*x))*(y*(z*y))))
Program (stored text, orientation law): S(z,x,h1) & S(z,y,h2) => C(<y,y>,<y,<<x,h1>,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:1830 (id H1805, kind mask)
-/
namespace Cert_H1805

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 1) (.node (.node (.var 0) (.var 3)) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.var 1) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [0, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 6], .clashSub [0, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7, 8], .clashSub [0, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f y (f (f x (f z x)) (f y (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1805

/-!
## H1810
Law as stored: x = (((((y*x)*z)*y)*((y*y)*x))*x)*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) => C(<<<h2,y>,<<y,y>,x>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1835 (id H1810, kind mask)
-/
namespace Cert_H1810

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.var 1)) (.free (.free (.var 1) (.var 1)) (.var 0))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 4, 6], .clashSub [0, 2], .clashSub [0, 4, 5, 6, 8], .clashSub [0, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 5, 8, 9], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6, 8, 9], .clashSub [0, 2, 5, 6, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) z) y) (f (f y y) x)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1810

/-!
## H1812
Law as stored: x = ((y*((x*(z*y))*x))*y)*(y*y)
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) => C(<<y,<h2,x>>,y>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:1837 (id H1812, kind mask)
-/
namespace Cert_H1812

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4))], head := ((.node (.node (.var 1) (.node (.var 4) (.var 0))) (.var 1)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 1))) (.var 0))) (.var 1)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.var 1) (.free (.opq (.var 0) (.opq (.var 2) (.var 1))) (.var 0))) (.var 1))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 4, 5, 6], .clashSub [0, 2, 4, 6, 7, 8], .clashSub [1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [1, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 4, 5, 6], .clashSub [0, 2, 4, 6, 7, 8], .clashSub [1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 9], .clashSub [0, 2, 4, 6, 7, 8, 11], .clashSub [1, 3, 5, 6, 7], .clashSub [0, 8], .clashSub [1, 3], .clashSub [1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 2, 4, 5, 6, 7, 11], .clashSub [0, 1, 3, 4, 6, 13], .clashSub [1, 3, 5, 6, 7, 8], .clashSub [0, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f x (f z y)) x)) y) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1812

/-!
## H1834
Law as stored: x = (y*((x*z)*x))*(((y*y)*w)*y)
Program (stored text, orientation law): S(x,z,h1) & S(<y,y>,w,h2) => C(<y,<h1,x>>,<h2,y>,x)
Provenance: runs8/sweep/clause.jsonl:1858 (id H1834, kind mask)
-/
namespace Cert_H1834

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 4)), ((.node (.var 1) (.var 1)), (.var 3), (.var 5))], head := ((.node (.var 1) (.node (.var 4) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 0))) (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.free (.opq (.free (.var 1) (.var 1)) (.var 3)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 3))))]
def I : List Ins := [.br [false, false], .clash, .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f x z) x)) (f (f (f y y) w) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1834

/-!
## H1837
Law as stored: x = ((((y*(x*z))*(y*y))*y)*x)*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) => C(<<<h2,<y,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1860 (id H1837, kind mask)
-/
namespace Cert_H1837

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.free (.var 1) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4], .split 1 [true], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 7, 8, 9], .clashSub [0, 1, 3, 4, 7, 9, 10, 11], .split 0 [false], .clashSub [0, 1, 3, 4, 7, 9, 10, 11], .clashSub [0, 2, 3, 6, 9, 11, 12, 13], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 5, 6], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f x z)) (f y y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1837

/-!
## H1838
Law as stored: x = y*((x*(z*x))*((y*(x*y))*y))
Program (stored text, orientation law): S(z,x,h1) & S(x,y,h2) => C(y,<<x,h1>,<<y,h2>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1861 (id H1838, kind mask)
-/
namespace Cert_H1838

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.node (.var 1) (.var 4)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.node (.var 1) (.node (.var 0) (.var 1))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.free (.var 1) (.opq (.var 0) (.var 1))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 6, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f z x)) (f (f y (f x y)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1838

/-!
## H1850
Law as stored: x = y*(x*(y*(y*(((z*z)*y)*y))))
Program (stored text, orientation law): S(<z,z>,y,h1) & S(h1,y,h2) => C(y,<x,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:1873 (id H1850, kind mask)
-/
namespace Cert_H1850

def P : Program := [{ prem := [((.node (.var 2) (.var 2)), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 2) (.var 2)) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.free (.var 2) (.var 2)) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 2) (.var 2)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 2)) (.var 1)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f (f z z) y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1850

/-!
## H1854
Law as stored: x = y*((x*((x*z)*x))*((y*y)*y))
Program (stored text, orientation law): S(x,z,h1) & S(h1,x,h2) => C(y,<<x,h2>,<<y,y>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1877 (id H1854, kind mask)
-/
namespace Cert_H1854

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.node (.var 1) (.var 1)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.var 0))) (.node (.node (.var 1) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 0) (.var 2)) (.var 0))) (.free (.free (.var 1) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f x z) x)) (f (f y y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1854

/-!
## H1855
Law as stored: x = (((((y*x)*z)*y)*(x*x))*y)*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) => C(<<<h2,y>,<x,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1878 (id H1855, kind mask)
-/
namespace Cert_H1855

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.node (.var 0) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 1)) (.node (.var 0) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.var 1)) (.free (.var 0) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1], .clash, .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 3, 4, 5, 6, 8], .clashSub [0, 3, 5, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 7], .clashSub [0, 2, 3, 4, 5, 6, 8], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 2, 4, 7], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 7, 8], .clashSub [0, 2, 4, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) z) y) (f x x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1855

/-!
## H1856
Law as stored: x = (y*(((y*x)*(y*(x*z)))*(x*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(x,z,h2) & S(y,h2,h3) => C(<y,<<h1,h3>,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1879 (id H1856, kind mask)
-/
namespace Cert_H1856

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 5)) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.node (.var 0) (.var 2)))) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 1) (.var 0)) (.opq (.var 1) (.opq (.var 0) (.var 2)))) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4, 5, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 4, 7], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 4, 9], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 5, 9], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 4, 9], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 13], .clashSub [0, 1, 2, 4, 11], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 10, 11], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .br [false, true], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 12, 13], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y x) (f y (f x z))) (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1856

#print axioms Cert_H1738.model
#print axioms Cert_H1739.model
#print axioms Cert_H1754.model
#print axioms Cert_H1769.model
#print axioms Cert_H1776.model
#print axioms Cert_H1785.model
#print axioms Cert_H1795.model
#print axioms Cert_H1805.model
#print axioms Cert_H1810.model
#print axioms Cert_H1812.model
#print axioms Cert_H1834.model
#print axioms Cert_H1837.model
#print axioms Cert_H1838.model
#print axioms Cert_H1850.model
#print axioms Cert_H1854.model
#print axioms Cert_H1855.model
#print axioms Cert_H1856.model

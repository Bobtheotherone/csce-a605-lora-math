import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145125_035
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H2813
Law as stored: x = (y*(((y*y)*(y*z))*(x*x)))*y
Program (stored text, orientation law): S(y,z,h1) => C(<y,<<<y,y>,h1>,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2823 (id H2813, kind mask)
-/
namespace Cert_H2813

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 2))) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 3], .clashSub [0, 1], .clashSub [0, 3, 4, 5], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 5], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 7], .clashSub [0, 1, 2, 4, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y y) (f y z)) (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2813

/-!
## H2817
Law as stored: x = ((((y*y)*(x*(z*w)))*y)*x)*y
Program (stored text, orientation law): S(z,w,h1) & S(x,h1,h2) => C(<<<<y,y>,h2>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2827 (id H2817, kind mask)
-/
namespace Cert_H2817

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 5)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.node (.var 2) (.var 3)))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.opq (.var 2) (.var 3)))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 3)))))]
def I : List Ins := [.clash, .nobr, .nobr, .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y y) (f x (f z w))) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2817

/-!
## H2823
Law as stored: x = y*(x*(y*(y*(z*y))))
Program (stored text, orientation law): S(z,y,h1) => C(y,<x,<y,<y,h1>>>,x)
Provenance: runs8/sweep/clause.jsonl:2833 (id H2823, kind mask)
-/
namespace Cert_H2823

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clash, .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2823

/-!
## H2828
Law as stored: x = y*(((y*y)*x)*(x*((x*y)*(z*y))))
Program (stored text, orientation law): S(<y,y>,x,h1) & S(x,y,h2) & S(z,y,h3) => C(y,<h1,<x,<h2,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:2837 (id H2828, kind mask)
-/
namespace Cert_H2828

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 0), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 2), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 4) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.free (.var 1) (.var 1)) (.var 0)) (.free (.var 0) (.free (.opq (.var 0) (.var 1)) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.split 1 [true], .clash, .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .br [false, false], .br [false, false], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .split 0 [true], .clashSub [0, 2, 3, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 11, 13], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .split 1 [false], .clashSub [0, 4, 5, 6, 7, 8, 10, 11], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12], .split 1 [true], .clashSub [0, 1, 2, 3, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 6, 7, 8, 10, 11], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [1, 2, 4, 5, 6, 8, 9], .split 0 [true], .clashSub [0, 2, 3, 4, 8], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 11], .clashSub [1, 2, 4, 5, 7, 8, 9, 13], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .split 0 [false], .split 1 [false], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 5, 6, 7, 8, 10, 11], .clashSub [1, 2, 3, 5, 6, 7, 8, 10], .split 1 [false], .split 3 [false], .clashSub [0, 1, 5, 6, 7, 8, 10, 11], .clashSub [1, 2, 3, 7, 8, 9, 10, 12, 13], .split 2 [false], .clashSub [0, 2, 3, 7, 8, 9, 10, 12, 13], .clashSub [1, 2, 4, 5, 9, 10, 11, 12, 14, 15], .split 0 [false], .clashSub [0, 1, 2, 3, 9], .split 1 [false], .clashSub [0, 4, 5, 6, 7, 8, 12, 13], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14], .split 1 [true], .clashSub [0, 1, 2, 3, 5, 6, 8], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 11], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 12], .clashSub [1, 2, 4, 5, 6, 8, 9, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 11], .split 1 [false], .clashSub [0, 4, 5, 6, 7, 8, 10, 14, 15], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16], .br [false, true], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .split 0 [true], .clashSub [0, 2, 3, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 11, 13], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .split 3 [false], .clashSub [0, 2, 3, 5, 6, 7, 9, 11, 12, 13], .clashSub [1, 2, 4, 5, 7, 8, 9, 11, 13, 14, 15], .split 1 [true], .clashSub [0, 1, 2, 3, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 6, 7, 8, 10, 11], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [1, 2, 4, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 8], .split 6 [false], .clashSub [0, 2, 3, 5, 6, 7, 11, 13, 14, 15], .clashSub [1, 2, 4, 5, 7, 8, 9, 13, 15, 16, 17], .split 0 [true], .split 3 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [1, 2, 3, 5, 6, 8, 9, 10], .split 0 [true], .split 4 [true], .clashSub [0, 1, 2, 3, 6, 7, 9, 10, 11], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10, 12, 13, 14], .clashSub [1, 2, 3, 4, 6, 7, 8, 11, 12, 14, 15, 16], .split 1 [false], .split 7 [false], .clashSub [0, 1, 2, 3, 5, 7, 9, 10, 12, 13, 14], .clashSub [1, 2, 3, 4, 5, 7, 9, 11, 12, 14, 15, 16], .split 7 [false], .clashSub [0, 2, 3, 4, 5, 7, 9, 11, 12, 14, 15, 16], .clashSub [1, 2, 4, 5, 6, 7, 9, 11, 13, 14, 16, 17, 18]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f y y) x) (f x (f (f x y) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2828

/-!
## H2829
Law as stored: x = ((((y*z)*y)*(x*y))*x)*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<<<h1,y>,h2>,x>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2838 (id H2829, kind mask)
-/
namespace Cert_H2829

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 4)) (.var 0)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 0) (.var 1))) (.var 0)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.opq (.var 0) (.var 1))) (.var 0))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clash, .split 1 [true], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 5, 6, 7], .clashSub [0, 2, 3, 7, 8, 9], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .split 1 [true], .clashSub [0, 1, 3, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 6, 7, 8], .clashSub [0, 2, 3, 8, 9, 10], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f x y)) x) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2829

/-!
## H2830
Law as stored: x = (((((y*x)*z)*(y*y))*x)*y)*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) => C(<<<h2,<y,y>>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2839 (id H2830, kind mask)
-/
namespace Cert_H2830

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 4) (.node (.var 1) (.var 1))) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.node (.var 1) (.var 1))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.free (.var 1) (.var 1))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clash, .clashSub [0, 1, 2, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 6, 8], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) z) (f y y)) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2830

/-!
## H2831
Law as stored: x = ((((y*(x*x))*(x*z))*y)*x)*y
Program (stored text, orientation law): S(y,<x,x>,h1) & S(x,z,h2) & S(h1,h2,h3) => C(<<h3,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2840 (id H2831, kind mask)
-/
namespace Cert_H2831

def P : Program := [{ prem := [((.var 1), (.node (.var 0) (.var 0)), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.var 0) (.var 2))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.free (.var 0) (.var 0))) (.opq (.var 0) (.var 2))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0))))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 4], .clash, .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 10, 11], .br [false, false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 11, 12], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 15, 16], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6, 7], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10], .clashSub [0, 2, 3, 4, 6, 7, 8, 11, 12], .clashSub [0, 1, 3, 5, 6, 7, 10, 11], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 8, 9], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 11, 12], .clashSub [0, 2, 3, 4, 6, 7, 8, 13, 14], .clashSub [0, 1, 3, 5, 6, 7, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f x x)) (f x z)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2831

/-!
## H2833
Law as stored: x = (((y*(y*z))*x)*y)*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<h2,x>,y>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2842 (id H2833, kind mask)
-/
namespace Cert_H2833

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.var 4) (.var 0)) (.var 1)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 0)) (.var 1)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 0)) (.var 1))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 1 [false], .clashSub [0, 1, 3, 4], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11, 12], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 7], .split 3 [false], .clashSub [0, 2, 6], .clashSub [0, 2, 4, 8], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .clashSub [1, 4, 5, 6, 7], .clashSub [1, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y z)) x) y) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2833

/-!
## H2835
Law as stored: x = (((((y*y)*z)*(y*y))*y)*x)*(y*y)
Program (stored text, orientation law): S(<y,y>,z,h1) => C(<<<h1,<y,y>>,y>,x>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2844 (id H2835, kind mask)
-/
namespace Cert_H2835

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.opq (.free (.var 1) (.var 1)) (.var 2)) (.free (.var 1) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1], .clashSub [0, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 2, 3, 5, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 3, 5, 6, 9], .clashSub [0, 1], .clashSub [1, 3, 5], .clashSub [0, 1, 3, 4], .clashSub [1, 5, 7], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) z) (f y y)) y) x) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2835

/-!
## H2838
Law as stored: x = y*((x*((z*((x*x)*y))*(x*y)))*y)
Program (stored text, orientation law): S(<x,x>,y,h1) & S(z,h1,h2) & S(x,y,h3) => C(y,<<x,<h2,h3>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2847 (id H2838, kind mask)
-/
namespace Cert_H2838

def P : Program := [{ prem := [((.node (.var 0) (.var 0)), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 4) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.node (.var 0) (.var 0)) (.var 1))) (.node (.var 0) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.opq (.free (.var 0) (.var 0)) (.var 1))) (.opq (.var 0) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.node (.var 0) (.var 0)) (.var 1))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 5, 6], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 9, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14], .clashSub [0, 1, 8, 9, 10, 11, 12], .clashSub [0, 1, 3, 5, 6, 7, 9, 10, 11], .clashSub [1, 2, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 2, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [1, 2, 3, 6, 7, 8], .split 1 [false], .clashSub [0, 6, 7, 8], .clashSub [0, 1, 3, 4], .br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 5, 6, 7], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z (f (f x x) y)) (f x y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2838

/-!
## H2840
Law as stored: x = y*((x*((y*y)*y))*((z*x)*y))
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) => C(y,<<x,<<y,y>,y>>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:2849 (id H2840, kind mask)
-/
namespace Cert_H2840

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.var 1))) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.var 1))) (.node (.node (.var 2) (.var 0)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.var 1) (.var 1)) (.var 1))) (.opq (.opq (.var 2) (.var 0)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.clash, .clash, .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y y) y)) (f (f z x) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2840

/-!
## H2841
Law as stored: x = ((y*(y*z))*((x*(y*y))*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(x,<y,y>,h3) => C(<h2,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2850 (id H2841, kind mask)
-/
namespace Cert_H2841

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.node (.var 1) (.var 1)), (.var 5))], head := ((.node (.var 4) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.opq (.var 0) (.free (.var 1) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 2 [true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [true], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 4 [false], .clashSub [0, 4, 5, 6, 7, 8, 9, 10], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7, 8, 9, 10, 11, 12, 13], .split 0 [true], .clashSub [0, 1, 3, 8, 12, 13, 14], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 11, 15, 16, 17], .clashSub [0, 2, 3, 4, 6, 8, 13, 17, 18, 19], .split 0 [false], .clashSub [0, 1, 3, 7, 9, 10, 11, 12, 13, 14, 15], .split 0 [true], .clashSub [0, 1, 3, 10, 14, 15, 16], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 13, 17, 18, 19], .clashSub [0, 2, 3, 4, 6, 8, 15, 19, 20, 21], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .split 3 [true], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14], .split 4 [true], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 11], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 11, 12, 13, 14], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 13, 14, 15, 16], .split 1 [false], .clashSub [0, 2, 3, 4], .split 1 [true], .clashSub [0, 5, 6, 7], .split 1 [true], .clashSub [0, 1, 2, 8, 9, 10], .split 2 [false], .clashSub [0, 1, 5, 7, 9, 11, 12, 13], .clashSub [0, 2, 3, 7, 9, 11, 13, 14, 15], .br [false, false], .split 2 [true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 1 [true], .clashSub [0, 4, 5, 6, 7, 8, 9, 10, 11], .split 1 [false], .clashSub [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14], .clashSub [0, 2, 3, 4, 6, 8, 9, 14, 15, 16], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .split 3 [true], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14], .split 1 [true], .clashSub [0, 1, 3, 4, 11, 12, 13], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 14, 15, 16], .clashSub [0, 2, 3, 4, 6, 8, 9, 16, 17, 18], .split 1 [false], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10], .clashSub [0, 2, 3, 5, 6, 7, 9, 10, 11, 12], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .split 1 [true], .clashSub [0, 4, 5, 6, 7, 8, 9, 10], .split 2 [true], .clashSub [0, 1, 2, 7, 8, 9, 10, 11, 12, 13], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 10, 11, 12, 13, 14, 15, 16], .clashSub [0, 2, 3, 4, 7, 8, 12, 13, 14, 15, 16, 17, 18], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12], .split 4 [true], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y z)) (f (f x (f y y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2841

/-!
## H2842
Law as stored: x = ((((y*(x*(z*y)))*y)*y)*x)*y
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) & S(y,h2,h3) => C(<<<h3,y>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2851 (id H2842, kind mask)
-/
namespace Cert_H2842

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 1)))) (.var 1)) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 0) (.opq (.var 2) (.var 1)))) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f x (f z y))) y) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2842

/-!
## H2846
Law as stored: x = y*(((y*(x*x))*((x*z)*z))*z)
Program (stored text, orientation law): S(x,z,h1) & S(h1,z,h2) => C(y,<<<y,<x,x>>,h2>,z>,x)
Provenance: runs8/sweep/clause.jsonl:2855 (id H2846, kind mask)
-/
namespace Cert_H2846

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.var 1), (.node (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.var 4)) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 0) (.var 2)) (.var 2))) (.var 2)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.free (.var 1) (.free (.var 0) (.var 0))) (.opq (.opq (.var 0) (.var 2)) (.var 2))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 2))))]
def I : List Ins := [.clash, .split 1 [true], .clashSub [0, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 6, 7], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 7, 8], .br [false, false], .br [false, true], .clash, .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 5, 6, 7, 8], .clash, .clashSub [0, 1, 2, 7, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f y (f x x)) (f (f x z) z)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2846

/-!
## H2848
Law as stored: x = ((((y*z)*y)*(x*x))*(y*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<<<h1,y>,<x,x>>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:2856 (id H2848, kind mask)
-/
namespace Cert_H2848

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 1)) (.node (.var 0) (.var 0))) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 0) (.var 0))) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.var 0) (.var 0))) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 2, 3, 4, 7, 8], .clashSub [0, 2, 3, 6, 7], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 8, 10, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 2, 3, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3, 5, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f x x)) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2848

/-!
## H2849
Law as stored: x = y*(x*((y*y)*((z*x)*(y*y))))
Program (stored text, orientation law): S(z,x,h1) => C(y,<x,<<y,y>,<h1,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:2857 (id H2849, kind mask)
-/
namespace Cert_H2849

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.node (.var 3) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.var 0)) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 2) (.var 0)) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.clash, .nobr, .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 4], .clashSub [1, 2, 4, 6], .clashSub [1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f y y) (f (f z x) (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2849

/-!
## H2860
Law as stored: x = ((((y*y)*x)*(y*(y*y)))*(x*z))*y
Program (stored text, orientation law): S(x,z,h1) => C(<<<<y,y>,x>,<y,<y,y>>>,h1>,y,x)
Provenance: runs8/sweep/clause.jsonl:2868 (id H2860, kind mask)
-/
namespace Cert_H2860

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 1)))) (.var 3)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 1)))) (.node (.var 0) (.var 2))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 0)) (.free (.var 1) (.free (.var 1) (.var 1)))) (.opq (.var 0) (.var 2)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 1, 4], .clashSub [0, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2, 3, 5, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) x) (f y (f y y))) (f x z)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2860

/-!
## H2863
Law as stored: x = y*((x*y)*(x*(y*(z*(y*y)))))
Program (stored text, orientation law): S(x,y,h1) => C(y,<h1,<x,<y,<z,<y,y>>>>>,x)
Provenance: runs8/sweep/clause.jsonl:2871 (id H2863, kind mask)
-/
namespace Cert_H2863

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 1)))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.var 0) (.free (.var 1) (.free (.var 2) (.free (.var 1) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clash, .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f x (f y (f z (f y y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2863

/-!
## H2868
Law as stored: x = y*((x*((z*(w*w))*x))*(y*y))
Program (stored text, orientation law): S(<z,<w,w>>,x,h1) => C(y,<<x,h1>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2876 (id H2868, kind mask)
-/
namespace Cert_H2868

def P : Program := [{ prem := [((.node (.var 2) (.node (.var 3) (.var 3))), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 3) (.var 3))) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.free (.var 2) (.free (.var 3) (.var 3))) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.node (.var 2) (.node (.var 3) (.var 3))) (.var 0))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f z (f w w)) x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2868

#print axioms Cert_H2813.model
#print axioms Cert_H2817.model
#print axioms Cert_H2823.model
#print axioms Cert_H2828.model
#print axioms Cert_H2829.model
#print axioms Cert_H2830.model
#print axioms Cert_H2831.model
#print axioms Cert_H2833.model
#print axioms Cert_H2835.model
#print axioms Cert_H2838.model
#print axioms Cert_H2840.model
#print axioms Cert_H2841.model
#print axioms Cert_H2842.model
#print axioms Cert_H2846.model
#print axioms Cert_H2848.model
#print axioms Cert_H2849.model
#print axioms Cert_H2860.model
#print axioms Cert_H2863.model
#print axioms Cert_H2868.model

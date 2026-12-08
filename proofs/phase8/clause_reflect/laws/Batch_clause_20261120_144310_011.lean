import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144310_011
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0790
Law as stored: x = y*((x*x)*(y*(y*((y*z)*(x*y)))))
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) & S(h1,h2,h3) => C(y,<<x,x>,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:833 (id H0790, kind mask)
-/
namespace Cert_H0790

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 1) (.var 2)) (.opq (.var 0) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 6], .clashSub [1, 2, 7], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [1, 3, 4, 5, 6], .clashSub [1, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 3, 5, 6, 7], .clashSub [1, 4, 5, 6], .split 4 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [1, 2, 5, 6], .clashSub [1, 2, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 6], .clashSub [1, 2, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 8], .clashSub [1, 2, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x x) (f y (f y (f (f y z) (f x y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0790

/-!
## H0791
Law as stored: x = y*((x*(z*x))*(y*(y*y)))
Program (stored text, orientation law): S(z,x,h1) => C(y,<<x,h1>,<y,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:834 (id H0791, kind mask)
-/
namespace Cert_H0791

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.var 1) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.var 1) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f z x)) (f y (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0791

/-!
## H0792
Law as stored: x = (y*y)*(((x*z)*(x*(z*z)))*(w*z))
Program (stored text, orientation law): S(x,z,h1) & S(w,z,h2) => C(<y,y>,<<h1,<x,<z,z>>>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:835 (id H0792, kind mask)
-/
namespace Cert_H0792

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 4)), ((.var 3), (.var 2), (.var 5))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 4) (.node (.var 0) (.node (.var 2) (.var 2)))) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.node (.var 2) (.var 2)))) (.node (.var 3) (.var 2))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.opq (.var 0) (.var 2)) (.free (.var 0) (.free (.var 2) (.var 2)))) (.opq (.var 3) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 3) (.var 2))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .br [false, false], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 2, 4, 5, 8], .br [false, false], .clashSub [0, 3, 4, 5, 6, 8], .clashSub [0, 5, 6, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y y) (f (f (f x z) (f x (f z z))) (f w z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0792

/-!
## H0794
Law as stored: x = (((((y*y)*z)*x)*(x*y))*y)*y
Program (stored text, orientation law): S(x,y,h1) => C(<<<<<y,y>,z>,x>,h1>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:837 (id H0794, kind mask)
-/
namespace Cert_H0794

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 3)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 0)) (.node (.var 0) (.var 1))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.var 0)) (.opq (.var 0) (.var 1))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .clashSub [0, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) z) x) (f x y)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0794

/-!
## H0806
Law as stored: x = (((y*(y*(z*y)))*y)*x)*(y*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<<<y,h2>,y>,x>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:849 (id H0806, kind mask)
-/
namespace Cert_H0806

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 4)) (.var 1)) (.var 0)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 1)))) (.var 1)) (.var 0)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 1)))) (.var 1)) (.var 0))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 6], .clashSub [0, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 2, 3, 7], .clashSub [0, 2, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 10], .clashSub [0, 2, 3, 5, 6, 12], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y (f z y))) y) x) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0806

/-!
## H0809
Law as stored: x = ((y*(((x*y)*(x*(y*z)))*x))*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(y,z,h2) & S(x,h2,h3) => C(<<y,<<h1,h3>,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:852 (id H0809, kind mask)
-/
namespace Cert_H0809

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.var 1) (.node (.node (.var 3) (.var 5)) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.node (.var 1) (.var 2)))) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.opq (.var 0) (.var 1)) (.opq (.var 0) (.opq (.var 1) (.var 2)))) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 2, 3, 4, 7], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 7], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 2, 3, 7], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 2, 3, 10], .clashSub [0, 2, 3, 4, 11], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 8, 9], .clashSub [1, 2, 3, 5, 6], .br [false, true], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 2, 3, 10, 11], .clashSub [1, 2, 3, 4, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f x y) (f x (f y z))) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0809

/-!
## H0811
Law as stored: x = (((y*y)*(y*y))*((x*z)*x))*(y*y)
Program (stored text, orientation law): S(x,z,h1) => C(<<<y,y>,<y,y>>,<h1,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:854 (id H0811, kind mask)
-/
namespace Cert_H0811

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 1))) (.node (.var 3) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.var 2)) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.free (.var 1) (.var 1))) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .clashSub [0, 1], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f y y)) (f (f x z) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0811

/-!
## H0817
Law as stored: x = ((((y*(y*z))*y)*y)*x)*(y*z)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(y,z,h3) => C(<<<h2,y>,y>,x>,h3,x)
Provenance: runs8/sweep/clause.jsonl:860 (id H0817, kind mask)
-/
namespace Cert_H0817

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 1)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .br [false, true], .clashSub [0, 1, 7], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6], .br [true, false], .clashSub [0, 5, 6], .split 2 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5], .br [true, false], .clashSub [0, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f y z)) y) y) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0817

/-!
## H0828
Law as stored: x = ((((y*(y*z))*x)*y)*y)*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<<h2,x>,y>,y>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:871 (id H0828, kind mask)
-/
namespace Cert_H0828

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 0)) (.var 1)) (.var 1)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 0)) (.var 1)) (.var 1)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 0)) (.var 1)) (.var 1))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 2, 3], .clash, .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 5], .clashSub [1, 6], .clashSub [1, 7], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 7], .clashSub [1, 8], .clashSub [1, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f y z)) x) y) y) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0828

/-!
## H0833
Law as stored: x = y*(x*(y*(y*(((y*z)*y)*y))))
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) & S(h2,y,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:876 (id H0833, kind mask)
-/
namespace Cert_H0833

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f (f y z) y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0833

/-!
## H0835
Law as stored: x = ((((y*((x*y)*z))*x)*y)*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(h1,z,h2) & S(y,h2,h3) => C(<<<h3,x>,y>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:878 (id H0835, kind mask)
-/
namespace Cert_H0835

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 0)) (.var 1)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 2))) (.var 0)) (.var 1)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.opq (.var 0) (.var 1)) (.var 2))) (.var 0)) (.var 1)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 2, 3, 6, 8], .clashSub [0, 1, 2, 3, 6, 8], .clashSub [0, 2, 3, 4, 7, 9], .clashSub [0, 2, 3, 8, 10], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 2, 3, 4, 8, 9], .clashSub [0, 2, 3, 9, 10], .br [false, false], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 9, 10], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [0, 2, 3, 4, 10, 11], .clashSub [0, 2, 3, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f (f x y) z)) x) y) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0835

/-!
## H0843
Law as stored: x = ((((y*z)*y)*x)*y)*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:886 (id H0843, kind mask)
-/
namespace Cert_H0843

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 2, 3], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0843

/-!
## H0844
Law as stored: x = y*((x*(y*x))*(z*(y*(y*(x*y)))))
Program (stored text, orientation law): S(y,x,h1) & S(x,y,h2) & S(z,<y,<y,h2>>,h3) => C(y,<<x,h1>,h3>,x)
Provenance: runs8/sweep/clause.jsonl:887 (id H0844, kind mask)
-/
namespace Cert_H0844

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 2), (.node (.var 1) (.node (.var 1) (.var 4))), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 2) (.node (.var 1) (.node (.var 1) (.node (.var 0) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.opq (.var 2) (.free (.var 1) (.free (.var 1) (.opq (.var 0) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.node (.var 1) (.node (.var 0) (.var 1)))))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 9, 10], .split 4 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12], .split 2 [true], .clashSub [0, 2, 3, 11, 12, 13], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 14, 15, 16], .clashSub [1, 2, 3, 4, 7, 8, 16, 17, 18], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 4 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 10, 11, 12], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14], .split 0 [true], .split 1 [false], .split 0 [true], .clashSub [0, 1, 5, 6, 7, 8, 10], .split 2 [false], .clashSub [0, 1, 2, 4, 8, 9, 10, 11, 13], .clashSub [1, 2, 3, 4, 6, 10, 11, 12, 13, 15], .clashSub [1, 2, 3, 6, 7, 8], .split 0 [false], .split 3 [false], .split 2 [false], .clashSub [0, 1, 8, 9, 10, 11, 13], .clashSub [1, 2, 3, 4, 6, 10, 11, 12, 13, 15], .clashSub [1, 2, 3, 4, 5, 9, 10, 11], .split 3 [false], .clashSub [0, 2, 3, 5, 9, 10, 11, 12, 14], .split 1 [false], .clashSub [0, 2, 3, 7, 8, 12, 13, 14], .clashSub [1, 2, 4, 5, 9, 10, 14, 15, 16], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .br [false, true], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .br [false, true], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .split 1 [false], .split 0 [true], .split 0 [false], .split 2 [false], .clashSub [0, 1, 6, 7, 8, 9, 12, 13], .clashSub [1, 2, 3, 8, 9, 10, 11, 14, 15], .clashSub [1, 2, 3, 7, 8, 9], .split 3 [false], .clashSub [0, 2, 3, 4, 7, 8, 9, 10], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 10, 11, 12], .clashSub [1, 2, 4, 5, 6, 7, 12, 13, 14], .split 1 [false], .split 3 [false], .clashSub [0, 1, 7, 8, 9, 10, 13, 14], .clashSub [1, 2, 3, 9, 10, 11, 12, 15, 16], .split 0 [true], .clashSub [0, 2, 3, 9, 10, 11], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 12, 13, 14], .clashSub [1, 2, 3, 4, 7, 8, 14, 15, 16], .split 0 [false], .split 4 [false], .clashSub [0, 1, 3, 4, 7, 8], .clashSub [1, 2, 3, 5, 6, 9, 10], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 11, 12], .split 1 [true], .clashSub [0, 4, 10, 11, 14, 15], .split 0 [false], .clashSub [0, 2, 7, 10, 11, 14, 17], .clashSub [1, 2, 4, 9, 10, 16, 19], .split 0 [true], .clashSub [0, 2, 3, 9, 10, 13, 14], .split 2 [true], .clashSub [0, 1, 2, 5, 6, 12, 13, 16, 17], .split 0 [false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 10, 11, 17, 18, 21, 22], .clashSub [1, 2, 3, 4, 6, 8, 9, 10, 12, 13, 19, 20, 23, 24], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 5, 6, 7, 10, 11, 17, 18, 21, 22], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9, 10, 13, 14], .split 1 [true], .clashSub [0, 4, 12, 13, 16, 17], .split 0 [false], .clashSub [0, 2, 7, 12, 13, 16, 19], .clashSub [1, 2, 4, 5, 9, 17, 18, 21, 22], .split 0 [true], .clashSub [0, 2, 3, 11, 12, 15, 16], .split 2 [true], .clashSub [0, 1, 2, 5, 6, 14, 15, 18, 19], .split 0 [false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 10, 11, 19, 20, 23, 24], .clashSub [1, 2, 3, 4, 6, 8, 9, 10, 12, 13, 21, 22, 25, 26], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 5, 6, 7, 10, 11, 19, 20, 23, 24]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y x)) (f z (f y (f y (f x y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0844

/-!
## H0848
Law as stored: x = ((((y*z)*((y*y)*y))*y)*x)*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,<<y,y>,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:891 (id H0848, kind mask)
-/
namespace Cert_H0848

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.node (.node (.var 1) (.var 1)) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.var 1)) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 1) (.var 1)) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 3, 5, 6, 7, 8], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 2, 3, 4, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f (f y y) y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0848

/-!
## H0849
Law as stored: x = y*((x*(y*x))*(y*(z*y)))
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) => C(y,<<x,h1>,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:892 (id H0849, kind mask)
-/
namespace Cert_H0849

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 1) (.node (.var 2) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.free (.var 1) (.opq (.var 2) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [0, 1, 3, 4, 5, 7, 9, 10], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y x)) (f y (f z y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0849

/-!
## H0852
Law as stored: x = (((y*((y*z)*w))*((x*x)*y))*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,w,h2) & S(y,h2,h3) => C(<<h3,<<x,x>,y>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:895 (id H0852, kind mask)
-/
namespace Cert_H0852

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.var 6) (.node (.node (.var 0) (.var 0)) (.var 1))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 3))) (.node (.node (.var 0) (.var 0)) (.var 1))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 3))) (.free (.free (.var 0) (.var 0)) (.var 1))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 3)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5, 6, 7, 9], .split 5 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7, 10, 12], .clashSub [0, 2, 3, 7, 9, 12, 14], .clashSub [0, 3, 4, 5, 6, 8, 11, 13], .clashSub [0, 1, 3, 4], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 9, 12, 14], .clashSub [0, 2, 3, 9, 11, 14, 16], .split 0 [false], .clashSub [0, 1, 3, 9, 11, 14, 16], .clashSub [0, 2, 3, 5, 11, 13, 16, 18], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9, 11, 14, 16], .clashSub [0, 2, 3, 11, 13, 16, 18], .split 0 [false], .clashSub [0, 1, 3, 11, 13, 16, 18], .clashSub [0, 2, 3, 5, 13, 15, 18, 20], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 9, 12, 14], .clashSub [0, 2, 3, 9, 11, 14, 16], .clashSub [0, 3, 4, 5, 7, 8, 10, 13, 15], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9, 11, 14, 16], .clashSub [0, 2, 3, 11, 13, 16, 18], .split 0 [false], .clashSub [0, 1, 3, 11, 13, 16, 18], .clashSub [0, 2, 3, 5, 13, 15, 18, 20], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9, 11, 14, 16], .clashSub [0, 2, 3, 11, 13, 16, 18], .clashSub [0, 3, 4, 6, 7, 9, 10, 12, 15, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 11, 13, 16, 18], .clashSub [0, 2, 3, 13, 15, 18, 20], .split 0 [false], .clashSub [0, 1, 3, 13, 15, 18, 20], .clashSub [0, 2, 3, 5, 15, 17, 20, 22], .clashSub [0, 2, 4, 7, 9], .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6, 7], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6, 8, 9], .clashSub [0, 2, 3, 5, 6, 7, 9, 10], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y (f (f y z) w)) (f (f x x) y)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0852

/-!
## H0863
Law as stored: x = ((y*(((x*y)*(x*z))*(x*x)))*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(x,z,h2) => C(<<y,<<h1,h2>,<x,x>>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:906 (id H0863, kind mask)
-/
namespace Cert_H0863

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.node (.var 1) (.node (.node (.var 3) (.var 4)) (.node (.var 0) (.var 0)))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.var 2))) (.node (.var 0) (.var 0)))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.opq (.var 0) (.var 1)) (.opq (.var 0) (.var 2))) (.free (.var 0) (.var 0)))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 3, 4, 5], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 3, 5, 7], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 7], .clashSub [0, 1, 2, 4, 8], .clashSub [0, 2, 3, 5, 9], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [0, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [0, 2, 3, 4, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f x y) (f x z)) (f x x))) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0863

/-!
## H0869
Law as stored: x = (((y*y)*(((x*(x*y))*z)*x))*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(x,h1,h2) & S(h2,z,h3) => C(<<<y,y>,<h3,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:912 (id H0869, kind mask)
-/
namespace Cert_H0869

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.node (.var 5) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 2)) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.free (.opq (.opq (.var 0) (.opq (.var 0) (.var 1))) (.var 2)) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 6], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 5], .clashSub [0, 8], .clashSub [0, 2, 3, 7, 8, 9], .clashSub [1, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 10], .clashSub [0, 2, 3, 9, 10, 11], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 12], .clashSub [0, 2, 5, 7, 8, 9, 10, 11, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f (f (f x (f x y)) z) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0869

/-!
## H0876
Law as stored: x = y*(x*(y*((y*y)*((z*x)*y))))
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) => C(y,<x,<y,<<y,y>,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:919 (id H0876, kind mask)
-/
namespace Cert_H0876

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.var 0)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.free (.var 1) (.var 1)) (.opq (.opq (.var 2) (.var 0)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3], .split 1 [true], .clashSub [0, 2, 3, 4, 5, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 6, 7, 8, 11], .clashSub [0, 1, 3, 5, 8, 9, 10, 13], .split 0 [false], .clashSub [0, 2, 3, 5, 8, 9, 10, 13], .clashSub [1, 2, 4, 7, 10, 11, 12, 15], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6, 8], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4, 8], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f y y) (f (f z x) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0876

/-!
## H0879
Law as stored: x = ((y*y)*((x*((y*(x*z))*y))*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(x,<h2,y>,h3) => C(<<y,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:922 (id H0879, kind mask)
-/
namespace Cert_H0879

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.node (.var 4) (.var 1)), (.var 5))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 0) (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 11], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 6, 7, 8, 9, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 8, 9, 10, 11, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f x (f (f y (f x z)) y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0879

#print axioms Cert_H0790.model
#print axioms Cert_H0791.model
#print axioms Cert_H0792.model
#print axioms Cert_H0794.model
#print axioms Cert_H0806.model
#print axioms Cert_H0809.model
#print axioms Cert_H0811.model
#print axioms Cert_H0817.model
#print axioms Cert_H0828.model
#print axioms Cert_H0833.model
#print axioms Cert_H0835.model
#print axioms Cert_H0843.model
#print axioms Cert_H0844.model
#print axioms Cert_H0848.model
#print axioms Cert_H0849.model
#print axioms Cert_H0852.model
#print axioms Cert_H0863.model
#print axioms Cert_H0869.model
#print axioms Cert_H0876.model
#print axioms Cert_H0879.model

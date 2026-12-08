import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145150_036
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H2869
Law as stored: x = ((((y*z)*(y*y))*((x*x)*w))*y)*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,<y,y>>,<<x,x>,w>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2877 (id H2869, kind mask)
-/
namespace Cert_H2869

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 4) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.free (.var 1) (.var 1))) (.free (.free (.var 0) (.var 0)) (.var 3))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clash, .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 8], .clashSub [0, 3, 4, 5, 8, 9], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6, 7], .clashSub [0, 2, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) (f y y)) (f (f x x) w)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2869

/-!
## H2870
Law as stored: x = ((y*z)*((y*((y*y)*w))*(x*x)))*y
Program (stored text, orientation law): S(y,z,h1) => C(<h1,<<y,<<y,y>,w>>,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2878 (id H2870, kind mask)
-/
namespace Cert_H2870

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4))], head := ((.node (.var 4) (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 3))) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 3))) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 1) (.free (.free (.var 1) (.var 1)) (.var 3))) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 8], .clashSub [0, 4, 5, 6], .clashSub [0, 1], .clashSub [0, 2, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 3, 4, 5], .clashSub [0, 1, 2, 4, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y z) (f (f y (f (f y y) w)) (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2870

/-!
## H2886
Law as stored: x = y*((x*y)*((y*(x*x))*(z*y)))
Program (stored text, orientation law): S(x,y,h1) & S(z,y,h2) => C(y,<h1,<<y,<x,x>>,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:2894 (id H2886, kind mask)
-/
namespace Cert_H2886

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.var 2) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.free (.var 1) (.free (.var 0) (.var 0))) (.opq (.var 2) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [1, 2, 3, 4, 5, 6, 9], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5, 8], .clashSub [0, 1], .clashSub [0, 1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 7, 9], .clashSub [1, 2, 3, 4, 5, 6, 9, 11], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f (f y (f x x)) (f z y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2886

/-!
## H2892
Law as stored: x = y*((x*((z*(x*(y*x)))*y))*y)
Program (stored text, orientation law): S(y,x,h1) & S(x,h1,h2) & S(z,h2,h3) => C(y,<<x,<h3,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2899 (id H2892, kind mask)
-/
namespace Cert_H2892

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 5) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 0) (.node (.var 1) (.var 0)))) (.var 1))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.opq (.var 0) (.opq (.var 1) (.var 0)))) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.var 2) (.node (.var 0) (.node (.var 1) (.var 0))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 7, 8, 10, 11], .clashSub [1, 3, 4], .clashSub [1, 3, 5, 8, 9, 11, 12], .clashSub [1, 3, 4, 5, 7, 8, 10, 11], .clashSub [1, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 2, 3], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 7, 8], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 9], .clashSub [1, 3, 4], .clashSub [1, 3, 6, 7, 10], .clashSub [1, 5, 6, 7, 9], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z (f x (f y x))) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2892

/-!
## H2895
Law as stored: x = (((y*y)*((x*x)*z))*(y*w))*y
Program (stored text, orientation law): S(y,w,h1) => C(<<<y,y>,<<x,x>,z>>,h1>,y,x)
Provenance: runs8/sweep/clause.jsonl:2902 (id H2895, kind mask)
-/
namespace Cert_H2895

def P : Program := [{ prem := [((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 2))) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 2))) (.node (.var 1) (.var 3))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.free (.free (.var 0) (.var 0)) (.var 2))) (.opq (.var 1) (.var 3)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.clash, .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 5], .clashSub [0, 2, 3, 7], .br [false, false], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2, 3, 5, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) (f (f x x) z)) (f y w)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2895

/-!
## H2897
Law as stored: x = ((((y*z)*y)*(((y*x)*y)*x))*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<<<h1,y>,<<h2,y>,x>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2904 (id H2897, kind mask)
-/
namespace Cert_H2897

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 1)) (.node (.node (.var 4) (.var 1)) (.var 0))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 0))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.var 0))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 2, 3, 4, 8], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 2, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 5, 6, 7], .clashSub [0, 2, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 7, 8, 9], .clashSub [0, 2, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f (f (f y x) y) x)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2897

/-!
## H2911
Law as stored: x = y*(y*(x*((z*(z*y))*(y*y))))
Program (stored text, orientation law): S(z,y,h1) & S(z,h1,h2) => C(y,<y,<x,<h2,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:2917 (id H2911, kind mask)
-/
namespace Cert_H2911

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 4) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.node (.var 2) (.var 1))) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.var 2) (.opq (.var 2) (.var 1))) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 5, 6, 7, 8, 10, 11], .clashSub [1, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 5, 6, 7, 8, 9], .clashSub [1, 2, 3, 4, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f z (f z y)) (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2911

/-!
## H2914
Law as stored: x = (((y*(x*(z*x)))*y)*x)*y
Program (stored text, orientation law): S(z,x,h1) & S(x,h1,h2) & S(y,h2,h3) => C(<<h3,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2920 (id H2914, kind mask)
-/
namespace Cert_H2914

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 0)))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 0) (.opq (.var 2) (.var 0)))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 0))))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 8, 9, 10], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f x (f z x))) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2914

/-!
## H2925
Law as stored: x = y*((y*z)*((x*(z*x))*(y*y)))
Program (stored text, orientation law): S(y,z,h1) & S(z,x,h2) => C(y,<h1,<<x,h2>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2931 (id H2925, kind mask)
-/
namespace Cert_H2925

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 0), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 6, 7], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 8, 9], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f y z) (f (f x (f z x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2925

/-!
## H2934
Law as stored: x = y*((x*y)*(x*(y*((y*z)*y))))
Program (stored text, orientation law): S(x,y,h1) & S(y,z,h2) & S(h2,y,h3) => C(y,<h1,<x,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:2940 (id H2934, kind mask)
-/
namespace Cert_H2934

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 1, 3, 4, 5, 6, 11], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 10], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 10, 11], .clashSub [0, 1, 3, 4, 5, 6, 11, 13], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f x (f y (f (f y z) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2934

/-!
## H2942
Law as stored: x = y*(((z*w)*(x*(x*x)))*(y*(x*y)))
Program (stored text, orientation law): S(z,w,h1) & S(x,y,h2) => C(y,<<h1,<x,<x,x>>>,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:2948 (id H2942, kind mask)
-/
namespace Cert_H2942

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 4) (.node (.var 0) (.node (.var 0) (.var 0)))) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 2) (.var 3)) (.node (.var 0) (.node (.var 0) (.var 0)))) (.node (.var 1) (.node (.var 0) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.opq (.var 2) (.var 3)) (.free (.var 0) (.free (.var 0) (.var 0)))) (.free (.var 1) (.opq (.var 0) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 4, 5, 8], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 4, 5, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f (f z w) (f x (f x x))) (f y (f x y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2942

/-!
## H2944
Law as stored: x = y*(y*(x*((x*(z*y))*(w*(y*y)))))
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) => C(y,<y,<x,<h2,<w,<y,y>>>>>,x)
Provenance: runs8/sweep/clause.jsonl:2950 (id H2944, kind mask)
-/
namespace Cert_H2944

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 5) (.node (.var 3) (.node (.var 1) (.var 1)))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.node (.var 2) (.var 1))) (.node (.var 3) (.node (.var 1) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.var 0) (.opq (.var 2) (.var 1))) (.free (.var 3) (.free (.var 1) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clash, .clashSub [1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [1, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9, 13], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 9], .clashSub [0, 1], .clashSub [1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9, 15], .clashSub [1, 2, 3, 4, 5, 7, 8, 10], .clashSub [1, 2, 3, 4, 5, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f y (f x (f (f x (f z y)) (f w (f y y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2944

/-!
## H2952
Law as stored: x = ((y*(y*z))*((y*y)*(x*x)))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<h2,<<y,y>,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2958 (id H2952, kind mask)
-/
namespace Cert_H2952

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 4) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.free (.var 1) (.var 1)) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y z)) (f (f y y) (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2952

/-!
## H2954
Law as stored: x = ((y*(y*y))*((x*z)*x))*y
Program (stored text, orientation law): S(x,z,h1) => C(<<y,<y,y>>,<h1,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2960 (id H2954, kind mask)
-/
namespace Cert_H2954

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.var 1) (.node (.var 1) (.var 1))) (.node (.var 3) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.var 1) (.var 1))) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .clash, .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 7, 8], .clashSub [0, 3, 4, 5, 6, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y y)) (f (f x z) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2954

/-!
## H2956
Law as stored: x = (((y*((x*x)*z))*(y*y))*x)*(y*w)
Program (stored text, orientation law): S(y,<<x,x>,z>,h1) & S(y,w,h2) => C(<<h1,<y,y>>,x>,h2,x)
Provenance: runs8/sweep/clause.jsonl:2962 (id H2956, kind mask)
-/
namespace Cert_H2956

def P : Program := [{ prem := [((.var 1), (.node (.node (.var 0) (.var 0)) (.var 2)), (.var 4)), ((.var 1), (.var 3), (.var 5))], head := ((.node (.node (.var 4) (.node (.var 1) (.var 1))) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 2))) (.node (.var 1) (.var 1))) (.var 0)) (.node (.var 1) (.var 3)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.free (.free (.var 0) (.var 0)) (.var 2))) (.free (.var 1) (.var 1))) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 3))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 2))))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 0 [true], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 3, 4, 6, 8], .br [false, false], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [true], .clashSub [0, 1, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12], .br [false, false], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 0 [true], .clashSub [0, 1, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11], .br [false, false]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y (f (f x x) z)) (f y y)) x) (f y w) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2956

/-!
## H2958
Law as stored: x = ((y*((x*x)*(((z*y)*w)*z)))*y)*y
Program (stored text, orientation law): S(z,y,h1) & S(h1,w,h2) & S(h2,z,h3) => C(<<y,<<x,x>,h3>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2964 (id H2958, kind mask)
-/
namespace Cert_H2958

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 5), (.var 2), (.var 6))], head := ((.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 6))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.node (.node (.var 2) (.var 1)) (.var 3)) (.var 2)))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.var 0) (.var 0)) (.opq (.opq (.opq (.var 2) (.var 1)) (.var 3)) (.var 2)))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 3)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.var 3)) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 7], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 7], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [0, 2, 3, 4, 6, 8], .clashSub [1, 2, 3, 4, 6], .br [false, false], .br [false, true], .clashSub [0, 7], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 2, 3, 4, 7, 8], .clashSub [1, 2, 3, 4, 5], .br [false, true], .clashSub [0, 9], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [1, 2, 3, 4, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f (f x x) (f (f (f z y) w) z))) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2958

/-!
## H2969
Law as stored: x = ((((y*(z*y))*y)*(y*x))*x)*(y*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) => C(<<<<y,h1>,y>,h2>,x>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2974 (id H2969, kind mask)
-/
namespace Cert_H2969

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 3)) (.var 1)) (.var 4)) (.var 0)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.node (.var 1) (.var 0))) (.var 0)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.opq (.var 2) (.var 1))) (.var 1)) (.opq (.var 1) (.var 0))) (.var 0))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 6, 7, 8], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 5], .clashSub [0, 1, 3, 7], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 3, 4, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 7, 8], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 8], .clashSub [0, 1, 4, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z y)) y) (f y x)) x) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2969

/-!
## H2974
Law as stored: x = ((((y*z)*((x*x)*w))*(y*y))*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,<<x,x>,w>,h2) => C(<<h2,<y,y>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2979 (id H2974, kind mask)
-/
namespace Cert_H2974

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.node (.node (.var 0) (.var 0)) (.var 3)), (.var 5))], head := ((.node (.node (.var 5) (.node (.var 1) (.var 1))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.node (.var 1) (.var 1))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.var 2)) (.free (.free (.var 0) (.var 0)) (.var 3))) (.free (.var 1) (.var 1))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 0)) (.var 3)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 3, 4, 6, 8], .br [false, false], .clashSub [0, 1], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 11], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 14], .clashSub [0, 2, 3, 5, 6, 9, 11, 12], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 12], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5, 9], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 12], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 14], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 11], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 10, 14], .clashSub [0, 2, 3, 4, 6, 7, 9, 10, 11, 12, 16], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 13], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 3, 4, 6, 8], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 8, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 10, 11], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 13, 14], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 15, 16]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) (f (f x x) w)) (f y y)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2974

#print axioms Cert_H2869.model
#print axioms Cert_H2870.model
#print axioms Cert_H2886.model
#print axioms Cert_H2892.model
#print axioms Cert_H2895.model
#print axioms Cert_H2897.model
#print axioms Cert_H2911.model
#print axioms Cert_H2914.model
#print axioms Cert_H2925.model
#print axioms Cert_H2934.model
#print axioms Cert_H2942.model
#print axioms Cert_H2944.model
#print axioms Cert_H2952.model
#print axioms Cert_H2954.model
#print axioms Cert_H2956.model
#print axioms Cert_H2958.model
#print axioms Cert_H2969.model
#print axioms Cert_H2974.model

import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144324_012
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0881
Law as stored: x = y*((x*((z*y)*(x*(y*x))))*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) & S(x,h2,h3) => C(y,<<x,<h1,h3>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:924 (id H0881, kind mask)
-/
namespace Cert_H0881

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 3) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.node (.var 1) (.var 0))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.var 1)) (.opq (.var 0) (.opq (.var 1) (.var 0))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [1, 2, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 2, 3, 8], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .split 1 [true], .clashSub [0, 4, 5, 6, 7, 8, 9, 10], .split 3 [false], .split 0 [false], .clashSub [0, 1, 3, 9, 10, 11, 13], .clashSub [1, 2, 3, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7], .clashSub [1, 2, 3, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 9], .split 0 [false], .split 0 [true], .clashSub [0, 1, 5, 6, 7, 9, 10, 11, 13], .split 0 [false], .clashSub [0, 2, 4, 6, 7, 8, 9, 10, 12, 13, 14, 16], .clashSub [1, 2, 4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18], .clashSub [0, 1, 6, 7, 8, 10, 11, 12, 14], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 11], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 11, 13], .clashSub [0, 1, 4, 5, 6, 8, 9, 10, 12], .split 3 [false], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [1, 2, 3, 4, 5, 9, 10], .br [false, true], .split 0 [false], .split 3 [false], .split 6 [false], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 11], .split 5 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 15], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 10, 12, 13, 15, 16, 19], .clashSub [1, 2, 3, 5, 6, 12, 14, 15, 17, 18, 21], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 4, 5, 6, 7, 8, 10, 12], .clashSub [1, 2, 3, 4, 5, 7, 8, 9, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z y) (f x (f y x)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0881

/-!
## H0883
Law as stored: x = (((y*y)*x)*(y*z))*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<y,y>,x>,h1>,y,x)
Provenance: runs8/sweep/clause.jsonl:926 (id H0883, kind mask)
-/
namespace Cert_H0883

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.var 3)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.node (.var 1) (.var 2))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 0)) (.opq (.var 1) (.var 2)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .br [false, false], .clash, .clashSub [0, 1, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) x) (f y z)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0883

/-!
## H0886
Law as stored: x = y*(y*(x*(((y*(x*x))*y)*(z*y))))
Program (stored text, orientation law): S(z,y,h1) => C(y,<y,<x,<<<y,<x,x>>,y>,h1>>>,x)
Provenance: runs8/sweep/clause.jsonl:929 (id H0886, kind mask)
-/
namespace Cert_H0886

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.var 1)) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.var 1)) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.free (.free (.var 1) (.free (.var 0) (.var 0))) (.var 1)) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .clashSub [1, 2], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f (f y (f x x)) y) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0886

/-!
## H0893
Law as stored: x = ((((y*z)*y)*((x*x)*w))*(y*z))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,z,h2) => C(<<<h1,y>,<<x,x>,w>>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:936 (id H0893, kind mask)
-/
namespace Cert_H0893

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 5)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.node (.var 1) (.var 2))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.free (.var 0) (.var 0)) (.var 3))) (.opq (.var 1) (.var 2)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 3, 4, 8, 9], .clashSub [0, 2, 3, 7, 8], .br [false, true], .clashSub [0, 1, 3, 6], .clashSub [0, 1, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 1 [false], .clashSub [0, 1, 5, 6, 7], .clashSub [0, 2, 3, 7, 8, 9], .br [true, false], .clashSub [0, 5, 6], .clashSub [0, 1, 5, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) y) (f (f x x) w)) (f y z)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0893

/-!
## H0894
Law as stored: x = ((y*((y*y)*(x*z)))*x)*y
Program (stored text, orientation law): S(x,z,h1) => C(<<y,<<y,y>,h1>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:937 (id H0894, kind mask)
-/
namespace Cert_H0894

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 3))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 2)))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 2)))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .nobr, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clash, .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 3, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f y y) (f x z))) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0894

/-!
## H0898
Law as stored: x = (((((y*y)*z)*x)*((y*w)*y))*y)*y
Program (stored text, orientation law): S(y,w,h1) => C(<<<<<y,y>,z>,x>,<h1,y>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:941 (id H0898, kind mask)
-/
namespace Cert_H0898

def P : Program := [{ prem := [((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 0)) (.node (.var 4) (.var 1))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 0)) (.node (.node (.var 1) (.var 3)) (.var 1))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.var 0)) (.free (.opq (.var 1) (.var 3)) (.var 1))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.clash, .clashSub [0, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 2, 5, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f (f y y) z) x) (f (f y w) y)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0898

/-!
## H0905
Law as stored: x = ((y*y)*(x*((x*x)*z)))*(y*z)
Program (stored text, orientation law): S(y,z,h1) => C(<<y,y>,<x,<<x,x>,z>>>,h1,x)
Provenance: runs8/sweep/clause.jsonl:948 (id H0905, kind mask)
-/
namespace Cert_H0905

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 0) (.node (.node (.var 0) (.var 0)) (.var 2)))), (.var 3), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.node (.node (.var 0) (.var 0)) (.var 2)))) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.var 0) (.free (.free (.var 0) (.var 0)) (.var 2))))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 5], .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f x (f (f x x) z))) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0905

/-!
## H0908
Law as stored: x = (((y*y)*y)*((x*z)*x))*(y*(y*y))
Program (stored text, orientation law): S(x,z,h1) => C(<<<y,y>,y>,<h1,x>>,<y,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:951 (id H0908, kind mask)
-/
namespace Cert_H0908

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.var 3) (.var 0))), (.node (.var 1) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.node (.var 1) (.node (.var 1) (.var 1))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.free (.var 1) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [1, 7], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) (f (f x z) x)) (f y (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0908

/-!
## H0915
Law as stored: x = (((((y*y)*y)*(y*(z*y)))*x)*y)*y
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<<<<<y,y>,y>,h2>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:958 (id H0915, kind mask)
-/
namespace Cert_H0915

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 4)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.var 1) (.node (.var 2) (.var 1)))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.opq (.var 1) (.opq (.var 2) (.var 1)))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.clash, .clashSub [0, 2], .nobr, .nobr, .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) y) (f y (f z y))) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0915

/-!
## H0920
Law as stored: x = (((y*((y*(y*y))*z))*y)*x)*y
Program (stored text, orientation law): S(<y,<y,y>>,z,h1) => C(<<<y,h1>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:963 (id H0920, kind mask)
-/
namespace Cert_H0920

def P : Program := [{ prem := [((.node (.var 1) (.node (.var 1) (.var 1))), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 3)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.var 2))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.opq (.free (.var 1) (.free (.var 1) (.var 1))) (.var 2))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.var 2))))]
def I : List Ins := [.clash, .clash, .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f y (f y y)) z)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0920

/-!
## H0925
Law as stored: x = (((y*y)*((x*x)*((z*w)*z)))*y)*y
Program (stored text, orientation law): S(z,w,h1) => C(<<<y,y>,<<x,x>,<h1,z>>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:968 (id H0925, kind mask)
-/
namespace Cert_H0925

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 0)) (.node (.var 4) (.var 2)))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 0)) (.node (.node (.var 2) (.var 3)) (.var 2)))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.free (.free (.var 0) (.var 0)) (.free (.opq (.var 2) (.var 3)) (.var 2)))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3))))]
def I : List Ins := [.clash, .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4], .clashSub [0, 6], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 6], .clashSub [0, 8], .clashSub [0, 2, 3, 4, 5, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) (f (f x x) (f (f z w) z))) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0925

/-!
## H0929
Law as stored: x = y*((x*((z*y)*(y*y)))*y)
Program (stored text, orientation law): S(z,y,h1) => C(y,<<x,<h1,<y,y>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:971 (id H0929, kind mask)
-/
namespace Cert_H0929

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 3) (.node (.var 1) (.var 1)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.var 1)) (.free (.var 1) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z y) (f y y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0929

/-!
## H0930
Law as stored: x = y*((x*(((z*(y*x))*y)*(y*y)))*y)
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) & S(h2,y,h3) => C(y,<<x,<h3,<y,y>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:972 (id H0930, kind mask)
-/
namespace Cert_H0930

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 5) (.node (.var 1) (.var 1)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.var 1)) (.node (.var 1) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.opq (.var 2) (.opq (.var 1) (.var 0))) (.var 1)) (.free (.var 1) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 10, 11], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 10, 11], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z (f y x)) y) (f y y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0930

/-!
## H0939
Law as stored: x = y*(y*(((z*(y*x))*(x*x))*y))
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) => C(y,<y,<<h2,<x,x>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:981 (id H0939, kind mask)
-/
namespace Cert_H0939

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 4) (.node (.var 0) (.var 0))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.var 2) (.opq (.var 1) (.var 0))) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 3, 4, 7, 8], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 3, 4, 7, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [1, 2, 3, 4, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f z (f y x)) (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0939

/-!
## H0948
Law as stored: x = (((y*y)*(y*y))*((x*(z*w))*x))*y
Program (stored text, orientation law): S(z,w,h1) & S(x,h1,h2) => C(<<<y,y>,<y,y>>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:990 (id H0948, kind mask)
-/
namespace Cert_H0948

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 1))) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.node (.var 2) (.var 3))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.free (.var 1) (.var 1))) (.free (.opq (.var 0) (.opq (.var 2) (.var 3))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 3)))))]
def I : List Ins := [.clash, .clashSub [0, 1], .clashSub [0, 1], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 6], .clashSub [0, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 8], .clashSub [0, 3, 4, 5, 6, 7, 10], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 8], .clashSub [0, 3, 4, 5, 6, 10], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 10], .clashSub [0, 3, 4, 5, 6, 7, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) (f y y)) (f (f x (f z w)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0948

#print axioms Cert_H0881.model
#print axioms Cert_H0883.model
#print axioms Cert_H0886.model
#print axioms Cert_H0893.model
#print axioms Cert_H0894.model
#print axioms Cert_H0898.model
#print axioms Cert_H0905.model
#print axioms Cert_H0908.model
#print axioms Cert_H0915.model
#print axioms Cert_H0920.model
#print axioms Cert_H0925.model
#print axioms Cert_H0929.model
#print axioms Cert_H0930.model
#print axioms Cert_H0939.model
#print axioms Cert_H0948.model

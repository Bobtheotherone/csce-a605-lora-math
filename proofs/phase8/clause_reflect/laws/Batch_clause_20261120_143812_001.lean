import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_143812_001
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0055
Law as stored: x = ((y*((x*z)*(y*x)))*x)*y
Program (stored text, orientation law): S(x,z,h1) & S(y,x,h2) & S(h1,h2,h3) => C(<<y,h3>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:104 (id H0055, kind mask)
-/
namespace Cert_H0055

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.node (.var 1) (.var 5)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 0)))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.opq (.opq (.var 0) (.var 2)) (.opq (.var 1) (.var 0)))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 5, 6], .split 4 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9, 10], .split 3 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5, 7, 8, 9, 10, 13, 14, 15], .clashSub [0, 1, 3, 4, 5, 6, 9, 10, 11], .clashSub [0, 1, 2, 7, 8], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [1, 2, 3, 4, 5], .br [false, false], .split 1 [false], .split 6 [false], .split 6 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10], .split 5 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5, 8, 9, 10, 12, 13, 14, 15], .clashSub [0, 1, 4, 5, 6, 8, 9, 10, 11], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f x z) (f y x))) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0055

/-!
## H0058
Law as stored: x = y*((x*((z*(y*x))*(y*y)))*y)
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) => C(y,<<x,<h2,<y,y>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:107 (id H0058, kind mask)
-/
namespace Cert_H0058

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 4) (.node (.var 1) (.var 1)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.node (.var 1) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.opq (.var 1) (.var 0))) (.free (.var 1) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 5, 7, 8], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 6, 7, 9], .clashSub [0, 1, 2, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z (f y x)) (f y y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0058

/-!
## H0064
Law as stored: x = y*((x*((z*x)*x))*((y*y)*y))
Program (stored text, orientation law): S(z,x,h1) & S(h1,x,h2) => C(y,<<x,h2>,<<y,y>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:113 (id H0064, kind mask)
-/
namespace Cert_H0064

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.node (.var 1) (.var 1)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.var 0))) (.node (.node (.var 1) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 0)) (.var 0))) (.free (.free (.var 1) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 9, 10, 11, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z x) x)) (f (f y y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0064

/-!
## H0066
Law as stored: x = y*((x*((x*y)*x))*(z*(y*(y*y))))
Program (stored text, orientation law): S(x,y,h1) & S(h1,x,h2) => C(y,<<x,h2>,<z,<y,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:115 (id H0066, kind mask)
-/
namespace Cert_H0066

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 2) (.node (.var 1) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.var 0))) (.node (.var 2) (.node (.var 1) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 0) (.var 1)) (.var 0))) (.free (.var 2) (.free (.var 1) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 5, 6, 7], .clashSub [0, 1, 4, 5, 6], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [1, 2, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 5, 6, 7], .clashSub [0, 1, 4, 5, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [1, 2, 9], .clashSub [1, 2, 3, 6, 7, 8, 9, 10], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f x y) x)) (f z (f y (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0066

/-!
## H0068
Law as stored: x = (((y*(y*((x*z)*y)))*y)*x)*y
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) & S(y,h2,h3) & S(y,h3,h4) => C(<<h4,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:118 (id H0068, kind mask)
-/
namespace Cert_H0068

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.var 6) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 1)))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.opq (.opq (.var 0) (.var 2)) (.var 1)))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2], .clash, .clashSub [1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 7 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 8, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 10, 11, 12], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 8, 9, 10, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 10, 11, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y (f (f x z) y))) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0068

/-!
## H0070
Law as stored: x = y*((x*(z*x))*(y*(x*y)))
Program (stored text, orientation law): S(z,x,h1) & S(x,y,h2) => C(y,<<x,h1>,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:120 (id H0070, kind mask)
-/
namespace Cert_H0070

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.node (.var 0) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.var 1) (.opq (.var 0) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f z x)) (f y (f x y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0070

/-!
## H0074
Law as stored: x = y*((x*((z*w)*x))*(y*y))
Program (stored text, orientation law): S(z,w,h1) & S(h1,x,h2) => C(y,<<x,h2>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:124 (id H0074, kind mask)
-/
namespace Cert_H0074

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 3)) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 3)) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f z w) x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0074

/-!
## H0079
Law as stored: x = y*(x*(y*((z*y)*(x*y))))
Program (stored text, orientation law): S(z,y,h1) & S(x,y,h2) => C(y,<x,<y,<h1,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:129 (id H0079, kind mask)
-/
namespace Cert_H0079

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 3) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.opq (.var 2) (.var 1)) (.opq (.var 0) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 5, 6, 7], .br [false, false], .split 0 [false], .split 2 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 8], .clashSub [1, 2, 3, 6, 7, 10], .clashSub [0, 1, 3, 5, 6, 9], .split 2 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 10], .clashSub [1, 2, 3, 8, 9, 12], .clashSub [0, 1, 4, 5, 7, 8, 11], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 1, 4, 5, 6, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f z y) (f x y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0079

/-!
## H0083
Law as stored: x = y*((x*((y*x)*x))*(z*(y*(y*y))))
Program (stored text, orientation law): S(y,x,h1) & S(h1,x,h2) => C(y,<<x,h2>,<z,<y,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:133 (id H0083, kind mask)
-/
namespace Cert_H0083

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 2) (.node (.var 1) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 0)) (.var 0))) (.node (.var 2) (.node (.var 1) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 1) (.var 0)) (.var 0))) (.free (.var 2) (.free (.var 1) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 5, 6, 7], .clashSub [0, 1, 4, 5, 6], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .clashSub [1, 2, 5], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 5, 6, 7], .clashSub [0, 1, 4, 5, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 5, 6, 7], .clashSub [0, 1, 4, 5, 6], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y x) x)) (f z (f y (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0083

/-!
## H0084
Law as stored: x = ((y*(x*z))*((y*y)*x))*(y*w)
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(y,w,h3) => C(<h2,<<y,y>,x>>,h3,x)
Provenance: runs8/sweep/clause.jsonl:134 (id H0084, kind mask)
-/
namespace Cert_H0084

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 1), (.var 3), (.var 6))], head := ((.node (.var 5) (.node (.node (.var 1) (.var 1)) (.var 0))), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.node (.var 1) (.var 1)) (.var 0))) (.node (.var 1) (.var 3)))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.free (.free (.var 1) (.var 1)) (.var 0)))
def m1 : MTm := (.opq (.var 1) (.var 3))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 7, 8], .br [false, false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .br [false, false], .br [false, false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 7, 8, 9], .br [false, false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .br [false, false]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f x z)) (f (f y y) x)) (f y w) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0084

/-!
## H0087
Law as stored: x = y*((x*(((z*((w*y)*y))*y)*y))*y)
Program (stored text, orientation law): S(w,y,h1) & S(h1,y,h2) & S(z,h2,h3) => C(y,<<x,<<h3,y>,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:137 (id H0087, kind mask)
-/
namespace Cert_H0087

def P : Program := [{ prem := [((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5)), ((.var 2), (.var 5), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 6) (.var 1)) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.node (.node (.var 3) (.var 1)) (.var 1))) (.var 1)) (.var 1))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.opq (.var 2) (.opq (.opq (.var 3) (.var 1)) (.var 1))) (.var 1)) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 1)))), (.var (.opq (.node (.node (.var 3) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.node (.var 3) (.var 1)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f (f z (f (f w y) y)) y) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0087

/-!
## H0089
Law as stored: x = ((y*y)*((x*(((z*y)*z)*y))*x))*y
Program (stored text, orientation law): S(z,y,h1) & S(x,<<h1,z>,y>,h2) => C(<<y,y>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:139 (id H0089, kind mask)
-/
namespace Cert_H0089

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.node (.node (.var 3) (.var 2)) (.var 1)), (.var 4))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.var 2)) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.free (.free (.opq (.var 2) (.var 1)) (.var 2)) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.var 2)) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 9], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f x (f (f (f z y) z) y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0089

/-!
## H0100
Law as stored: x = (y*y)*(y*(x*((z*y)*y)))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(<y,y>,<y,<x,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:149 (id H0100, kind mask)
-/
namespace Cert_H0100

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 1) (.node (.var 0) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.opq (.opq (.var 2) (.var 1)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .br [false, true], .split 1 [false], .clashSub [0, 2, 3, 4], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13], .clashSub [1, 2, 4, 5, 6, 7, 8, 10, 11, 12], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 7, 9], .clashSub [1, 2, 4, 5, 6, 8], .split 3 [false], .clashSub [0, 1, 7], .clashSub [1, 2, 3, 9], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 4, 5, 6, 7, 8, 10], .clashSub [0, 4, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f y (f x (f (f z y) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0100

/-!
## H0102
Law as stored: x = ((((y*y)*((y*z)*(w*w)))*x)*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,<w,w>,h2) => C(<<<<y,y>,h2>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:151 (id H0102, kind mask)
-/
namespace Cert_H0102

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.node (.var 3) (.var 3)), (.var 5))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 5)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 1) (.var 2)) (.node (.var 3) (.var 3)))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.opq (.var 1) (.var 2)) (.free (.var 3) (.var 3)))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 3) (.var 3)))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 5], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10], .clashSub [0, 2, 3, 4, 6, 7, 8, 11, 12], .clashSub [0, 3, 5, 7, 10, 11], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 1], .br [false, false], .clashSub [0, 7], .clashSub [0, 2, 3, 5, 6, 8], .clashSub [0, 2, 3, 7, 9], .clashSub [0, 9], .clashSub [0, 2, 3, 4, 7, 8, 10], .clashSub [0, 2, 3, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y y) (f (f y z) (f w w))) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0102

/-!
## H0103
Law as stored: x = y*((x*(((z*(y*y))*y)*(x*y)))*y)
Program (stored text, orientation law): S(x,y,h1) => C(y,<<x,<<<z,<y,y>>,y>,h1>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:152 (id H0103, kind mask)
-/
namespace Cert_H0103

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.var 1)) (.var 3))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.var 1)) (.node (.var 0) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.free (.var 2) (.free (.var 1) (.var 1))) (.var 1)) (.opq (.var 0) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .clashSub [1, 2], .clash, .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z (f y y)) y) (f x y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0103

/-!
## H0106
Law as stored: x = y*((x*(y*(x*y)))*((z*x)*y))
Program (stored text, orientation law): S(x,y,h1) & S(z,x,h2) & S(h2,y,h3) => C(y,<<x,<y,h1>>,h3>,x)
Provenance: runs8/sweep/clause.jsonl:155 (id H0106, kind mask)
-/
namespace Cert_H0106

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 1) (.var 3))) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.node (.var 0) (.var 1)))) (.node (.node (.var 2) (.var 0)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 1) (.opq (.var 0) (.var 1)))) (.opq (.opq (.var 2) (.var 0)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 8, 9], .clashSub [0, 1, 2, 4], .split 0 [false], .split 4 [false], .clashSub [0, 1, 3, 4, 7], .clashSub [1, 2, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 7, 8], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 5, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y (f x y))) (f (f z x) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0106

/-!
## H0108
Law as stored: x = (y*y)*((x*(((x*x)*x)*(z*z)))*z)
Program (stored text, orientation law): S(<x,x>,x,h1) => C(<y,y>,<<x,<h1,<z,z>>>,z>,x)
Provenance: runs8/sweep/clause.jsonl:157 (id H0108, kind mask)
-/
namespace Cert_H0108

def P : Program := [{ prem := [((.node (.var 0) (.var 0)), (.var 0), (.var 3))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.node (.var 3) (.node (.var 2) (.var 2)))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.node (.var 0) (.var 0)) (.var 0)) (.node (.var 2) (.var 2)))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.free (.var 0) (.var 0)) (.var 0)) (.free (.var 2) (.var 2)))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 1], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 4, 5, 7, 8], .clashSub [0, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 6], .clashSub [0, 2, 3, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f (f (f x x) x) (f z z))) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0108

#print axioms Cert_H0055.model
#print axioms Cert_H0058.model
#print axioms Cert_H0064.model
#print axioms Cert_H0066.model
#print axioms Cert_H0068.model
#print axioms Cert_H0070.model
#print axioms Cert_H0074.model
#print axioms Cert_H0079.model
#print axioms Cert_H0083.model
#print axioms Cert_H0084.model
#print axioms Cert_H0087.model
#print axioms Cert_H0089.model
#print axioms Cert_H0100.model
#print axioms Cert_H0102.model
#print axioms Cert_H0103.model
#print axioms Cert_H0106.model
#print axioms Cert_H0108.model

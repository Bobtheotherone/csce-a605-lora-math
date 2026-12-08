import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144334_013
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0954
Law as stored: x = ((y*y)*((x*((y*z)*y))*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,<h1,y>,h2) => C(<<y,y>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:995 (id H0954, kind mask)
-/
namespace Cert_H0954

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.node (.var 3) (.var 1)), (.var 4))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.free (.opq (.var 1) (.var 2)) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 6, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f x (f (f y z) y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0954

/-!
## H0962
Law as stored: x = ((((y*x)*(x*z))*(y*y))*x)*y
Program (stored text, orientation law): S(y,x,h1) & S(x,z,h2) & S(h1,h2,h3) => C(<<h3,<y,y>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1003 (id H0962, kind mask)
-/
namespace Cert_H0962

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.node (.var 1) (.var 1))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.node (.var 0) (.var 2))) (.node (.var 1) (.var 1))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.var 0)) (.opq (.var 0) (.var 2))) (.free (.var 1) (.var 1))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 3, 6, 7, 8], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 7, 9, 10, 11], .clashSub [0, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13], .clashSub [0, 2, 3, 5, 6, 8, 10, 11, 12], .clashSub [0, 1], .clash, .clashSub [0, 1, 2, 4, 5, 8], .br [false, false], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11], .clashSub [0, 1, 3, 6, 7, 8, 10], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1], .split 3 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 13], .clashSub [0, 1, 7, 8, 9, 10, 12], .clashSub [0, 1, 2, 4, 5, 10], .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 6, 7, 8, 10, 11], .clashSub [0, 1, 3, 5, 6, 7, 8, 10, 11], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 7, 8], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 10, 11], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 12, 13], .clashSub [0, 1, 3, 5, 6, 7, 8, 11, 12], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 9, 10], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 12, 13], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 14, 15], .clashSub [0, 1, 3, 5, 6, 7, 8, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y x) (f x z)) (f y y)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0962

/-!
## H0973
Law as stored: x = (y*y)*((x*((x*x)*(z*z)))*(w*z))
Program (stored text, orientation law): S(w,z,h1) => C(<y,y>,<<x,<<x,x>,<z,z>>>,h1>,x)
Provenance: runs8/sweep/clause.jsonl:1014 (id H0973, kind mask)
-/
namespace Cert_H0973

def P : Program := [{ prem := [((.var 3), (.var 2), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.node (.node (.var 0) (.var 0)) (.node (.var 2) (.var 2)))) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 0) (.var 0)) (.node (.var 2) (.var 2)))) (.node (.var 3) (.var 2))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.var 0) (.var 0)) (.free (.var 2) (.var 2)))) (.opq (.var 3) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 2))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 4], .nobr, .clashSub [0, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y y) (f (f x (f (f x x) (f z z))) (f w z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0973

/-!
## H0974
Law as stored: x = y*(y*((x*y)*((x*(y*y))*(z*y))))
Program (stored text, orientation law): S(x,y,h1) & S(z,y,h2) => C(y,<y,<h1,<<x,<y,y>>,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:1015 (id H0974, kind mask)
-/
namespace Cert_H0974

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 3) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.free (.free (.var 0) (.free (.var 1) (.var 1))) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [1, 2], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 4, 6, 9], .clashSub [0, 1], .clashSub [1, 2], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 7, 9], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 4, 6, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x y) (f (f x (f y y)) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0974

/-!
## H0984
Law as stored: x = y*(y*((x*((z*x)*(y*x)))*y))
Program (stored text, orientation law): S(z,x,h1) & S(y,x,h2) => C(y,<y,<<x,<h1,h2>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1025 (id H0984, kind mask)
-/
namespace Cert_H0984

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.node (.var 3) (.var 4))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.node (.var 1) (.var 0)))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.free (.opq (.var 2) (.var 0)) (.opq (.var 1) (.var 0)))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 5, 6], .clashSub [1, 2, 3, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 5, 6], .clashSub [1, 2, 3, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x (f (f z x) (f y x))) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0984

/-!
## H0993
Law as stored: x = ((y*(x*z))*((y*y)*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) => C(<h2,<<y,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1034 (id H0993, kind mask)
-/
namespace Cert_H0993

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 4) (.node (.node (.var 1) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.free (.free (.var 1) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f x z)) (f (f y y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0993

/-!
## H0998
Law as stored: x = ((y*(y*z))*(x*x))*(((y*y)*w)*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<h2,<x,x>>,<<<y,y>,w>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1039 (id H0998, kind mask)
-/
namespace Cert_H0998

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 5) (.node (.var 0) (.var 0))), (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.var 0) (.var 0))) (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 1)))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 3)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.nobr, .nobr, .split 1 [false], .clash, .clashSub [0, 2, 3, 4], .clashSub [1, 2], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 4], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 2, 3, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f y z)) (f x x)) (f (f (f y y) w) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0998

/-!
## H1001
Law as stored: x = y*((x*(y*x))*(x*(y*(z*y))))
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) & S(x,<y,h2>,h3) => C(y,<<x,h1>,h3>,x)
Provenance: runs8/sweep/clause.jsonl:1042 (id H1001, kind mask)
-/
namespace Cert_H1001

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 0), (.node (.var 1) (.var 4)), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.opq (.var 0) (.free (.var 1) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3, 6], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 9], .clashSub [1, 2, 3, 4, 6, 7, 8, 11], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 8, 9], .split 4 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .br [false, true], .split 0 [true], .clashSub [0, 1, 2, 3, 8], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 11], .clashSub [1, 2, 3, 4, 6, 7, 8, 13], .split 2 [true], .clashSub [0, 3, 4, 5, 7], .split 0 [false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 8, 9, 10, 12], .clashSub [1, 2, 3, 6], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 7, 10, 11, 12, 14], .clashSub [1, 2, 4, 5, 7, 8, 9, 12, 13, 14, 16], .split 1 [false], .split 2 [false], .clashSub [0, 1, 5, 6, 7, 10, 11, 12, 14], .clashSub [1, 2, 3, 8], .split 2 [false], .clashSub [0, 2, 3, 7, 8, 9, 12, 13, 14, 16], .clashSub [1, 2, 4, 5, 9, 10, 11, 14, 15, 16, 18], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .br [false, true], .split 0 [true], .clashSub [0, 1, 2, 3, 6], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 9], .clashSub [1, 2, 3, 4, 6, 7, 8, 11], .split 1 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 2, 5, 6, 7, 11, 12], .clashSub [1, 2, 3, 7, 8, 9, 10, 13, 14], .clashSub [1, 2, 3, 7, 8, 9], .split 0 [true], .clashSub [0, 2, 3, 4, 7, 8, 9], .split 2 [false], .clashSub [0, 1, 2, 3, 7, 10, 11, 12], .clashSub [1, 2, 3, 4, 5, 9, 12, 13, 14], .split 1 [false], .split 3 [false], .clashSub [0, 1, 6, 7, 8, 9, 12, 13], .clashSub [1, 2, 3, 8, 9, 10, 11, 14, 15], .split 0 [true], .clashSub [0, 2, 3, 9, 10, 11], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 12, 13, 14], .clashSub [1, 2, 3, 4, 7, 8, 14, 15, 16], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .br [false, true], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .split 7 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16], .split 2 [false], .clashSub [0, 3, 4, 5, 7], .split 5 [true], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 13, 14], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 8, 9, 10, 11, 13, 16, 17], .clashSub [1, 2, 3, 4, 7, 8, 10, 11, 12, 13, 15, 18, 19]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y x)) (f x (f y (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1001

/-!
## H1009
Law as stored: x = (((((y*x)*y)*(y*z))*x)*y)*y
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) => C(<<<<h1,y>,h2>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1050 (id H1009, kind mask)
-/
namespace Cert_H1009

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.node (.var 3) (.var 1)) (.var 4)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.var 1) (.var 2))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.opq (.var 1) (.var 2))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 3, 4], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 7, 8], .clashSub [0, 2, 3, 5, 7, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 10, 11], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 5, 6, 7], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 2, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) y) (f y z)) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1009

/-!
## H1013
Law as stored: x = y*((x*x)*(y*((z*y)*y)))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(y,<<x,x>,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:1054 (id H1013, kind mask)
-/
namespace Cert_H1013

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.var 1) (.opq (.opq (.var 2) (.var 1)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [1, 2, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 4], .split 3 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 2, 4, 5, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x x) (f y (f (f z y) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1013

/-!
## H1018
Law as stored: x = y*(y*(x*(((y*z)*y)*(y*(x*y)))))
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) & S(x,y,h3) => C(y,<y,<x,<h2,<y,h3>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1059 (id H1018, kind mask)
-/
namespace Cert_H1018

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 4) (.node (.var 1) (.var 5))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 1) (.node (.var 0) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.opq (.var 1) (.var 2)) (.var 1)) (.free (.var 1) (.opq (.var 0) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 6, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f (f y z) y) (f y (f x y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1018

/-!
## H1020
Law as stored: x = y*((x*(y*x))*(z*(y*y)))
Program (stored text, orientation law): S(y,x,h1) & S(z,<y,y>,h2) => C(y,<<x,h1>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:1061 (id H1020, kind mask)
-/
namespace Cert_H1020

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.node (.var 1) (.var 1)), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 2) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.opq (.var 2) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 1)))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6, 7], .br [false, false], .split 1 [true], .clash, .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 6, 10, 11], .split 1 [true], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 6, 7, 9, 10, 11, 12], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 6, 12, 13], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6, 7], .br [false, false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13], .split 1 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 10, 11], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13], .split 4 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13], .clashSub [1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y x)) (f z (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1020

/-!
## H1022
Law as stored: x = ((((y*(z*y))*y)*y)*x)*(y*(y*y))
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<<<h2,y>,y>,x>,<y,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1063 (id H1022, kind mask)
-/
namespace Cert_H1022

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 1)) (.var 0)), (.node (.var 1) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 1))))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.free (.var 1) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 2, 5], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 8], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z y)) y) y) x) (f y (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1022

/-!
## H1023
Law as stored: x = y*(x*(y*(y*(((z*y)*y)*y))))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) & S(h2,y,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:1064 (id H1023, kind mask)
-/
namespace Cert_H1023

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.opq (.var 2) (.var 1)) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f (f z y) y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1023

/-!
## H1027
Law as stored: x = y*(((x*(y*x))*y)*(y*(z*y)))
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) => C(y,<<<x,h1>,y>,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:1068 (id H1027, kind mask)
-/
namespace Cert_H1027

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.node (.var 0) (.var 3)) (.var 1)) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.var 1)) (.node (.var 1) (.node (.var 2) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.var 1)) (.free (.var 1) (.opq (.var 2) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x (f y x)) y) (f y (f z y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1027

/-!
## H1032
Law as stored: x = ((y*((x*((x*y)*z))*x))*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(h1,z,h2) & S(x,h2,h3) => C(<<y,<h3,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1073 (id H1032, kind mask)
-/
namespace Cert_H1032

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.var 1) (.node (.var 5) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.var 2))) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.opq (.var 0) (.opq (.opq (.var 0) (.var 1)) (.var 2))) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4], .clash, .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 5, 7], .clashSub [0, 2, 3, 6, 8], .clashSub [1, 2, 3, 4, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 2, 3, 9, 10], .br [false, false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 2, 3, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 10, 11], .clashSub [0, 2, 3, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f x (f (f x y) z)) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1032

/-!
## H1042
Law as stored: x = (((y*(y*z))*y)*x)*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<h2,y>,x>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:1083 (id H1042, kind mask)
-/
namespace Cert_H1042

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.var 4) (.var 1)) (.var 0)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)) (.var 0)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1)) (.var 0))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13], .clashSub [0, 1], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y z)) y) x) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1042

#print axioms Cert_H0954.model
#print axioms Cert_H0962.model
#print axioms Cert_H0973.model
#print axioms Cert_H0974.model
#print axioms Cert_H0984.model
#print axioms Cert_H0993.model
#print axioms Cert_H0998.model
#print axioms Cert_H1001.model
#print axioms Cert_H1009.model
#print axioms Cert_H1013.model
#print axioms Cert_H1018.model
#print axioms Cert_H1020.model
#print axioms Cert_H1022.model
#print axioms Cert_H1023.model
#print axioms Cert_H1027.model
#print axioms Cert_H1032.model
#print axioms Cert_H1042.model

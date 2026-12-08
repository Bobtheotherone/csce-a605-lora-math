import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144747_025
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H1984
Law as stored: x = (((y*y)*(((x*y)*(x*z))*x))*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(x,z,h2) => C(<<<y,y>,<<h1,h2>,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2007 (id H1984, kind mask)
-/
namespace Cert_H1984

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 3) (.var 4)) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.var 2))) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.free (.free (.opq (.var 0) (.var 1)) (.opq (.var 0) (.var 2))) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 4, 6], .clashSub [0, 8], .clashSub [0, 2, 3, 4, 8, 9], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 8], .clashSub [0, 2, 3, 7, 8, 9], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 10], .clashSub [0, 2, 3, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f (f (f x y) (f x z)) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1984

/-!
## H1990
Law as stored: x = ((((y*x)*(x*z))*y)*(x*x))*y
Program (stored text, orientation law): S(y,x,h1) & S(x,z,h2) & S(h1,h2,h3) => C(<<h3,y>,<x,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2013 (id H1990, kind mask)
-/
namespace Cert_H1990

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.var 1)) (.node (.var 0) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.node (.var 0) (.var 2))) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.var 0)) (.opq (.var 0) (.var 2))) (.var 1)) (.free (.var 0) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 1], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11], .clashSub [0, 2, 3, 4, 7, 8, 10], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 12], .clash, .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 8], .br [false, true], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10], .split 1 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 8, 9, 11], .clashSub [0, 2, 3, 7, 8, 9, 10, 11, 13], .clashSub [0, 2, 3, 5, 6, 7, 8, 12], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 3 [false], .split 4 [false], .clashSub [0, 1, 3, 6, 8], .clashSub [0, 2, 3, 5, 8, 10], .clashSub [0, 1, 4, 7, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .split 3 [false], .split 4 [false], .clashSub [0, 1, 2, 5, 9], .clashSub [0, 2, 3, 4, 7, 11], .clashSub [0, 1, 3, 6, 10], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1], .clashSub [0, 3, 5, 6, 7, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y x) (f x z)) y) (f x x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1990

/-!
## H1996
Law as stored: x = ((((y*(z*y))*y)*y)*x)*(y*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<<<h2,y>,y>,x>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2019 (id H1996, kind mask)
-/
namespace Cert_H1996

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 1)) (.var 0)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 2, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 7], .clashSub [0, 2, 3, 5, 6, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z y)) y) y) x) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1996

/-!
## H1999
Law as stored: x = ((((y*(z*z))*y)*x)*(y*w))*y
Program (stored text, orientation law): S(y,<z,z>,h1) & S(y,w,h2) => C(<<<h1,y>,x>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:2022 (id H1999, kind mask)
-/
namespace Cert_H1999

def P : Program := [{ prem := [((.var 1), (.node (.var 2) (.var 2)), (.var 4)), ((.var 1), (.var 3), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 0)) (.var 5)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 2))) (.var 1)) (.var 0)) (.node (.var 1) (.var 3))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.free (.var 2) (.var 2))) (.var 1)) (.var 0)) (.opq (.var 1) (.var 3)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 2))))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f z z)) y) x) (f y w)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1999

/-!
## H2007
Law as stored: x = ((y*(((x*(x*y))*z)*x))*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(x,h1,h2) & S(h2,z,h3) => C(<<y,<h3,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2030 (id H2007, kind mask)
-/
namespace Cert_H2007

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.node (.node (.var 1) (.node (.var 5) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 2)) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.opq (.opq (.var 0) (.opq (.var 0) (.var 1))) (.var 2)) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 3, 4], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 7, 8, 9], .clashSub [0, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13], .clash, .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 3, 4], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 3, 7, 8], .clashSub [1, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 2, 3, 9, 10], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 10, 11], .clashSub [0, 2, 3, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f x (f x y)) z) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2007

/-!
## H2017
Law as stored: x = (((y*(y*z))*y)*((x*w)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(x,w,h3) => C(<<h2,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2040 (id H2017, kind mask)
-/
namespace Cert_H2017

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 0), (.var 3), (.var 6))], head := ((.node (.node (.var 5) (.var 1)) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)) (.node (.node (.var 0) (.var 3)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1)) (.free (.opq (.var 0) (.var 3)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 0) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 8, 9, 10, 11], .clashSub [0, 2, 3, 7, 8, 9, 10], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 8, 9, 10, 11], .clashSub [0, 2, 3, 4, 10, 11, 12, 13], .clashSub [0, 2, 3, 9, 10, 11, 12], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 7, 9, 10, 11, 12], .clashSub [0, 2, 3, 4, 5, 9, 11, 12, 13, 14], .clashSub [0, 2, 3, 4, 8, 10, 11, 12, 13], .clashSub [0, 2, 3, 7, 9, 10, 11, 12], .clashSub [0, 1, 2, 3], .split 2 [false], .split 6 [false], .split 5 [false], .clashSub [0, 1, 2, 3, 9, 11, 12, 13, 14], .clashSub [0, 2, 3, 4, 5, 11, 13, 14, 15, 16], .clashSub [0, 2, 3, 4, 10, 12, 13, 14, 15], .clashSub [0, 2, 3, 9, 11, 12, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y (f y z)) y) (f (f x w) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2017

/-!
## H2018
Law as stored: x = ((y*z)*((x*(y*y))*(x*x)))*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(x,<y,y>,h2) => C(<h1,<h2,<x,x>>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2041 (id H2018, kind mask)
-/
namespace Cert_H2018

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.node (.var 1) (.var 1)), (.var 4))], head := ((.node (.var 3) (.node (.var 4) (.node (.var 0) (.var 0)))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 0) (.var 0)))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 0) (.free (.var 1) (.var 1))) (.free (.var 0) (.var 0))))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 1)))))]
def I : List Ins := [.br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f x (f y y)) (f x x))) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2018

/-!
## H2026
Law as stored: x = y*((x*(((x*z)*y)*x))*(y*y))
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) & S(h2,x,h3) => C(y,<<x,h3>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2049 (id H2026, kind mask)
-/
namespace Cert_H2026

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 0) (.var 2)) (.var 1)) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.opq (.var 0) (.var 2)) (.var 1)) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 0) (.var 2)) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [1, 2, 5, 6, 7, 8, 9, 10], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f x z) y) x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2026

/-!
## H2028
Law as stored: x = ((((y*(z*(w*y)))*y)*x)*y)*y
Program (stored text, orientation law): S(w,y,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<<<h3,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2051 (id H2028, kind mask)
-/
namespace Cert_H2028

def P : Program := [{ prem := [((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 6) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 1)))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.opq (.var 3) (.var 1)))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f z (f w y))) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2028

/-!
## H2029
Law as stored: x = (((((y*x)*z)*y)*((y*y)*x))*y)*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) => C(<<<h2,y>,<<y,y>,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2052 (id H2029, kind mask)
-/
namespace Cert_H2029

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.var 1)) (.free (.free (.var 1) (.var 1)) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 4, 6], .clashSub [0, 2], .clashSub [0, 4, 5, 6, 8], .clashSub [0, 2, 3, 5, 7, 9], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6, 8, 9], .clashSub [0, 2, 5, 6, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) z) y) (f (f y y) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2029

/-!
## H2030
Law as stored: x = (y*y)*(y*((x*(z*x))*(y*y)))
Program (stored text, orientation law): S(z,x,h1) => C(<y,y>,<y,<<x,h1>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2053 (id H2030, kind mask)
-/
namespace Cert_H2030

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.node (.var 1) (.var 1)), (.node (.var 1) (.node (.node (.var 0) (.var 3)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [1, 5], .split 0 [false], .clashSub [0, 2, 3, 7], .clashSub [1, 4, 5, 7, 8, 9], .clashSub [0, 4], .clashSub [0, 1], .clashSub [1, 7], .split 0 [false], .clashSub [0, 2, 3, 9], .clashSub [1, 4, 5, 7, 8, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f y (f (f x (f z x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2030

/-!
## H2036
Law as stored: x = y*(x*(((z*x)*(y*y))*y))
Program (stored text, orientation law): S(z,x,h1) => C(y,<x,<<h1,<y,y>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2059 (id H2036, kind mask)
-/
namespace Cert_H2036

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.var 0) (.node (.node (.var 3) (.node (.var 1) (.var 1))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 2) (.var 0)) (.node (.var 1) (.var 1))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.free (.opq (.var 2) (.var 0)) (.free (.var 1) (.var 1))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.nobr, .clash, .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clash, .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f (f z x) (f y y)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2036

/-!
## H2038
Law as stored: x = ((y*z)*((y*((x*(x*y))*x))*y))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) & S(x,h2,h3) => C(<h1,<<y,<h3,x>>,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2061 (id H2038, kind mask)
-/
namespace Cert_H2038

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.var 3) (.node (.node (.var 1) (.node (.var 5) (.var 0))) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 0))) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 1) (.free (.opq (.var 0) (.opq (.var 0) (.var 1))) (.var 0))) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 5, 10], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 10], .clashSub [0, 2, 3, 4, 5, 12], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 12], .clashSub [0, 2, 3, 4, 5, 14], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f y (f (f x (f x y)) x)) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2038

/-!
## H2041
Law as stored: x = ((y*z)*z)*(x*(z*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,z,h2) => C(h2,<x,<z,<z,z>>>,x)
Provenance: runs8/sweep/clause.jsonl:2064 (id H2041, kind mask)
-/
namespace Cert_H2041

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.var 4), (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.opq (.var 1) (.var 2)) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2))))]
def I : List Ins := [.nobr, .nobr, .split 1 [false], .clash, .clashSub [1, 2, 3, 4], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) z) (f x (f z (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2041

/-!
## H2044
Law as stored: x = ((((y*(z*x))*((y*x)*y))*y)*x)*y
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) & S(y,x,h3) => C(<<<h2,<h3,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2067 (id H2044, kind mask)
-/
namespace Cert_H2044

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.node (.node (.var 4) (.node (.var 5) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 0))) (.free (.opq (.var 1) (.var 0)) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 7], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 4, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z x)) (f (f y x) y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2044

/-!
## H2057
Law as stored: x = y*(x*(y*((y*(x*y))*(z*y))))
Program (stored text, orientation law): S(x,y,h1) & S(z,y,h2) => C(y,<x,<y,<<y,h1>,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:2079 (id H2057, kind mask)
-/
namespace Cert_H2057

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 3)) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.node (.var 0) (.var 1))) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.free (.var 1) (.opq (.var 0) (.var 1))) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f y (f x y)) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2057

/-!
## H2062
Law as stored: x = (((((y*x)*z)*y)*y)*((x*y)*x))*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) & S(x,y,h3) => C(<<<h2,y>,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2084 (id H2062, kind mask)
-/
namespace Cert_H2062

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 3 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 10, 12], .clashSub [0, 1, 3, 4, 5, 6, 8], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 5, 7, 9], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5, 6, 7, 9], .split 5 [false], .clashSub [0, 2, 3, 7, 9], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 11, 13], .clashSub [0, 2, 3, 4, 6, 8, 13, 15], .clashSub [0, 1, 3, 5, 7, 12, 14], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 7, 8], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) z) y) y) (f (f x y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2062

/-!
## H2074
Law as stored: x = y*(x*((z*y)*(y*((w*x)*y))))
Program (stored text, orientation law): S(z,y,h1) & S(w,x,h2) & S(h2,y,h3) => C(y,<x,<h1,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:2095 (id H2074, kind mask)
-/
namespace Cert_H2074

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 0), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.var 1), (.node (.var 0) (.node (.var 4) (.node (.var 1) (.var 6)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.node (.node (.var 3) (.var 0)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 2) (.var 1)) (.free (.var 1) (.opq (.opq (.var 3) (.var 0)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 3) (.var 0)))), (.var (.opq (.node (.node (.var 3) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 9], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9, 11], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13], .clashSub [1, 2, 4, 5, 6, 7, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .split 1 [false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 13], .clashSub [1, 2, 3, 4, 6, 7, 9, 10, 11, 15], .clashSub [1, 2, 3, 5, 6, 8, 9, 10, 14], .clashSub [0, 1, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 7, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .split 1 [false], .split 4 [false], .split 5 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 15], .clashSub [1, 2, 3, 4, 6, 7, 9, 10, 11, 17], .clashSub [1, 2, 3, 5, 6, 8, 9, 10, 16], .clashSub [0, 1, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 9, 11], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9, 11], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13], .clashSub [1, 2, 4, 5, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f (f z y) (f y (f (f w x) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2074

/-!
## H2082
Law as stored: x = ((((y*y)*y)*y)*x)*(y*(y*(z*y)))
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<<<<y,y>,y>,y>,x>,<y,h2>,x)
Provenance: runs8/sweep/clause.jsonl:2103 (id H2082, kind mask)
-/
namespace Cert_H2082

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 0)), (.node (.var 1) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 1)))))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.free (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.clash, .clash, .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2], .split 5 [false], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 6, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) y) y) x) (f y (f y (f z y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2082

#print axioms Cert_H1984.model
#print axioms Cert_H1990.model
#print axioms Cert_H1996.model
#print axioms Cert_H1999.model
#print axioms Cert_H2007.model
#print axioms Cert_H2017.model
#print axioms Cert_H2018.model
#print axioms Cert_H2026.model
#print axioms Cert_H2028.model
#print axioms Cert_H2029.model
#print axioms Cert_H2030.model
#print axioms Cert_H2036.model
#print axioms Cert_H2038.model
#print axioms Cert_H2041.model
#print axioms Cert_H2044.model
#print axioms Cert_H2057.model
#print axioms Cert_H2062.model
#print axioms Cert_H2074.model
#print axioms Cert_H2082.model

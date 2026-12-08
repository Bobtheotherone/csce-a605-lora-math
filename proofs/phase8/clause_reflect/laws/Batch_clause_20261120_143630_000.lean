import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_143630_000
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0008
Law as stored: x = (((y*(y*z))*y)*((x*x)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<h2,y>,<<x,x>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:57 (id H0008, kind mask)
-/
namespace Cert_H0008

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.var 4) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1)) (.free (.free (.var 0) (.var 0)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 5, 6, 7, 8], .clashSub [0, 2, 3, 7, 8, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 4, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y z)) y) (f (f x x) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0008

/-!
## H0015
Law as stored: x = ((((y*y)*(x*z))*x)*y)*y
Program (stored text, orientation law): S(x,z,h1) => C(<<<<y,y>,h1>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:64 (id H0015, kind mask)
-/
namespace Cert_H0015

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 2))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 2))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .nobr, .clashSub [0, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f x z)) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0015

/-!
## H0021
Law as stored: x = y*(x*((x*y)*(y*((z*x)*y))))
Program (stored text, orientation law): S(x,y,h1) & S(z,x,h2) & S(h2,y,h3) => C(y,<x,<h1,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:70 (id H0021, kind mask)
-/
namespace Cert_H0021

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 3) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 0) (.var 1)) (.free (.var 1) (.opq (.opq (.var 2) (.var 0)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 9], .clashSub [1, 2, 4, 5, 6, 7, 9], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 11], .clashSub [1, 2, 4, 5, 6, 7, 9], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 5, 6, 7, 8, 10, 11], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 5, 6], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 9, 10], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f x y) (f y (f (f z x) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0021

/-!
## H0022
Law as stored: x = (((y*((y*x)*y))*y)*x)*(y*z)
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) & S(y,h2,h3) & S(y,z,h4) => C(<<h3,y>,x>,h4,x)
Provenance: runs8/sweep/clause.jsonl:72 (id H0022, kind mask)
-/
namespace Cert_H0022

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 1), (.var 2), (.var 6))], head := ((.node (.node (.var 5) (.var 1)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 1)) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.opq (.var 1) (.var 0)) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.var 1))))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .split 3 [true], .clash, .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11], .br [false, false], .split 3 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 4, 5, 6], .split 3 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 2, 4, 5, 6], .br [false, true], .br [false, false], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .split 1 [false], .split 4 [false], .clashSub [0, 1, 6, 7, 8, 9, 10, 12, 13], .clashSub [0, 2, 3, 8, 9, 10, 11, 12, 14, 15], .split 4 [false], .clashSub [0, 1, 3, 8, 9, 10, 11, 12, 14, 15], .clashSub [0, 2, 3, 5, 10, 11, 12, 13, 14, 16, 17], .split 1 [false], .split 4 [false], .clashSub [0, 1, 8, 9, 10, 11, 12, 14, 15], .clashSub [0, 2, 3, 10, 11, 12, 13, 14, 16, 17], .split 4 [false], .clashSub [0, 1, 3, 10, 11, 12, 13, 14, 16, 17], .clashSub [0, 2, 3, 5, 12, 13, 14, 15, 16, 18, 19], .br [false, false], .split 3 [false], .split 6 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 2, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [true], .split 0 [true], .split 0 [true], .clashSub [0, 1, 2, 3, 5, 6, 7], .split 3 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 2, 3, 4, 6], .split 3 [false], .split 9 [false], .clashSub [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13], .clashSub [0, 2, 11, 12, 13], .clashSub [0, 2, 3, 4, 6, 8, 9, 10], .br [false, false], .split 3 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [true], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 6, 8, 9, 10, 11], .split 3 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6], .split 0 [true], .clashSub [0, 1, 3, 4, 8, 10, 11, 12, 13], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 11, 13, 14, 15, 16], .clashSub [0, 2, 3, 4, 6, 8, 9, 13, 15, 16, 17, 18], .split 3 [false], .clashSub [0, 1, 2, 7, 9, 10, 11, 12], .clashSub [0, 2, 3, 4, 9, 11, 12, 13, 14], .split 0 [true], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 8, 10, 11, 12, 13], .split 3 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6], .split 0 [true], .clashSub [0, 1, 3, 4, 10, 12, 13, 14, 15], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 13, 15, 16, 17, 18], .clashSub [0, 2, 3, 4, 6, 8, 9, 15, 17, 18, 19, 20], .split 3 [false], .clashSub [0, 1, 2, 9, 11, 12, 13, 14], .clashSub [0, 2, 3, 4, 11, 13, 14, 15, 16], .split 0 [false], .split 0 [true], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 8, 10, 11, 12, 13], .split 3 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6], .split 0 [true], .clashSub [0, 1, 3, 4, 10, 12, 13, 14, 15], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 13, 15, 16, 17, 18], .clashSub [0, 2, 3, 4, 6, 8, 9, 15, 17, 18, 19, 20], .split 3 [false], .clashSub [0, 1, 2, 9, 11, 12, 13, 14], .clashSub [0, 2, 3, 4, 11, 13, 14, 15, 16], .split 0 [true], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 10, 12, 13, 14, 15], .split 3 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6], .split 0 [true], .clashSub [0, 1, 3, 4, 12, 14, 15, 16, 17], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 15, 17, 18, 19, 20], .clashSub [0, 2, 3, 4, 6, 8, 9, 17, 19, 20, 21, 22], .split 3 [false], .clashSub [0, 1, 2, 11, 13, 14, 15, 16], .clashSub [0, 2, 3, 4, 13, 15, 16, 17, 18], .split 0 [false], .split 0 [false], .split 0 [true], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 8, 10, 11, 12, 13], .split 3 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6], .split 0 [true], .clashSub [0, 1, 3, 4, 10, 12, 13, 14, 15], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 13, 15, 16, 17, 18], .clashSub [0, 2, 3, 4, 6, 8, 9, 15, 17, 18, 19, 20], .split 3 [false], .clashSub [0, 1, 2, 9, 11, 12, 13, 14], .clashSub [0, 2, 3, 4, 11, 13, 14, 15, 16], .split 0 [true], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 10, 12, 13, 14, 15], .split 3 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6], .split 0 [true], .clashSub [0, 1, 3, 4, 12, 14, 15, 16, 17], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 15, 17, 18, 19, 20], .clashSub [0, 2, 3, 4, 6, 8, 9, 17, 19, 20, 21, 22], .split 3 [false], .clashSub [0, 1, 2, 11, 13, 14, 15, 16], .clashSub [0, 2, 3, 4, 13, 15, 16, 17, 18], .split 0 [false], .split 0 [true], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 10, 12, 13, 14, 15], .split 3 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6], .split 0 [true], .clashSub [0, 1, 3, 4, 12, 14, 15, 16, 17], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 15, 17, 18, 19, 20], .clashSub [0, 2, 3, 4, 6, 8, 9, 17, 19, 20, 21, 22], .split 3 [false], .clashSub [0, 1, 2, 11, 13, 14, 15, 16], .clashSub [0, 2, 3, 4, 13, 15, 16, 17, 18], .split 0 [true], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 12, 14, 15, 16, 17], .split 3 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6], .split 0 [true], .clashSub [0, 1, 3, 4, 14, 16, 17, 18, 19], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 17, 19, 20, 21, 22], .clashSub [0, 2, 3, 4, 6, 8, 9, 19, 21, 22, 23, 24], .split 3 [false], .clashSub [0, 1, 2, 13, 15, 16, 17, 18], .clashSub [0, 2, 3, 4, 15, 17, 18, 19, 20], .clashSub [0, 2, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f y x) y)) y) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0022

/-!
## H0026
Law as stored: x = y*((x*((z*y)*((y*y)*x)))*y)
Program (stored text, orientation law): S(z,y,h1) & S(<y,y>,x,h2) & S(h1,h2,h3) => C(y,<<x,h3>,y>,x)
Provenance: runs8/sweep/clause.jsonl:75 (id H0026, kind mask)
-/
namespace Cert_H0026

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.node (.var 1) (.var 1)), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 1)) (.opq (.free (.var 1) (.var 1)) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 6], .split 1 [false], .split 1 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 4, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8, 9], .clashSub [0, 1], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 11], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 4, 5, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z y) (f (f y y) x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0026

/-!
## H0029
Law as stored: x = (y*((((x*y)*y)*z)*x))*y
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) & S(h2,z,h3) => C(<y,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:78 (id H0029, kind mask)
-/
namespace Cert_H0029

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.node (.var 1) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.var 2)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.opq (.opq (.var 0) (.var 1)) (.var 1)) (.var 2)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clash, .clashSub [0, 1, 2, 3, 4], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 2, 3, 5, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 5, 7, 8], .clashSub [0, 2, 3, 4, 7, 9, 10], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 4, 5, 6], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 6, 7], .clashSub [0, 2, 3, 5, 8, 9], .clashSub [0, 1, 3, 4, 7, 8], .clashSub [0, 1, 3, 6, 7], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 6], .br [false, false], .br [false, false], .clash, .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [0, 1, 2, 8, 9], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f x y) y) z) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0029

/-!
## H0033
Law as stored: x = y*((x*(((z*y)*(x*y))*(y*y)))*y)
Program (stored text, orientation law): S(z,y,h1) & S(x,y,h2) => C(y,<<x,<<h1,h2>,<y,y>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:82 (id H0033, kind mask)
-/
namespace Cert_H0033

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 3) (.var 4)) (.node (.var 1) (.var 1)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 1))) (.node (.var 1) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.opq (.var 2) (.var 1)) (.opq (.var 0) (.var 1))) (.free (.var 1) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 4, 5, 8], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z y) (f x y)) (f y y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0033

/-!
## H0032
Law as stored: x = (y*(((y*z)*(y*(y*(w*x))))*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(w,x,h2) & S(y,h2,h3) & S(y,h3,h4) => C(<y,<<h1,h4>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:84 (id H0032, kind mask)
-/
namespace Cert_H0032

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 3), (.var 0), (.var 5)), ((.var 1), (.var 5), (.var 6)), ((.var 1), (.var 6), (.var 7))], head := ((.node (.var 1) (.node (.node (.var 4) (.var 7)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.node (.var 1) (.node (.var 3) (.var 0))))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 1) (.var 2)) (.opq (.var 1) (.opq (.var 1) (.opq (.var 3) (.var 0))))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 3) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 3) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 3) (.var 0))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 5], .split 3 [false], .clashSub [0, 1, 3, 4, 7], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 12], .clashSub [0, 1, 2, 3, 7], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 1, 2, 7, 8, 9, 10], .clashSub [0, 1, 2, 3, 11], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 7], .split 3 [false], .clashSub [0, 1, 3, 4, 9], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 14], .clashSub [0, 1, 2, 3, 9], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 9], .split 3 [false], .clashSub [0, 1, 3, 4, 11], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 16], .clashSub [0, 1, 2, 3, 11], .clashSub [0, 1, 2, 3, 11], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 13], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 18], .clashSub [0, 1, 2, 3, 13], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 5, 6], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 8, 9], .clashSub [0, 2, 3, 4, 6, 7, 10, 11], .clashSub [0, 2, 3, 5, 6, 9, 10], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 7, 8], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 10, 11], .clashSub [0, 2, 3, 4, 6, 7, 12, 13], .clashSub [0, 2, 3, 5, 6, 11, 12], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 11, 12], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 7, 8], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 10, 11], .clashSub [0, 2, 3, 4, 6, 7, 12, 13], .clashSub [0, 2, 3, 5, 6, 11, 12], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 9, 10], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 12, 13], .clashSub [0, 2, 3, 4, 6, 7, 14, 15], .clashSub [0, 2, 3, 5, 6, 13, 14], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 11, 12], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 13, 14], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 18, 19], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f (f y z) (f y (f y (f w x)))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0032

/-!
## H0039
Law as stored: x = ((((y*(z*y))*y)*x)*(y*w))*y
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) & S(y,w,h3) => C(<<<h2,y>,x>,h3>,y,x)
Provenance: runs8/sweep/clause.jsonl:88 (id H0039, kind mask)
-/
namespace Cert_H0039

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 1), (.var 3), (.var 6))], head := ((.node (.node (.node (.var 5) (.var 1)) (.var 0)) (.var 6)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.var 0)) (.node (.var 1) (.var 3))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.var 1)) (.var 0)) (.opq (.var 1) (.var 3)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6], .br [false, false], .split 1 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f z y)) y) x) (f y w)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0039

/-!
## H0041
Law as stored: x = (y*y)*((x*(((y*z)*(y*x))*y))*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) & S(h1,h2,h3) => C(<y,y>,<<x,<h3,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:90 (id H0041, kind mask)
-/
namespace Cert_H0041

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.node (.var 5) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 0))) (.var 1))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.opq (.var 1) (.var 2)) (.opq (.var 1) (.var 0))) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [1, 4], .clashSub [0, 6], .clashSub [1, 6], .clashSub [1, 6], .clashSub [0, 8], .clashSub [1, 8], .br [false, false], .br [false, true], .clashSub [1, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 7], .split 1 [false], .split 1 [false], .clashSub [0, 1, 4, 5, 7], .clashSub [1, 3, 6, 7, 9], .clashSub [0, 1, 5, 6, 8], .br [false, false], .clashSub [1, 7], .clashSub [0, 6], .clashSub [1, 9], .clashSub [1, 9], .clashSub [0, 8], .clashSub [1, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f (f (f y z) (f y x)) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0041

/-!
## H0044
Law as stored: x = ((((y*z)*(x*y))*x)*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) & S(h1,h2,h3) => C(<<h3,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:93 (id H0044, kind mask)
-/
namespace Cert_H0044

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 1))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.var 2)) (.opq (.var 0) (.var 1))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 1, 2, 7, 8], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .split 0 [false], .split 1 [true], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .split 5 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 6, 7, 8, 9, 10, 11, 13, 14], .split 0 [false], .clashSub [0, 1, 3, 5, 7, 8, 10], .clashSub [0, 2, 3, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], .split 0 [false], .clashSub [0, 1, 3, 6, 8, 9, 10, 11, 12, 13, 15, 16], .clashSub [0, 2, 3, 4, 6, 8, 10, 11, 12, 13, 14, 15, 17, 18], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 8, 9, 10, 11, 12, 13, 15, 16], .clashSub [0, 1, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 3, 8, 10, 11, 12, 13, 14, 15, 17, 18], .clashSub [0, 2, 3, 4, 6, 8, 10, 12, 13, 14, 15, 16, 17, 19, 20], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 10, 12, 13], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11, 12], .clashSub [1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f x y)) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0044

/-!
## H0045
Law as stored: x = (((((y*x)*y)*(y*(z*y)))*x)*y)*y
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) & S(y,h2,h3) => C(<<<<h1,y>,h3>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:94 (id H0045, kind mask)
-/
namespace Cert_H0045

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.node (.var 3) (.var 1)) (.var 5)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.var 1) (.node (.var 2) (.var 1)))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.opq (.var 1) (.opq (.var 2) (.var 1)))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .br [false, true], .clashSub [0, 4, 5], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 9, 10], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 6, 7], .clashSub [0, 2, 3, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 11, 12], .clashSub [0, 8, 9], .split 0 [false], .clashSub [0, 1, 3, 10, 11], .clashSub [0, 2, 3, 5, 7, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 11, 12], .clashSub [0, 2, 3, 4, 5, 6, 13, 14], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 8, 9], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 6, 7, 8], .clashSub [0, 2, 3, 7, 8, 9], .clashSub [0, 1, 2, 10, 11], .clashSub [0, 8, 9, 10], .clashSub [0, 2, 3, 4, 9, 10, 11], .clashSub [0, 1, 2, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) y) (f y (f z y))) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0045

/-!
## H0048
Law as stored: x = y*(x*(y*(y*((((x*z)*x)*y)*y))))
Program (stored text, orientation law): S(x,z,h1) & S(h1,x,h2) & S(h2,y,h3) & S(h3,y,h4) => C(y,<x,<y,<y,h4>>>,x)
Provenance: runs8/sweep/clause.jsonl:97 (id H0048, kind mask)
-/
namespace Cert_H0048

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 6)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 2)) (.var 0)) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.opq (.opq (.var 0) (.var 2)) (.var 0)) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 0)))), (.var (.opq (.node (.node (.node (.var 0) (.var 2)) (.var 0)) (.var 1)))), (.var (.opq (.node (.node (.node (.node (.var 0) (.var 2)) (.var 0)) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [1, 2, 3, 4, 6], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f (f (f x z) x) y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0048

/-!
## H0049
Law as stored: x = (((((y*x)*z)*y)*(y*x))*x)*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) & S(y,x,h3) => C(<<<h2,y>,h3>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:98 (id H0049, kind mask)
-/
namespace Cert_H0049

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 5)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 1)) (.node (.var 1) (.var 0))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.var 1)) (.opq (.var 1) (.var 0))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .br [false, true], .clashSub [0, 1, 3, 4], .split 2 [false], .clashSub [0, 1, 3, 5, 7], .clashSub [0, 1, 3, 4, 5, 9], .clashSub [0, 1, 5], .split 5 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 5, 6, 8], .br [false, true], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 2, 4, 5, 6, 8], .clashSub [0, 1, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4], .br [true, false], .clashSub [0, 3, 4], .clashSub [0, 1, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 7, 10, 11], .clashSub [0, 2, 3, 4, 5, 9, 12, 13], .clashSub [0, 1, 2, 3, 5, 6], .br [true, false], .clashSub [0, 5, 6], .clashSub [0, 1, 5, 6, 7], .split 2 [false], .clashSub [0, 1, 2, 3, 7, 12, 13], .clashSub [0, 2, 3, 5, 9, 10, 11, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) z) y) (f y x)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0049

/-!
## H0050
Law as stored: x = (((y*z)*((x*x)*((w*y)*w)))*z)*z
Program (stored text, orientation law): S(y,z,h1) & S(w,y,h2) => C(<<h1,<<x,x>,<h2,w>>>,z>,z,x)
Provenance: runs8/sweep/clause.jsonl:99 (id H0050, kind mask)
-/
namespace Cert_H0050

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 3), (.var 1), (.var 5))], head := ((.node (.node (.var 4) (.node (.node (.var 0) (.var 0)) (.node (.var 5) (.var 3)))) (.var 2)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 0)) (.node (.node (.var 3) (.var 1)) (.var 3)))) (.var 2)) (.var 2))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 0) (.var 0)) (.free (.opq (.var 3) (.var 1)) (.var 3)))) (.var 2))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 12], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 11], .clashSub [0, 2, 6, 7, 8, 9, 10, 11, 13], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 7], .split 0 [false], .clashSub [0, 1, 2, 4, 10], .clashSub [0, 1, 3, 4, 6, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10, 12], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 11, 12, 14], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .split 0 [false], .clashSub [0, 4, 5, 6, 7, 8, 9, 10, 13], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 10, 12, 13, 15], .clashSub [0, 1], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 8, 9], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 7], .split 0 [false], .clashSub [0, 1, 2, 4, 10], .clashSub [0, 1, 3, 4, 6, 12], .clashSub [0, 1, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 4, 6, 7, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y z) (f (f x x) (f (f w y) w))) z) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0050

/-!
## H0053
Law as stored: x = (((y*(y*(x*z)))*y)*(x*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<<h3,y>,<x,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:102 (id H0053, kind mask)
-/
namespace Cert_H0053

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.var 1)) (.node (.var 0) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.node (.var 0) (.var 2)))) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 0) (.var 2)))) (.var 1)) (.free (.var 0) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 0) (.var 2))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 8, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y (f x z))) y) (f x x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0053

#print axioms Cert_H0008.model
#print axioms Cert_H0015.model
#print axioms Cert_H0021.model
#print axioms Cert_H0022.model
#print axioms Cert_H0026.model
#print axioms Cert_H0029.model
#print axioms Cert_H0033.model
#print axioms Cert_H0032.model
#print axioms Cert_H0039.model
#print axioms Cert_H0041.model
#print axioms Cert_H0044.model
#print axioms Cert_H0045.model
#print axioms Cert_H0048.model
#print axioms Cert_H0049.model
#print axioms Cert_H0050.model
#print axioms Cert_H0053.model

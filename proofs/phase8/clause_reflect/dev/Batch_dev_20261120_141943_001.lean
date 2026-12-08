import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_141943_001
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0020
Law as stored: x = (y*(x*x))*((y*(x*(z*x)))*y)
Program (stored text, orientation law): S(z,x,h1) & S(x,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[20] (id dev0020, kind archive)
-/
namespace Cert_dev0020

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 0)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 0) (.opq (.var 2) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 0))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 3, 4, 5], .clashSub [0, 2, 5, 6, 7], .clashSub [1, 2, 3], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .split 0 [true], .split 1 [false], .split 1 [true], .clashSub [0, 1, 6, 7, 8, 10], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10, 11, 13], .clashSub [0, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 5, 10, 15, 16], .clashSub [0, 5, 6, 7, 9, 10, 11, 14, 15], .split 2 [false], .clashSub [0, 2, 4, 5], .clashSub [0, 2, 4, 6, 7], .clashSub [0, 1, 3], .split 0 [false], .split 0 [true], .split 1 [false], .split 1 [true], .clashSub [0, 1, 8, 9, 10, 12], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 11, 12, 13, 15], .clashSub [0, 2, 3, 4, 6, 7, 8, 13, 14, 15, 17], .split 0 [true], .clashSub [0, 1, 2], .split 2 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 7, 8, 9, 11, 12, 17, 18, 19, 21], .clashSub [0, 2, 3, 9, 10, 11, 13, 14, 19, 20, 21, 23], .clashSub [0, 2, 4, 9, 16, 17], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 4, 5, 7, 12, 16], .clashSub [0, 2, 3, 6, 7, 9, 14, 18], .split 2 [false], .clashSub [0, 1, 3, 6, 7, 9, 14, 18], .clashSub [0, 2, 3, 5, 8, 9, 11, 16, 20], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 6, 7, 9, 14, 18], .clashSub [0, 2, 3, 8, 9, 11, 16, 20], .split 2 [false], .clashSub [0, 1, 3, 8, 9, 11, 16, 20], .clashSub [0, 2, 3, 5, 10, 11, 13, 18, 22], .split 0 [false], .split 2 [false], .clashSub [0, 1, 8, 9, 11, 16, 20], .clashSub [0, 2, 3, 10, 11, 13, 18, 22], .split 2 [false], .clashSub [0, 1, 3, 10, 11, 13, 18, 22], .clashSub [0, 2, 3, 5, 12, 13, 15, 20, 24], .split 0 [false], .split 1 [false], .split 1 [true], .clashSub [0, 1, 10, 11, 12, 14], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 13, 14, 15, 17], .clashSub [0, 2, 3, 4, 6, 7, 8, 10, 15, 16, 17, 19], .split 0 [true], .clashSub [0, 1, 2], .split 2 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 7, 8, 9, 11, 12, 14, 19, 20, 21, 23], .clashSub [0, 2, 3, 9, 10, 11, 13, 14, 16, 21, 22, 23, 25], .clashSub [0, 2, 4, 9, 18, 19], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 11, 15], .clashSub [0, 2, 3, 4, 6, 8, 13, 17]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f x (f z x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0020

/-!
## dev0021
Law as stored: x = (y*((z*(w*y))*y))*((x*x)*y)
Program (stored text, orientation law): S(w,y,h1) & S(z,h1,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[21] (id dev0021, kind archive)
-/
namespace Cert_dev0021

def P : Program := [{ prem := [((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.node (.var 1) (.var 6)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 2) (.node (.var 3) (.var 1))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.var 2) (.opq (.var 3) (.var 1))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 1))))), (.var (.opq (.node (.node (.var 2) (.node (.var 3) (.var 1))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f z (f w y)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0021

/-!
## dev0022
Law as stored: x = (y*((y*(x*y))*x))*((y*z)*y)
Program (stored text, orientation law): S(x,y,h1) & S(y,h1,h2) & S(y,z,h3) => C(<y,<h2,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[22] (id dev0022, kind archive)
-/
namespace Cert_dev0022

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.var 1) (.node (.var 4) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.var 0) (.var 1))) (.var 0))) (.node (.node (.var 1) (.var 2)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.var 1) (.opq (.var 0) (.var 1))) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.var 2)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 1 [false], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .br [false, true], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 5, 7, 8], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 4, 5, 6, 7, 8], .br [false, true], .clashSub [0, 1, 2], .split 1 [false], .split 4 [true], .clashSub [0, 1, 3, 10], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 5, 7, 14], .clashSub [0, 1, 3, 4, 7, 9, 16], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 6, 8, 9, 11, 18], .split 0 [true], .clashSub [0, 1, 2], .split 6 [false], .clashSub [0, 1, 3, 4, 5, 8, 15], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 11, 18], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 13, 20], .split 1 [false], .split 4 [true], .clashSub [0, 1, 3, 7], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 5, 7, 11], .clashSub [0, 1, 3, 4, 7, 9, 13], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 6, 8, 9, 11, 15], .split 0 [true], .clashSub [0, 1, 2], .split 6 [false], .clashSub [0, 1, 3, 4, 5, 8, 12], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 11, 15], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 13, 17]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f x y)) x)) (f (f y z) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0022

/-!
## dev0025
Law as stored: x = (y*y)*((((y*x)*z)*(x*x))*z)
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) => C(<y,y>,<<h2,<x,x>>,z>,x)
Provenance: runs8/clause/rows_clause.json[25] (id dev0025, kind archive)
-/
namespace Cert_dev0025

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 4) (.node (.var 0) (.var 0))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.node (.var 0) (.var 0))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.free (.var 0) (.var 0))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .split 0 [false], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [1, 2, 3, 4, 5, 7, 12], .clashSub [1, 2, 3, 6, 11], .split 0 [true], .split 0 [false], .clashSub [0, 3, 4, 7, 12], .clashSub [0, 3, 8, 10, 11, 12, 13, 15], .split 1 [false], .clashSub [0, 2, 8, 10, 11, 12], .clashSub [1, 2, 4, 10, 12, 13, 14], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 12], .clashSub [1, 2, 4, 9, 14], .split 1 [false], .clashSub [0, 2, 8, 10, 11, 12], .clashSub [1, 2, 4, 10, 12, 13, 14], .split 0 [true], .split 0 [false], .clashSub [0, 3, 4, 9, 14], .clashSub [0, 3, 10, 12, 13, 14, 15, 17], .split 1 [false], .clashSub [0, 2, 10, 12, 13, 14], .clashSub [1, 2, 4, 12, 14, 15, 16], .br [false, false], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .split 0 [false], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13], .clashSub [1, 2, 3, 4, 5, 7, 12], .clashSub [1, 2, 3, 6, 11], .split 0 [true], .split 0 [false], .clashSub [0, 3, 4, 7, 12], .clashSub [0, 3, 8, 10, 11, 12, 13, 15, 17], .split 1 [false], .clashSub [0, 2, 8, 10, 11, 12], .clashSub [1, 2, 4, 10, 12, 13, 14], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 12], .clashSub [1, 2, 4, 9, 14], .split 1 [false], .clashSub [0, 2, 8, 10, 11, 12], .clashSub [1, 2, 4, 10, 12, 13, 14], .split 0 [true], .split 0 [false], .clashSub [0, 3, 4, 9, 14], .clashSub [0, 3, 10, 12, 13, 14, 15, 17, 19], .split 1 [false], .clashSub [0, 2, 10, 12, 13, 14], .clashSub [1, 2, 4, 12, 14, 15, 16]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f (f (f y x) z) (f x x)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0025

/-!
## dev0026
Law as stored: x = (y*(((z*x)*x)*y))*((x*x)*y)
Program (stored text, orientation law): S(z,x,h1) & S(<h1,x>,y,h2) => C(<y,h2>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[26] (id dev0026, kind archive)
-/
namespace Cert_dev0026

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.node (.var 3) (.var 0)), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 4)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 0)) (.var 0)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.free (.opq (.var 2) (.var 0)) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.node (.var 2) (.var 0)) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .split 1 [false], .split 0 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5], .br [false, true], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 1 [true], .clashSub [0, 2, 4, 5], .split 1 [true], .split 1 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 4, 5], .clashSub [1, 2, 4, 6, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 9, 11, 12], .clashSub [1, 2, 3, 4, 5, 8, 9, 11, 13, 14], .clashSub [1, 2, 3, 4, 7, 8, 10, 12, 13], .split 1 [true], .clashSub [0, 1, 2, 3, 5], .split 1 [false], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [1, 3, 4, 5, 7, 8, 9, 11], .clashSub [1, 2, 3, 4, 6, 7, 8, 10], .br [false, true], .clashSub [1, 2, 3, 4, 6], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 8], .clashSub [1, 2, 3, 5, 7, 10], .clashSub [1, 2, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z x) x) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0026

/-!
## dev0027
Law as stored: x = ((y*z)*(x*z))*(x*(z*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) & S(h1,h2,h3) => C(h3,<x,<z,<z,z>>>,x)
Provenance: runs8/clause/rows_clause.json[27] (id dev0027, kind archive)
-/
namespace Cert_dev0027

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 5), (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 2))) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.opq (.var 1) (.var 2)) (.opq (.var 0) (.var 2)))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 1 [false], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .split 1 [true], .clash, .split 3 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 6, 7, 8, 9, 10], .clashSub [1, 2, 3, 6, 8, 9, 10, 11, 12], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [1, 2, 4, 5, 7, 8, 9, 11], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 8, 9, 10, 11, 12], .clashSub [1, 3, 5], .split 0 [false], .clashSub [0, 2, 3, 7, 8, 9, 11], .clashSub [1, 2, 4, 5, 9, 10, 11, 13], .clashSub [1, 2, 4, 5, 7, 8, 9], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 5], .clashSub [1, 2, 4, 5, 9, 10, 11], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f x z)) (f x (f z (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0027

/-!
## dev0028
Law as stored: x = (y*((x*x)*y))*(z*z)
Program (stored text, orientation law): => C(<y,<<x,x>,y>>,<z,z>,x)
Provenance: runs8/clause/rows_clause.json[28] (id dev0028, kind archive)
-/
namespace Cert_dev0028

def P : Program := [{ prem := [], head := ((.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 1))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 1))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 0) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2))]
def I : List Ins := [.clash, .clashSub [0, 2], .clash, .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x x) y)) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0028

/-!
## dev0029
Law as stored: x = y*(x*(x*(y*((y*z)*(z*y)))))
Program (stored text, orientation law): S(y,z,h1) & S(z,y,h2) & S(x,<y,<h1,h2>>,h3) => C(y,<x,h3>,x)
Provenance: runs8/clause/rows_clause.json[29] (id dev0029, kind archive)
-/
namespace Cert_dev0029

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 0), (.node (.var 1) (.node (.var 3) (.var 4))), (.var 5))], head := ((.var 1), (.node (.var 0) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.opq (.var 0) (.free (.var 1) (.free (.opq (.var 1) (.var 2)) (.opq (.var 2) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 1)))))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6], .br [false, true], .split 2 [true], .clashSub [0, 1, 2, 3, 4, 5, 7], .split 1 [false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [1, 2, 3, 5, 6, 8, 9, 10], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16], .split 1 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14], .clashSub [1, 2, 3, 7, 8, 10, 11, 12], .split 2 [false], .clashSub [0, 2, 3, 7, 8, 10, 11, 12], .clashSub [1, 2, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 18], .split 2 [true], .clashSub [0, 3, 4, 5, 7], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5], .split 0 [true], .clashSub [0, 2, 3, 4, 7, 8, 9, 12, 13, 14, 16], .split 2 [false], .clashSub [0, 2, 11, 12, 15, 16, 17, 18, 19], .clashSub [1, 2, 3, 4, 7, 8, 9, 13], .split 1 [false], .clashSub [0, 2, 3, 6, 7, 8, 11, 12, 13, 15], .clashSub [1, 2, 4, 5, 8, 9, 10, 13, 14, 15, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7], .split 0 [true], .clashSub [0, 4, 6, 7, 9, 10, 11, 14, 15, 16, 17], .split 2 [false], .clashSub [0, 2, 13, 14, 17, 18, 19, 20, 21], .clashSub [1, 2, 3, 4, 7, 8, 9, 15], .split 1 [false], .clashSub [0, 2, 3, 8, 9, 10, 13, 14, 15, 17], .clashSub [1, 2, 4, 5, 10, 11, 12, 15, 16, 17, 19], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7], .split 0 [true], .clashSub [0, 4, 5, 7, 8, 10, 11, 14, 15, 16, 17, 18], .split 2 [false], .clashSub [0, 2, 13, 14, 17, 18, 19, 20, 21], .clashSub [1, 2, 3, 4, 7, 8, 9, 15], .split 1 [false], .clashSub [0, 2, 3, 8, 9, 10, 13, 14, 15, 17], .clashSub [1, 2, 4, 5, 10, 11, 12, 15, 16, 17, 19], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9], .split 0 [true], .clashSub [0, 4, 6, 7, 11, 12, 13, 16, 17, 18, 19], .split 2 [false], .clashSub [0, 2, 15, 16, 19, 20, 21, 22, 23], .clashSub [1, 2, 3, 4, 7, 8, 9, 17], .split 1 [false], .clashSub [0, 2, 3, 10, 11, 12, 15, 16, 17, 19], .clashSub [1, 2, 4, 5, 12, 13, 14, 17, 18, 19, 21], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .split 2 [false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8], .br [false, true], .split 2 [true], .clashSub [0, 1, 2, 3, 4, 5, 9], .split 1 [false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [1, 2, 3, 5, 6, 8, 9, 10], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 18], .split 1 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16], .clashSub [1, 2, 3, 7, 8, 10, 11, 12], .split 2 [false], .clashSub [0, 2, 3, 7, 8, 10, 11, 12], .clashSub [1, 2, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 20], .split 2 [true], .clashSub [0, 3, 4, 5, 9], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5], .split 0 [false], .clashSub [0, 4, 5, 7, 8, 9, 12, 13, 14, 15, 17], .split 2 [false], .clashSub [0, 2, 3, 7, 9, 11, 12, 15, 16, 17, 19, 20, 21], .clashSub [1, 2, 4, 5, 9, 11, 13, 14, 17, 18, 19, 21, 22, 23], .split 1 [false], .clashSub [0, 2, 3, 6, 7, 8, 11, 12, 13, 17], .clashSub [1, 2, 4, 5, 8, 9, 10, 13, 14, 15, 19], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 9, 10, 11, 14, 15, 16, 20], .split 2 [false], .clashSub [0, 2, 3, 7, 11, 13, 14, 17, 18, 19, 21, 22, 23], .clashSub [1, 2, 4, 5, 9, 13, 15, 16, 19, 20, 21, 23, 24, 25], .split 1 [false], .clashSub [0, 2, 3, 8, 9, 10, 13, 14, 15, 19], .clashSub [1, 2, 4, 5, 10, 11, 12, 15, 16, 17, 21], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7], .split 0 [false], .clashSub [0, 4, 5, 9, 10, 11, 14, 15, 16, 17, 19], .split 2 [false], .clashSub [0, 2, 3, 7, 8, 13, 14, 17, 18, 19, 21, 22, 23], .clashSub [1, 2, 4, 5, 9, 10, 15, 16, 19, 20, 21, 23, 24, 25], .split 1 [false], .clashSub [0, 2, 3, 8, 9, 10, 13, 14, 15, 19], .clashSub [1, 2, 4, 5, 10, 11, 12, 15, 16, 17, 21], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9], .split 0 [true], .clashSub [0, 2, 3, 4, 11, 12, 13, 16, 17, 18, 22], .split 2 [false], .clashSub [0, 2, 15, 16, 19, 20, 21, 22, 24, 25], .clashSub [1, 2, 3, 4, 7, 8, 9, 17], .split 1 [false], .clashSub [0, 2, 3, 10, 11, 12, 15, 16, 17, 21], .clashSub [1, 2, 4, 5, 12, 13, 14, 17, 18, 19, 23], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [true], .split 2 [false], .clashSub [0, 1, 5, 6, 8, 9], .clashSub [1, 2, 3, 7, 8, 10, 11], .split 2 [false], .clashSub [0, 2, 5], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 11, 13], .split 0 [true], .split 2 [false], .clashSub [0, 1, 7, 8, 10, 11], .clashSub [1, 2, 3, 9, 10, 12, 13], .split 2 [false], .clashSub [0, 2, 7], .clashSub [1, 2, 3, 4, 9, 10, 11, 12, 13, 15], .split 0 [false], .split 0 [true], .split 2 [false], .clashSub [0, 1, 7, 8, 10, 11], .clashSub [1, 2, 3, 9, 10, 12, 13], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 7, 8], .split 3 [false], .clashSub [0, 2, 3, 5, 6, 8, 10, 11, 13, 14, 17], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 15, 16, 18, 19], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 8, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 8, 9, 11, 13, 14, 16, 17, 20], .clashSub [1, 2, 4, 5, 10, 11, 12, 13, 18, 19, 21, 22], .split 0 [false], .clashSub [0, 2, 3, 8, 10, 12, 13], .split 2 [false], .clashSub [0, 2, 3, 10, 11, 13, 15, 16, 18, 19, 22], .clashSub [1, 2, 4, 5, 12, 13, 14, 15, 20, 21, 23, 24], .split 0 [true], .split 2 [false], .clashSub [0, 1, 9, 10, 12, 13], .clashSub [1, 2, 3, 11, 12, 14, 15], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 10, 11, 12, 13, 15], .split 4 [false], .clashSub [0, 2, 3, 4, 5, 8, 9, 13, 14, 15, 16, 18], .clashSub [1, 2, 4, 5, 6, 7, 8, 10, 11, 16, 17, 19, 20], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .split 2 [false], .clashSub [0, 2, 5], .clashSub [1, 2, 3, 4, 7, 8, 9, 10], .split 0 [true], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10], .split 2 [false], .clashSub [0, 2, 7], .clashSub [1, 2, 3, 4, 9, 10, 11, 12], .split 0 [false], .split 0 [true], .clashSub [0, 1, 5, 6, 7, 8, 9, 10], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10], .clashSub [1, 2, 3, 4, 6, 10, 11, 12], .split 0 [true], .clashSub [0, 2, 3, 7, 8, 9, 10, 11, 12], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 10, 11, 12], .clashSub [1, 2, 3, 4, 5, 7, 8, 12, 13, 14, 15, 16, 17], .split 0 [false], .split 1 [true], .clashSub [0, 1, 4, 5, 6, 7, 8, 10], .split 2 [false], .clashSub [0, 2, 4], .clashSub [1, 2, 3, 4, 5, 6, 9, 10, 11, 12], .split 0 [true], .split 0 [true], .clashSub [0, 1, 7, 8, 9, 10, 11, 13], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 13], .clashSub [1, 2, 3, 4, 5, 6, 12, 13, 14, 15], .split 3 [true], .clashSub [0, 2, 3, 9, 10, 11, 12, 13, 15], .split 5 [false], .clashSub [0, 2, 3, 5, 12, 13, 14, 15, 16, 18], .split 2 [false], .clashSub [0, 2, 3, 5, 7, 8, 11, 12], .split 6 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 18, 19, 20, 21, 23, 24], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 22, 23, 25, 26], .split 0 [false], .split 1 [false], .split 3 [false], .clashSub [0, 1, 4, 5, 7, 8], .clashSub [1, 2, 3, 6, 7, 9, 10], .split 3 [false], .clashSub [0, 2, 3, 6, 7, 9, 10], .clashSub [1, 2, 4, 5, 8, 9, 11, 12], .split 1 [false], .split 3 [false], .clashSub [0, 1, 6, 7, 9, 10], .clashSub [1, 2, 3, 8, 9, 11, 12], .split 3 [false], .clashSub [0, 2, 3, 8, 9, 11, 12], .clashSub [1, 2, 4, 5, 10, 11, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f (f y z) (f z y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0029

/-!
## dev0030
Law as stored: x = (y*z)*(x*((x*z)*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) => C(h1,<x,<h2,<z,z>>>,x)
Provenance: runs8/clause/rows_clause.json[30] (id dev0030, kind archive)
-/
namespace Cert_dev0030

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 3), (.node (.var 0) (.node (.var 4) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 0) (.var 2)) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 5, 6], .clashSub [1, 2, 3, 4, 7, 8], .split 3 [true], .clashSub [0, 2, 3, 4, 7], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 10], .clashSub [1, 2, 3, 4, 7, 8, 9, 12], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 5, 6], .clashSub [1, 2, 3, 4, 7, 8], .split 3 [true], .clashSub [0, 2, 3, 4, 7], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 10], .clashSub [1, 2, 3, 4, 7, 8, 9, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f (f x z) (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0030

/-!
## dev0031
Law as stored: x = ((((y*(z*y))*z)*x)*(y*x))*z
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) & S(y,x,h3) => C(<<<h2,z>,x>,h3>,z,x)
Provenance: runs8/clause/rows_clause.json[31] (id dev0031, kind archive)
-/
namespace Cert_dev0031

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 2)) (.var 0)) (.var 5)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 2)) (.var 0)) (.node (.var 1) (.var 0))) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.var 2)) (.var 0)) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 1, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6, 8, 9], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 5, 7, 8, 9], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 6, 8, 9, 10], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [0, 2, 3, 4, 6, 7, 9, 10], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 9, 10], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 12], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7, 10, 11], .split 1 [false], .clashSub [0, 1, 2, 4, 9, 10, 11, 13, 14], .clashSub [0, 2, 3, 5, 6, 9, 10, 11, 12, 13], .clashSub [0, 1, 2, 3, 6, 7], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10], .clashSub [0, 2, 3, 4, 6, 7, 8, 11, 12], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 11, 12], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 13, 14], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z y)) z) x) (f y x)) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0031

/-!
## dev0032
Law as stored: x = ((y*x)*y)*(((z*y)*(x*x))*z)
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) => C(<h1,y>,<<h2,<x,x>>,z>,x)
Provenance: runs8/clause/rows_clause.json[32] (id dev0032, kind archive)
-/
namespace Cert_dev0032

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.node (.var 3) (.var 1)), (.node (.node (.var 4) (.node (.var 0) (.var 0))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 0))) (.var 2)))
def m0 : MTm := (.free (.opq (.var 1) (.var 0)) (.var 1))
def m1 : MTm := (.free (.free (.opq (.var 2) (.var 1)) (.free (.var 0) (.var 0))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .split 0 [false], .split 0 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 5, 6], .clashSub [1, 2, 3, 5, 7, 8], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 10, 11], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 5, 6], .clashSub [1, 2, 3, 5, 7, 8], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 4, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10], .split 1 [true], .clashSub [0, 2, 5, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 5, 8, 10, 11], .clashSub [1, 2, 3, 5, 7, 10, 12, 13], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 4, 5, 6, 7, 8, 10, 11], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 4, 5, 6, 7, 8, 9], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 10, 11], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 12, 13], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 10, 11], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 12, 13], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 11, 14, 15], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 11, 12], .clashSub [1, 2, 3, 4, 6, 7, 8, 10, 13, 14], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 4, 5, 6, 7, 8, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y x) y) (f (f (f z y) (f x x)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0032

/-!
## dev0033
Law as stored: x = (y*z)*(x*(((z*x)*x)*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(z,x,h2) & S(h2,x,h3) => C(h1,<x,<h3,<z,z>>>,x)
Provenance: runs8/clause/rows_clause.json[33] (id dev0033, kind archive)
-/
namespace Cert_dev0033

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 3), (.node (.var 0) (.node (.var 5) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.node (.node (.var 2) (.var 0)) (.var 0)) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.opq (.opq (.var 2) (.var 0)) (.var 0)) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 0))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 0 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [true], .clashSub [0, 2, 3], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 3], .split 1 [true], .clashSub [0, 2, 3, 4, 5, 6, 9, 10], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 12, 13], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 14, 15], .split 3 [false], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 11, 12], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 13, 14], .split 1 [true], .split 1 [true], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .split 4 [true], .clashSub [0, 2, 3, 5, 6, 7], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f (f (f z x) x) (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0033

/-!
## dev0034
Law as stored: x = (y*(x*x))*((y*((z*x)*y))*y)
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[34] (id dev0034, kind archive)
-/
namespace Cert_dev0034

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 1))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.opq (.var 2) (.var 0)) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 1)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f (f z x) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0034

/-!
## dev0035
Law as stored: x = y*(x*(x*(y*((y*z)*(z*y)))))
Program (stored text, orientation law): S(y,z,h1) & S(z,y,h2) & S(h1,h2,h3) => C(y,<x,<x,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[35] (id dev0035, kind archive)
-/
namespace Cert_dev0035

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 1) (.var 2)) (.opq (.var 2) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 7], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [1, 2, 3, 5, 6], .br [false, true], .br [false, true], .clashSub [1, 2, 3, 4, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 8, 9, 10, 11, 12, 14], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 8, 9, 11, 12], .clashSub [1, 3, 4, 5], .clashSub [0, 1, 3, 4], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 10, 12], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 14], .clashSub [2, 3, 5, 6], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f (f y z) (f z y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0035

/-!
## dev0036
Law as stored: x = y*((x*z)*(x*(y*(z*(z*y)))))
Program (stored text, orientation law): S(x,z,h1) & S(z,y,h2) & S(z,h2,h3) => C(y,<h1,<x,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[36] (id dev0036, kind archive)
-/
namespace Cert_dev0036

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.node (.var 2) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 2)) (.free (.var 0) (.free (.var 1) (.opq (.var 2) (.opq (.var 2) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 6, 8, 9, 10, 11], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 6, 7, 8, 9], .clashSub [0, 1, 3, 4, 5, 8, 9, 10, 11], .clashSub [0, 1, 3, 4, 7, 8, 9, 10], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 6, 7, 8, 10, 11], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 12, 13], .clashSub [0, 1, 4, 5, 7, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8, 9, 11, 12], .clashSub [0, 1, 3, 4, 5, 8, 9, 10, 11, 13, 14], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 12, 13], .br [false, false], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 4, 5, 6, 7, 9], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 11], .clashSub [0, 1, 3, 5, 6, 7, 8, 10], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 6, 7, 8, 9, 11], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 11, 13], .clashSub [0, 1, 4, 5, 7, 8, 9, 10, 12], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 1, 2, 4, 5, 7], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 4, 5, 6, 8, 9, 11], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 11, 13], .clashSub [0, 1, 3, 5, 6, 7, 9, 10, 12], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 6, 7, 8, 10, 11, 13], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 12, 13, 15], .clashSub [0, 1, 4, 5, 7, 8, 9, 11, 12, 14], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 10, 11], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8, 9, 11, 12, 14], .clashSub [0, 1, 3, 4, 5, 8, 9, 10, 11, 13, 14, 16], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 12, 13, 15], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 6, 8], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 6, 7, 8, 10, 11], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 12, 13], .clashSub [0, 1, 4, 5, 7, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 10, 11], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8, 9, 11, 12], .clashSub [0, 1, 3, 4, 5, 8, 9, 10, 11, 13, 14], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 12, 13], .br [false, false], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 4, 5, 6, 7, 9], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 11], .clashSub [0, 1, 3, 5, 6, 7, 8, 10], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 6, 7, 8, 9, 11], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 11, 13], .clashSub [0, 1, 4, 5, 7, 8, 9, 10, 12], .clashSub [0, 1, 2, 3, 4, 8, 10], .clashSub [0, 1, 2, 4, 5, 7], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 4, 5, 6, 8, 9, 11], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 11, 13], .clashSub [0, 1, 3, 5, 6, 7, 9, 10, 12], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 6, 7, 8, 10, 11, 13], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 12, 13, 15], .clashSub [0, 1, 4, 5, 7, 8, 9, 11, 12, 14], .split 0 [false], .clashSub [0, 2, 3, 4, 9, 10, 12, 13], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8, 9, 11, 12, 14], .clashSub [0, 1, 3, 4, 5, 8, 9, 10, 11, 13, 14, 16], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 12, 13, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x z) (f x (f y (f z (f z y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0036

/-!
## dev0037
Law as stored: x = y*(x*((z*(x*y))*(y*(z*z))))
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) => C(y,<x,<h2,<y,<z,z>>>>,x)
Provenance: runs8/clause/rows_clause.json[37] (id dev0037, kind archive)
-/
namespace Cert_dev0037

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 4) (.node (.var 1) (.node (.var 2) (.var 2))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.node (.var 1) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 2) (.opq (.var 0) (.var 1))) (.free (.var 1) (.free (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 5, 6, 7, 9, 10], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [0, 1], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 11], .clashSub [0, 1, 4, 5, 6, 8, 9, 10], .split 2 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10, 11], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13], .clashSub [1, 2, 4, 5, 8, 9, 10, 11, 13, 14, 15], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10, 11], .br [false, false], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 9, 10], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [0, 1], .clashSub [0, 1, 2, 4, 5, 6, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 11], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 11, 13], .clashSub [0, 1, 4, 5, 6, 8, 9, 10, 12], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 11], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 9, 11, 12, 14], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f z (f x y)) (f y (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0037

/-!
## dev0038
Law as stored: x = (y*y)*((z*(x*x))*z)
Program (stored text, orientation law): => C(<y,y>,<<z,<x,x>>,z>,x)
Provenance: runs8/clause/rows_clause.json[38] (id dev0038, kind archive)
-/
namespace Cert_dev0038

def P : Program := [{ prem := [], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 2) (.free (.var 0) (.var 0))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2))]
def I : List Ins := [.clash, .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f z (f x x)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0038

/-!
## dev0039
Law as stored: x = ((((y*y)*(y*z))*x)*x)*(y*z)
Program (stored text, orientation law): S(y,z,h1) & S(y,z,h2) => C(<<<<y,y>,h1>,x>,x>,h2,x)
Provenance: runs8/clause/rows_clause.json[39] (id dev0039, kind archive)
-/
namespace Cert_dev0039

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 0)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))) (.var 0)) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 2))) (.var 0)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .br [false, false], .clashSub [0, 3], .clashSub [0, 2, 3, 4], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .br [false, true], .clashSub [0, 1, 6], .clashSub [0, 5], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 2, 3, 5, 7], .br [true, false], .clashSub [0, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f y z)) x) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0039

#print axioms Cert_dev0020.model
#print axioms Cert_dev0021.model
#print axioms Cert_dev0022.model
#print axioms Cert_dev0025.model
#print axioms Cert_dev0026.model
#print axioms Cert_dev0027.model
#print axioms Cert_dev0028.model
#print axioms Cert_dev0029.model
#print axioms Cert_dev0030.model
#print axioms Cert_dev0031.model
#print axioms Cert_dev0032.model
#print axioms Cert_dev0033.model
#print axioms Cert_dev0034.model
#print axioms Cert_dev0035.model
#print axioms Cert_dev0036.model
#print axioms Cert_dev0037.model
#print axioms Cert_dev0038.model
#print axioms Cert_dev0039.model

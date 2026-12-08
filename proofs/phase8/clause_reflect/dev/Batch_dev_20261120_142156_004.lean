import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142156_004
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0081
Law as stored: x = (y*((x*(x*z))*y))*((x*x)*y)
Program (stored text, orientation law): S(x,z,h1) & S(<x,h1>,y,h2) => C(<y,h2>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[81] (id dev0081, kind archive)
-/
namespace Cert_dev0081

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.node (.var 0) (.var 3)), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 4)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.node (.var 0) (.var 2))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.free (.var 0) (.opq (.var 0) (.var 2))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.node (.var 0) (.var 2))) (.var 1))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5], .br [false, false], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 3 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 7], .clashSub [0, 1, 3, 4, 5, 6], .br [false, true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 1 [true], .split 2 [false], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 1, 3, 5, 7, 8, 9], .split 1 [false], .split 1 [true], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 9, 10, 11], .clashSub [1, 2, 3, 4, 5, 6, 9, 11, 13], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .split 3 [false], .clashSub [0, 1, 2, 5, 8, 10, 12], .clashSub [1, 2, 3, 4, 7, 10, 12, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x (f x z)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0081

/-!
## dev0082
Law as stored: x = (y*((x*(z*x))*(y*z)))*(z*z)
Program (stored text, orientation law): S(z,x,h1) & S(y,z,h2) => C(<y,<<x,h1>,h2>>,<z,z>,x)
Provenance: runs8/clause/rows_clause.json[82] (id dev0082, kind archive)
-/
namespace Cert_dev0082

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 0) (.var 3)) (.var 4))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.var 2)))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.opq (.var 1) (.var 2))))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clash, .br [false, false], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 6, 7], .clashSub [0, 2, 3, 8, 9], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9], .clashSub [1, 5, 6, 7, 10, 11], .clashSub [1, 3, 4, 5, 6, 7, 9, 10], .split 1 [false], .clashSub [0, 1, 7], .clashSub [0, 2, 3, 9], .split 1 [false], .clashSub [0, 1, 5], .clashSub [0, 2, 3, 7], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 3 [false], .clashSub [0, 3, 6], .clashSub [0, 2, 5, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x (f z x)) (f y z))) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0082

/-!
## dev0083
Law as stored: x = (y*((z*(w*z))*y))*((x*x)*y)
Program (stored text, orientation law): S(w,z,h1) & S(<z,h1>,y,h2) => C(<y,h2>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[83] (id dev0083, kind archive)
-/
namespace Cert_dev0083

def P : Program := [{ prem := [((.var 3), (.var 2), (.var 4)), ((.node (.var 2) (.var 4)), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 5)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 2) (.node (.var 3) (.var 2))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.free (.var 2) (.opq (.var 3) (.var 2))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 2)))), (.var (.opq (.node (.node (.var 2) (.node (.var 3) (.var 2))) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [1, 2, 3, 4, 6], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f z (f w z)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0083

/-!
## dev0084
Law as stored: x = (y*y)*((z*(x*(y*(y*x))))*z)
Program (stored text, orientation law): S(y,x,h1) & S(y,h1,h2) => C(<y,y>,<<z,<x,h2>>,z>,x)
Provenance: runs8/clause/rows_clause.json[84] (id dev0084, kind archive)
-/
namespace Cert_dev0084

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 2) (.node (.var 0) (.var 4))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 0))))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 2) (.free (.var 0) (.opq (.var 1) (.opq (.var 1) (.var 0))))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .br [false, false], .clashSub [0, 5], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f z (f x (f y (f y x)))) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0084

/-!
## dev0085
Law as stored: x = (y*((((z*x)*z)*y)*x))*(y*z)
Program (stored text, orientation law): S(z,x,h1) & S(y,z,h2) => C(<y,<<<h1,z>,y>,x>>,h2,x)
Provenance: runs8/clause/rows_clause.json[85] (id dev0085, kind archive)
-/
namespace Cert_dev0085

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.node (.node (.var 3) (.var 2)) (.var 1)) (.var 0))), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 2) (.var 0)) (.var 2)) (.var 1)) (.var 0))) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.opq (.var 2) (.var 0)) (.var 2)) (.var 1)) (.var 0)))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .split 1 [false], .clash, .clashSub [0, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [true], .clashSub [0, 1, 3, 5], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 8], .clashSub [0, 2, 3, 4, 6, 8, 10], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11, 12], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .br [false, false]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f z x) z) y) x)) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0085

/-!
## dev0086
Law as stored: x = (((y*y)*(y*x))*x)*((y*x)*z)
Program (stored text, orientation law): S(y,x,h1) & S(y,x,h2) & S(h2,z,h3) => C(<<<y,y>,h1>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[86] (id dev0086, kind archive)
-/
namespace Cert_dev0086

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 0))) (.var 0)) (.node (.node (.var 1) (.var 0)) (.var 2)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 0))) (.var 0))
def m1 : MTm := (.opq (.opq (.var 1) (.var 0)) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2))))]
def I : List Ins := [.split 1 [false], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .split 1 [false], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 7], .br [false, true], .br [false, false], .clashSub [0, 1, 5], .split 0 [false], .clashSub [0, 1, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 8, 10], .clashSub [0, 2, 3, 7, 8, 9, 10, 12], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 12], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 14], .split 0 [false], .split 2 [true], .clashSub [0, 2, 4, 6, 8], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 8, 10, 12], .clashSub [0, 2, 3, 5, 6, 8, 10, 12, 14], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 8, 10, 12, 14], .clashSub [0, 2, 3, 5, 6, 7, 10, 12, 14, 16], .clashSub [0, 2, 3, 5, 9], .br [true, false], .clashSub [0, 3, 4], .br [false, false]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f y x)) x) (f (f y x) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0086

/-!
## dev0087
Law as stored: x = y*((x*(y*(((y*z)*x)*z)))*y)
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) & S(h2,z,h3) & S(y,h3,h4) => C(y,<<x,h4>,y>,x)
Provenance: runs8/clause/rows_clause.json[87] (id dev0087, kind archive)
-/
namespace Cert_dev0087

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 4), (.var 2), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 6)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.var 2)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.opq (.opq (.opq (.var 1) (.var 2)) (.var 0)) (.var 2)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 8, 9, 10, 11, 12, 13, 14], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17], .clashSub [1, 2, 3, 4, 6, 7, 13, 14, 15, 16, 17, 18, 19], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [1, 2, 3, 4], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 5, 7, 8, 9], .clashSub [0, 1, 2, 8, 9, 10], .clashSub [0, 1, 2, 4, 5, 7, 9, 10, 11], .clashSub [0, 1, 2, 10, 11, 12], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 6, 7], .br [false, true], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 10], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 11, 12, 13, 14, 15, 16, 17, 18, 19], .clashSub [1, 2, 3, 4, 6, 7, 13, 14, 15, 16, 17, 18, 19, 20, 21], .clashSub [0, 1, 2, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 8, 9], .br [false, false], .clashSub [0, 1, 2, 3, 5, 7, 8, 9, 11], .clashSub [0, 1, 2, 5, 6, 7, 9, 11, 12], .clashSub [0, 1, 2, 4, 5, 7, 9, 10, 11, 13], .clashSub [0, 1, 2, 7, 8, 9, 11, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y (f (f (f y z) x) z))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0087

/-!
## dev0089
Law as stored: x = (((y*y)*y)*x)*(y*(z*(w*y)))
Program (stored text, orientation law): S(w,y,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[89] (id dev0089, kind archive)
-/
namespace Cert_dev0089

def P : Program := [{ prem := [((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 1)))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.var 2) (.opq (.var 3) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 1))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) y) x) (f y (f z (f w y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0089

/-!
## dev0090
Law as stored: x = (y*((y*(z*y))*y))*((x*x)*y)
Program (stored text, orientation law): S(z,y,h1) => C(<y,<<y,h1>,y>>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[90] (id dev0090, kind archive)
-/
namespace Cert_dev0090

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.node (.var 1) (.node (.node (.var 1) (.var 3)) (.var 1))), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 1) (.opq (.var 2) (.var 1))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1], .clashSub [0, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f z y)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0090

/-!
## dev0091
Law as stored: x = (((y*y)*y)*x)*(y*((y*z)*w))
Program (stored text, orientation law): S(y,z,h1) & S(h1,w,h2) & S(y,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[91] (id dev0091, kind archive)
-/
namespace Cert_dev0091

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 3))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 3)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 3)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) y) x) (f y (f (f y z) w)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0091

/-!
## dev0092
Law as stored: x = (y*((x*(z*w))*y))*((x*x)*y)
Program (stored text, orientation law): S(z,w,h1) & S(x,h1,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[92] (id dev0092, kind archive)
-/
namespace Cert_dev0092

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 4), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.node (.var 1) (.var 6)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 3))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.var 0) (.opq (.var 2) (.var 3))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 3))))), (.var (.opq (.node (.node (.var 0) (.node (.var 2) (.var 3))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f x (f z w)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0092

/-!
## dev0093
Law as stored: x = (y*(((x*z)*x)*y))*((z*y)*z)
Program (stored text, orientation law): S(x,z,h1) & S(z,y,h2) => C(<y,<<h1,x>,y>>,<h2,z>,x)
Provenance: runs8/clause/rows_clause.json[93] (id dev0093, kind archive)
-/
namespace Cert_dev0093

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 0)) (.var 1))), (.node (.var 4) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 2)) (.var 0)) (.var 1))) (.node (.node (.var 2) (.var 1)) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 0) (.var 2)) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.opq (.var 2) (.var 1)) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .split 1 [true], .clash, .split 0 [true], .clashSub [0, 1, 2, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 4, 5, 7, 8, 9], .clashSub [0, 2, 4, 6, 7, 9, 10, 11], .clashSub [0, 2, 3], .split 0 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 4, 5, 6], .clashSub [0, 2, 4, 6, 7, 8], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3], .split 0 [true], .clashSub [0, 1, 2, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 4, 5, 7, 8, 9], .clashSub [0, 2, 4, 6, 7, 9, 10, 11], .split 1 [false], .clashSub [0, 2, 4], .clashSub [0, 2, 4, 6], .split 1 [false], .clashSub [0, 2, 4], .clashSub [0, 2, 4, 6], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 4, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 6, 7, 8, 9, 10, 11], .br [false, true], .split 1 [true], .clashSub [0, 1, 2, 3], .split 0 [true], .clashSub [0, 1, 2, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 4, 5, 7, 8, 9], .clashSub [0, 2, 4, 6, 7, 9, 10, 11], .split 3 [false], .clashSub [0, 2, 9], .clashSub [0, 2, 4, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f x z) x) y)) (f (f z y) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0093

/-!
## dev0094
Law as stored: x = (y*z)*(x*((x*(w*z))*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(w,z,h2) & S(x,h2,h3) => C(h1,<x,<h3,<z,z>>>,x)
Provenance: runs8/clause/rows_clause.json[94] (id dev0094, kind archive)
-/
namespace Cert_dev0094

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 3), (.var 2), (.var 5)), ((.var 0), (.var 5), (.var 6))], head := ((.var 4), (.node (.var 0) (.node (.var 6) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.node (.var 0) (.node (.var 3) (.var 2))) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 0) (.opq (.var 3) (.var 2))) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 3) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 3) (.var 2)))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 0 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [true], .clashSub [0, 2, 3], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 3, 4, 5, 8, 9], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 8, 9], .clashSub [1, 2, 4, 5, 6, 7, 10, 11], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 4, 5, 6], .split 2 [true], .clashSub [0, 2, 3, 4, 7, 8, 9], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 11, 12, 13], .clashSub [1, 2, 3, 4, 5, 8, 9, 10, 13, 14, 15], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 8, 9, 10, 13, 14, 15], .clashSub [1, 2, 4, 5, 6, 7, 10, 11, 12, 15, 16, 17], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8], .clashSub [1, 2, 4, 5, 8, 9, 10], .split 0 [false], .split 0 [true], .clashSub [0, 1, 6, 7, 8], .split 2 [true], .clashSub [0, 2, 3, 4, 9, 10, 11], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 13, 14, 15], .clashSub [1, 2, 3, 4, 5, 8, 9, 10, 15, 16, 17], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 8, 9, 10, 15, 16, 17], .clashSub [1, 2, 4, 5, 6, 7, 10, 11, 12, 17, 18, 19], .split 0 [false], .clashSub [0, 2, 3, 8, 9, 10], .clashSub [1, 2, 4, 5, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y z) (f x (f (f x (f w z)) (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0094

/-!
## dev0095
Law as stored: x = (y*((z*(w*z))*y))*((x*x)*y)
Program (stored text, orientation law): S(w,z,h1) & S(<z,h1>,y,h2) & S(y,h2,h3) => C(h3,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[95] (id dev0095, kind archive)
-/
namespace Cert_dev0095

def P : Program := [{ prem := [((.var 3), (.var 2), (.var 4)), ((.node (.var 2) (.var 4)), (.var 1), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.var 6), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 2) (.node (.var 3) (.var 2))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.opq (.var 1) (.opq (.free (.var 2) (.opq (.var 3) (.var 2))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 2)))), (.var (.opq (.node (.node (.var 2) (.node (.var 3) (.var 2))) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.node (.var 3) (.var 2))) (.var 1)))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clash, .split 1 [false], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 5, 6, 7, 8], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [1, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 7, 8], .clashSub [1, 2, 4, 5, 9, 10], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5], .clashSub [1, 3, 4], .split 0 [true], .clashSub [0, 2, 3, 5, 7], .split 2 [false], .clashSub [0, 1, 2, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 5, 6, 7, 10, 11], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7], .clashSub [1, 3, 5, 6], .split 0 [true], .clashSub [0, 2, 3, 7, 9], .split 2 [false], .clashSub [0, 1, 2, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 5, 6, 7, 10, 11], .clashSub [2, 3, 4, 5], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [1, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 7, 8], .clashSub [1, 2, 4, 5, 9, 10], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5], .clashSub [1, 3, 4], .split 0 [true], .clashSub [0, 2, 3, 5, 7], .split 2 [false], .clashSub [0, 1, 2, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 5, 6, 7, 10, 11], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7], .clashSub [1, 3, 5, 6], .split 0 [true], .clashSub [0, 2, 3, 7, 9], .split 2 [false], .clashSub [0, 1, 2, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 5, 6, 7, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 5, 7, 8, 9, 11], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 5, 6, 7, 8, 10], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [1, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 7, 8], .clashSub [1, 2, 4, 5, 9, 10], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5], .clashSub [1, 3, 4], .split 0 [true], .clashSub [0, 2, 3, 5, 7], .split 2 [false], .clashSub [0, 1, 2, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 5, 6, 7, 10, 11], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7], .clashSub [1, 3, 5, 6], .split 0 [true], .clashSub [0, 2, 3, 7, 9], .split 2 [false], .clashSub [0, 1, 2, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 5, 6, 7, 10, 11], .clashSub [2, 3, 4, 5, 7], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [1, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 7, 8], .clashSub [1, 2, 4, 5, 9, 10], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5], .clashSub [1, 3, 4], .split 0 [true], .clashSub [0, 2, 3, 5, 7], .split 2 [false], .clashSub [0, 1, 2, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 5, 6, 7, 10, 11], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7], .clashSub [1, 3, 5, 6], .split 0 [true], .clashSub [0, 2, 3, 7, 9], .split 2 [false], .clashSub [0, 1, 2, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 5, 6, 7, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 5, 7, 8, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f z (f w z)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0095

/-!
## dev0097
Law as stored: x = ((((y*z)*y)*y)*x)*(y*(y*z))
Program (stored text, orientation law): S(y,z,h1) & S(y,z,h2) & S(y,h2,h3) => C(<<<h1,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[97] (id dev0097, kind archive)
-/
namespace Cert_dev0097

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 1)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 2))))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.var 1) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .split 2 [false], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, true], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 8], .clashSub [0, 2, 4, 5, 10], .clashSub [0, 1, 6], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5], .br [true, false], .clashSub [0, 4, 5], .br [false, false]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) y) x) (f y (f y z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0097

/-!
## dev0098
Law as stored: x = (((y*y)*y)*x)*((y*x)*(y*z))
Program (stored text, orientation law): S(y,y,h1) & S(y,x,h2) & S(y,z,h3) => C(<<h1,y>,x>,<h2,h3>,x)
Provenance: runs8/clause/rows_clause.json[98] (id dev0098, kind archive)
-/
namespace Cert_dev0098

def P : Program := [{ prem := [((.var 1), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.node (.var 3) (.var 1)) (.var 0)), (.node (.var 4) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.var 2))))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.free (.opq (.var 1) (.var 0)) (.opq (.var 1) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, true], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .br [false, false], .br [false, false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .split 0 [true], .split 1 [false], .clashSub [0, 1, 5, 8, 10], .clashSub [0, 2, 3, 7, 10, 12], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 12], .clashSub [0, 2, 3, 4], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 8, 9], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f (f y x) (f y z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0098

/-!
## dev0099
Law as stored: x = ((y*z)*(x*z))*(x*(z*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) & S(z,z,h3) => C(<h1,h2>,<x,<z,h3>>,x)
Provenance: runs8/clause/rows_clause.json[99] (id dev0099, kind archive)
-/
namespace Cert_dev0099

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 2), (.var 2), (.var 5))], head := ((.node (.var 3) (.var 4)), (.node (.var 0) (.node (.var 2) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 2))) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.opq (.var 0) (.var 2)))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.opq (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 1 [false], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 4, 5], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .split 1 [true], .split 3 [false], .clashSub [0, 1, 6, 7, 10], .clashSub [1, 2, 3, 8, 9, 12], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 10, 12], .clashSub [1, 2, 3, 4], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 11], .clashSub [1, 2, 3, 4, 5, 7, 8, 10], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f x z)) (f x (f z (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0099

#print axioms Cert_dev0081.model
#print axioms Cert_dev0082.model
#print axioms Cert_dev0083.model
#print axioms Cert_dev0084.model
#print axioms Cert_dev0085.model
#print axioms Cert_dev0086.model
#print axioms Cert_dev0087.model
#print axioms Cert_dev0089.model
#print axioms Cert_dev0090.model
#print axioms Cert_dev0091.model
#print axioms Cert_dev0092.model
#print axioms Cert_dev0093.model
#print axioms Cert_dev0094.model
#print axioms Cert_dev0095.model
#print axioms Cert_dev0097.model
#print axioms Cert_dev0098.model
#print axioms Cert_dev0099.model

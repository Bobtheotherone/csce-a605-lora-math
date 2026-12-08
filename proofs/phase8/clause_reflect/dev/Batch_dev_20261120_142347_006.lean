import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142347_006
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0120
Law as stored: x = (y*(((z*x)*y)*y))*((x*x)*y)
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[120] (id dev0120, kind archive)
-/
namespace Cert_dev0120

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 5)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 0)) (.var 1)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.opq (.var 2) (.var 0)) (.var 1)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 0)) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 8, 10], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 6, 7, 8, 10], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 8, 9, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z x) y) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0120

/-!
## dev0121
Law as stored: x = (y*(((z*y)*w)*y))*((x*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(h1,w,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[121] (id dev0121, kind archive)
-/
namespace Cert_dev0121

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.node (.var 1) (.var 6)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 1)) (.var 3)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.opq (.var 2) (.var 1)) (.var 3)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 3)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.var 3)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f (f z y) w) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0121

/-!
## dev0122
Law as stored: x = ((y*x)*(y*(((z*y)*z)*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) => C(<h1,<y,<<h2,z>,x>>>,y,x)
Provenance: runs8/clause/rows_clause.json[122] (id dev0122, kind archive)
-/
namespace Cert_dev0122

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.node (.var 3) (.node (.var 1) (.node (.node (.var 4) (.var 2)) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.node (.node (.node (.var 2) (.var 1)) (.var 2)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 0)) (.free (.var 1) (.free (.free (.opq (.var 2) (.var 1)) (.var 2)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 9, 11], .clashSub [0, 1, 3, 5, 6, 7, 9, 11, 13], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 8], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .split 1 [false], .clashSub [0, 4, 5, 6, 8, 9, 11, 12], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 11, 13, 14], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y x) (f y (f (f (f z y) z) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0122

/-!
## dev0123
Law as stored: x = (((((y*x)*y)*z)*x)*x)*(y*z)
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) => C(<<<<h1,y>,z>,x>,x>,h2,x)
Provenance: runs8/clause/rows_clause.json[123] (id dev0123, kind archive)
-/
namespace Cert_dev0123

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.node (.var 3) (.var 1)) (.var 2)) (.var 0)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 2)) (.var 0)) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.var 2)) (.var 0)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .split 0 [true], .clashSub [0, 1, 3, 4], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [0, 2, 3, 4, 6, 8, 9], .split 0 [true], .clashSub [0, 1, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8], .clashSub [0, 2, 3, 4, 6, 8, 9, 10], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4], .split 0 [true], .clashSub [0, 1, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11], .split 1 [true], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10, 11], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 12], .br [false, false]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) y) z) x) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0123

/-!
## dev0124
Law as stored: x = (((((y*z)*(z*y))*y)*x)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(z,y,h2) & S(h1,h2,h3) => C(<<<h3,y>,x>,x>,y,x)
Provenance: runs8/clause/rows_clause.json[124] (id dev0124, kind archive)
-/
namespace Cert_dev0124

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.var 0)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 1))) (.var 1)) (.var 0)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 2)) (.opq (.var 2) (.var 1))) (.var 1)) (.var 0)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 2, 3, 4, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6, 7, 9, 10, 12, 14], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 11], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 13], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 10], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 12], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 12], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 14], .clashSub [1, 4, 5, 6], .br [false, true], .br [false, true], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y z) (f z y)) y) x) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0124

/-!
## dev0125
Law as stored: x = y*(x*(x*(y*((z*(y*z))*z))))
Program (stored text, orientation law): S(y,z,h1) => C(y,<x,<x,<y,<<z,h1>,z>>>>,x)
Provenance: runs8/clause/rows_clause.json[125] (id dev0125, kind archive)
-/
namespace Cert_dev0125

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 2))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.node (.var 1) (.var 2))) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.free (.free (.var 2) (.opq (.var 1) (.var 2))) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clash, .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f (f z (f y z)) z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0125

/-!
## dev0128
Law as stored: x = (y*(((z*x)*w)*y))*((x*x)*y)
Program (stored text, orientation law): S(z,x,h1) & S(h1,w,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[128] (id dev0128, kind archive)
-/
namespace Cert_dev0128

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.node (.var 1) (.var 6)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 0)) (.var 3)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.opq (.var 2) (.var 0)) (.var 3)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 3)))), (.var (.opq (.node (.node (.node (.var 2) (.var 0)) (.var 3)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 8, 10], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f (f z x) w) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0128

/-!
## dev0129
Law as stored: x = y*(x*((y*x)*(y*(z*(z*y)))))
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) & S(z,h2,h3) => C(y,<x,<h1,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[129] (id dev0129, kind archive)
-/
namespace Cert_dev0129

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 3) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.node (.var 2) (.node (.var 2) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 1) (.var 0)) (.free (.var 1) (.opq (.var 2) (.opq (.var 2) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 2, 3, 4, 7], .clashSub [0, 1, 3, 4, 5, 9], .clashSub [0, 1, 2, 3, 4, 5], .clash, .split 0 [false], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 3, 4, 5, 11], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 3, 4, 5, 11], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 11], .clashSub [0, 1, 3, 4, 5, 13], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 3, 5, 6, 8, 9, 10, 11], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 8, 9, 10, 11], .clashSub [1, 2, 4, 5, 7, 8, 10, 11, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 8, 9], .clashSub [0, 1, 3, 4, 5, 9, 11], .clashSub [0, 1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 7, 9, 10], .clashSub [0, 1, 10, 11, 12], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 10], .clashSub [0, 1, 2, 4, 5, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 9], .clashSub [1, 2, 4, 5, 6, 8, 9, 11], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f y x) (f y (f z (f z y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0129

/-!
## dev0131
Law as stored: x = (y*((z*(z*x))*y))*((x*x)*y)
Program (stored text, orientation law): S(z,x,h1) & S(<z,h1>,y,h2) => C(<y,h2>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[131] (id dev0131, kind archive)
-/
namespace Cert_dev0131

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.node (.var 2) (.var 3)), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 4)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 2) (.node (.var 2) (.var 0))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.free (.var 2) (.opq (.var 2) (.var 0))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.node (.var 2) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5], .br [false, false], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 0 [false], .split 1 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 6, 9], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9], .clashSub [1, 2, 3, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 3, 8, 11], .clashSub [0, 1, 3, 4, 7, 8, 9, 10], .split 1 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 3, 8, 11], .split 1 [false], .clashSub [0, 1, 2, 4, 8, 9, 10, 11], .clashSub [1, 2, 3, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 11], .clashSub [1, 2, 3, 10, 13], .clashSub [0, 1, 3, 4, 9, 10, 11, 12], .br [false, true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 0 [true], .split 0 [true], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 5, 7, 8, 9], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 8, 10, 11, 12], .clashSub [1, 2, 3, 6], .clashSub [1, 3, 4, 6, 8, 9], .split 1 [false], .split 0 [false], .split 1 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18], .clashSub [1, 2, 3, 4, 5, 6, 8, 10, 12, 14], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 10, 12, 14], .clashSub [1, 2, 3, 4, 6, 7, 8, 10, 12, 14, 16], .clashSub [1, 2, 3, 6], .split 0 [false], .split 1 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 3, 9, 11, 12, 13], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 12, 14, 15, 16], .clashSub [1, 2, 3, 6], .clashSub [1, 3, 4, 5, 6, 8, 10, 12, 13], .split 0 [false], .split 0 [true], .clashSub [0, 1, 5, 11, 13, 14, 15], .split 1 [false], .clashSub [0, 1, 2, 4, 8, 14, 16, 17, 18], .clashSub [1, 2, 3, 6], .split 0 [false], .clashSub [0, 1, 2, 7, 13, 15, 16, 17], .clashSub [0, 1, 3, 4, 9, 15, 17, 18, 19], .split 1 [false], .split 1 [true], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 7, 11, 13, 14, 15], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 17, 18, 19], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 19, 20, 21], .clashSub [1, 2, 3, 11], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 7, 14, 16, 18], .clashSub [1, 2, 3, 4, 5, 7, 9, 16, 18, 20], .clashSub [1, 2, 3, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 13, 15, 16, 17], .clashSub [1, 2, 3, 5, 7, 8, 9, 11, 15, 17, 18, 19], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 11, 15, 17, 18, 19], .clashSub [1, 2, 4, 5, 7, 9, 10, 11, 13, 17, 19, 20, 21], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 11, 13, 14, 15], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 14, 16, 17, 18], .clashSub [1, 2, 3, 6], .clashSub [1, 3, 4, 5, 6, 8, 10, 12, 14, 15], .split 0 [true], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 9, 13, 15, 16, 17], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 7, 17, 19, 21], .clashSub [1, 2, 3, 4, 5, 7, 9, 19, 21, 23], .clashSub [1, 4, 5, 7, 8, 10, 14, 18, 20, 22], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 12, 16, 18, 19, 20], .clashSub [1, 2, 3, 4, 5, 7, 8, 9, 10, 14, 18, 20, 21, 22], .clashSub [1, 2, 4, 6, 7, 8, 9, 13, 17, 19, 20, 21], .split 1 [false], .split 1 [true], .split 0 [true], .clashSub [0, 1, 2, 13, 15, 16, 17], .split 1 [false], .clashSub [0, 1, 6, 7, 9, 10, 12, 14], .clashSub [1, 4, 6, 7, 18, 20, 22], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 16, 18, 19, 20], .split 0 [false], .clashSub [0, 2, 4, 5, 6, 8, 19, 21, 23], .clashSub [1, 2, 4, 6, 7, 8, 10, 21, 23, 25], .clashSub [1, 2, 3, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 15, 17, 18, 19], .clashSub [0, 1, 3, 4, 5, 17, 19, 20, 21], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9, 13, 17, 19, 20, 21], .clashSub [1, 2, 3, 4, 5, 7, 10, 11, 15, 19, 21, 22, 23]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f z (f z x)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0131

/-!
## dev0132
Law as stored: x = (y*(((y*z)*y)*y))*((x*x)*y)
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[132] (id dev0132, kind archive)
-/
namespace Cert_dev0132

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 5)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3], .split 0 [false], .split 2 [false], .clashSub [0, 1, 5, 7, 9, 11], .clashSub [1, 2, 3, 7, 9, 10, 11, 13], .split 2 [false], .split 1 [false], .split 0 [true], .clashSub [0, 1, 2, 4, 12, 15], .split 2 [false], .clashSub [0, 1, 15, 18], .clashSub [1, 2, 3, 17, 20], .clashSub [1, 2, 3, 5, 6, 10, 12, 14, 16], .clashSub [1, 2, 4, 5, 9, 11, 13, 15], .clashSub [1, 2, 4, 5, 6], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 8 [false], .clashSub [0, 2, 3, 4, 6, 8], .split 2 [false], .clashSub [0, 2, 5, 7, 9, 11], .clashSub [1, 2, 4, 7, 9, 11, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y z) y) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0132

/-!
## dev0133
Law as stored: x = ((y*x)*y)*((z*(x*(x*y)))*z)
Program (stored text, orientation law): S(y,x,h1) & S(x,y,h2) => C(<h1,y>,<<z,<x,h2>>,z>,x)
Provenance: runs8/clause/rows_clause.json[133] (id dev0133, kind archive)
-/
namespace Cert_dev0133

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.var 3) (.var 1)), (.node (.node (.var 2) (.node (.var 0) (.var 4))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.node (.var 2) (.node (.var 0) (.node (.var 0) (.var 1)))) (.var 2)))
def m0 : MTm := (.free (.opq (.var 1) (.var 0)) (.var 1))
def m1 : MTm := (.free (.free (.var 2) (.free (.var 0) (.opq (.var 0) (.var 1)))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .split 0 [false], .split 0 [false], .clash, .clashSub [1, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 4, 6, 7, 8], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 4, 5, 6, 7, 8, 9], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 4, 5, 6, 7, 8, 9], .br [false, true], .split 1 [true], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 4, 6, 7, 8], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 7, 8], .clashSub [1, 2, 3, 5, 6, 9, 10], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 9, 10], .clashSub [1, 2, 4, 5, 7, 8, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y x) y) (f (f z (f x (f x y))) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0133

/-!
## dev0134
Law as stored: x = (((y*y)*(y*x))*x)*(y*z)
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) => C(<<<y,y>,h1>,x>,h2,x)
Provenance: runs8/clause/rows_clause.json[134] (id dev0134, kind archive)
-/
namespace Cert_dev0134

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 0))) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 0))) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .br [false, false], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 7], .br [false, false], .split 0 [true], .clashSub [0, 1, 6], .split 1 [false], .clashSub [0, 1, 2, 4, 9], .clashSub [0, 2, 3, 4, 6, 11], .split 2 [true], .clashSub [0, 1, 3, 5, 7], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 8, 10], .clashSub [0, 2, 3, 4, 6, 8, 10, 12], .br [false, false]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f y x)) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0134

/-!
## dev0135
Law as stored: x = (y*((((x*z)*z)*(y*x))*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(h1,z,h2) & S(y,x,h3) & S(h2,h3,h4) => C(<y,<h4,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[135] (id dev0135, kind archive)
-/
namespace Cert_dev0135

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 0), (.var 5)), ((.var 4), (.var 5), (.var 6))], head := ((.node (.var 1) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 2)) (.var 2)) (.node (.var 1) (.var 0))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.opq (.opq (.var 0) (.var 2)) (.var 2)) (.opq (.var 1) (.var 0))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.node (.var 0) (.var 2)) (.var 2)) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 4], .split 2 [false], .split 2 [false], .clashSub [0, 1, 3, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 7, 10, 11], .clashSub [0, 1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 4, 5, 6, 7, 8], .br [false, true], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 5, 6], .split 0 [false], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 5, 10, 11], .clashSub [0, 1, 3, 4, 5, 7, 12, 13], .split 2 [false], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 9, 14, 15], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 18, 19], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 12, 13, 15, 20, 21], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 8], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 14, 15, 17, 22, 23], .clashSub [0, 1, 4, 6, 7, 8, 10, 15, 16], .clashSub [0, 1, 3, 4, 9, 14, 15], .split 0 [true], .split 0 [false], .clashSub [0, 1, 7, 12, 13], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 2 [false], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 11, 16, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 20, 21], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 12, 13, 14, 15, 17, 22, 23], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 8], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 14, 15, 16, 17, 19, 24, 25], .clashSub [0, 1, 4, 6, 7, 8, 9, 10, 12, 17, 18], .clashSub [0, 1, 3, 4, 11, 16, 17], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 7, 12, 13], .clashSub [0, 1, 3, 4, 5, 7], .split 2 [false], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 11, 16, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 15, 20, 21], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 12, 13, 15, 17, 22, 23], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 8], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 14, 15, 17, 19, 24, 25], .clashSub [0, 1, 4, 6, 7, 8, 10, 12, 17, 18], .clashSub [0, 1, 3, 4, 11, 16, 17], .split 0 [true], .split 0 [false], .clashSub [0, 1, 9, 14, 15], .clashSub [0, 1, 3, 4, 6, 7, 9], .split 2 [false], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 13, 18, 19], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 17, 22, 23], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 11, 19, 24, 25], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 8], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 14, 16, 17, 19, 21, 26, 27], .clashSub [0, 1, 4, 6, 7, 9, 10, 12, 14, 19, 20], .clashSub [0, 1, 3, 4, 13, 18, 19], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 8, 9, 10, 11], .clashSub [0, 1, 2, 7, 8], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 8, 10, 11], .clashSub [0, 1, 2, 7, 8], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 7, 8], .br [false, false], .clashSub [0, 1, 2, 6, 7, 9, 10], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 8, 9, 11, 12], .clashSub [0, 1, 2, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f x z) z) (f y x)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0135

/-!
## dev0136
Law as stored: x = y*((x*(y*((z*x)*(z*x))))*y)
Program (stored text, orientation law): S(z,x,h1) & S(z,x,h2) => C(y,<<x,<y,<h1,h2>>>,y>,x)
Provenance: runs8/clause/rows_clause.json[136] (id dev0136, kind archive)
-/
namespace Cert_dev0136

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 2), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 1) (.node (.var 3) (.var 4)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.var 2) (.var 0))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 1) (.free (.opq (.var 2) (.var 0)) (.opq (.var 2) (.var 0))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y (f (f z x) (f z x)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0136

/-!
## dev0137
Law as stored: x = (y*((y*z)*y))*((x*x)*y)
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) => C(<y,h2>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[137] (id dev0137, kind archive)
-/
namespace Cert_dev0137

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 4)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y z) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0137

/-!
## dev0138
Law as stored: x = (y*z)*(x*(x*((y*z)*(z*z))))
Program (stored text, orientation law): S(y,z,h1) & S(y,z,h2) & S(z,z,h3) => C(h1,<x,<x,<h2,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[138] (id dev0138, kind archive)
-/
namespace Cert_dev0138

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 2), (.var 2), (.var 5))], head := ((.var 3), (.node (.var 0) (.node (.var 0) (.node (.var 4) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.opq (.var 1) (.var 2)) (.opq (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [1, 2], .clashSub [1, 2, 3, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 12], .split 0 [false], .split 1 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 3, 4, 5, 6, 7, 9, 10], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .br [false, true], .clashSub [1, 2], .clashSub [1, 2, 3, 7, 9], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 11], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 12, 14], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 14, 16], .split 0 [false], .split 1 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 3, 4, 5, 6, 7, 9, 10], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f x (f (f y z) (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0138

#print axioms Cert_dev0120.model
#print axioms Cert_dev0121.model
#print axioms Cert_dev0122.model
#print axioms Cert_dev0123.model
#print axioms Cert_dev0124.model
#print axioms Cert_dev0125.model
#print axioms Cert_dev0128.model
#print axioms Cert_dev0129.model
#print axioms Cert_dev0131.model
#print axioms Cert_dev0132.model
#print axioms Cert_dev0133.model
#print axioms Cert_dev0134.model
#print axioms Cert_dev0135.model
#print axioms Cert_dev0136.model
#print axioms Cert_dev0137.model
#print axioms Cert_dev0138.model

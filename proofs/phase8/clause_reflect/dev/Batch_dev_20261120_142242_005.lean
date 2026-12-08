import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142242_005
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0100
Law as stored: x = (((((y*z)*(z*y))*y)*x)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(z,y,h2) => C(<<<<h1,h2>,y>,x>,x>,y,x)
Provenance: runs8/clause/rows_clause.json[100] (id dev0100, kind archive)
-/
namespace Cert_dev0100

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.node (.node (.node (.node (.var 3) (.var 4)) (.var 1)) (.var 0)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 1))) (.var 1)) (.var 0)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 2)) (.opq (.var 2) (.var 1))) (.var 1)) (.var 0)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 3, 4, 5], .clashSub [0, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 11], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y z) (f z y)) y) x) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0100

/-!
## dev0101
Law as stored: x = (y*((x*x)*(z*y)))*(z*(x*z))
Program (stored text, orientation law): S(z,y,h1) & S(x,z,h2) => C(<y,<<x,x>,h1>>,<z,h2>,x)
Provenance: runs8/clause/rows_clause.json[101] (id dev0101, kind archive)
-/
namespace Cert_dev0101

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 3))), (.node (.var 2) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 2) (.var 1)))) (.node (.var 2) (.node (.var 0) (.var 2))))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 0) (.var 0)) (.opq (.var 2) (.var 1))))
def m1 : MTm := (.free (.var 2) (.opq (.var 0) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .br [false, false], .split 0 [true], .clashSub [0, 1, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 7], .clashSub [0, 2, 4, 5, 6, 9], .split 1 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 6, 7, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 6], .br [false, false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 10], .split 0 [true], .clashSub [0, 1, 6], .split 1 [false], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 2, 4, 5, 6, 11], .split 0 [true], .split 2 [false], .clashSub [0, 1, 2, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 2, 3, 5, 7, 8, 9, 10, 12], .split 0 [true], .clashSub [0, 1, 5, 6, 10], .split 1 [false], .clashSub [0, 2, 3, 4, 8, 9, 13], .clashSub [0, 2, 4, 5, 6, 10, 11, 15], .br [false, false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 10], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x x) (f z y))) (f z (f x z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0101

/-!
## dev0102
Law as stored: x = (((y*y)*y)*x)*(y*z)
Program (stored text, orientation law): S(<y,y>,y,h1) & S(y,z,h2) => C(<h1,x>,h2,x)
Provenance: runs8/clause/rows_clause.json[102] (id dev0102, kind archive)
-/
namespace Cert_dev0102

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 3) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.opq (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 0 [true], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, true], .split 0 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 2, 3, 5, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0102

/-!
## dev0103
Law as stored: x = (y*(x*x))*((y*(y*(z*x)))*y)
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[103] (id dev0103, kind archive)
-/
namespace Cert_dev0103

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 0)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 0))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f y (f z x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0103

/-!
## dev0105
Law as stored: x = (y*(z*y))*(((x*(y*x))*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) & S(x,h2,h3) => C(<y,h1>,<<h3,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[105] (id dev0105, kind archive)
-/
namespace Cert_dev0105

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.var 1) (.var 3)), (.node (.node (.var 5) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.free (.opq (.var 0) (.opq (.var 1) (.var 0))) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .br [false, true], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .split 0 [true], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 5, 7, 12], .clashSub [1, 2, 3, 7, 9, 14], .split 0 [false], .clashSub [0, 1, 2, 7, 9, 14], .clashSub [1, 2, 3, 4, 9, 11, 16], .split 0 [true], .split 0 [false], .clashSub [0, 1, 7, 9, 14], .clashSub [1, 2, 3, 9, 11, 16], .split 0 [false], .clashSub [0, 1, 2, 9, 11, 16], .clashSub [1, 2, 3, 4, 11, 13, 18], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 7, 9, 14], .clashSub [1, 2, 3, 9, 11, 16], .split 0 [false], .clashSub [0, 1, 2, 9, 11, 16], .clashSub [1, 2, 3, 4, 11, 13, 18], .split 0 [true], .split 0 [false], .clashSub [0, 1, 9, 11, 16], .clashSub [1, 2, 3, 11, 13, 18], .split 0 [false], .clashSub [0, 1, 2, 11, 13, 18], .clashSub [1, 2, 3, 4, 13, 15, 20], .clashSub [0, 1, 4, 5], .split 0 [false], .split 0 [false], .split 0 [false], .split 4 [false], .clashSub [0, 1, 2, 5, 8, 13], .split 3 [false], .clashSub [0, 2, 3, 8, 9, 11, 16], .clashSub [1, 2, 4, 5, 6, 7, 10, 13, 18], .clashSub [0, 1, 3], .split 0 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 7, 10, 15], .split 3 [false], .clashSub [0, 2, 3, 10, 11, 13, 18], .clashSub [1, 2, 4, 5, 7, 8, 12, 15, 20], .clashSub [0, 1, 4, 5], .split 0 [false], .split 0 [false], .split 4 [false], .clashSub [0, 1, 2, 7, 10, 15], .split 3 [false], .clashSub [0, 2, 3, 10, 11, 13, 18], .clashSub [1, 2, 4, 5, 6, 7, 12, 15, 20], .clashSub [0, 1, 3], .split 0 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 9, 12, 17], .split 3 [false], .clashSub [0, 2, 3, 12, 13, 15, 20], .clashSub [1, 2, 4, 5, 7, 8, 14, 17, 22], .clashSub [0, 1, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z y)) (f (f (f x (f y x)) x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0105

/-!
## dev0106
Law as stored: x = y*(x*(x*(y*((z*w)*(w*y)))))
Program (stored text, orientation law): S(z,w,h1) & S(w,y,h2) & S(h1,h2,h3) => C(y,<x,<x,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[106] (id dev0106, kind archive)
-/
namespace Cert_dev0106

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 3), (.var 1), (.var 5)), ((.var 4), (.var 5), (.var 6))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 6)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.node (.var 3) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 2) (.var 3)) (.opq (.var 3) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 3) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.node (.var 3) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [1, 2, 3, 4], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 12], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .br [false, false], .br [false, false], .clashSub [1, 2, 3, 4, 6], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 12], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8, 9, 10, 12], .clashSub [1, 2, 4, 5, 8, 9, 10, 11, 12, 14], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 8, 9, 10, 12], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 11, 14], .split 0 [false], .clashSub [0, 2, 3, 8, 9, 10, 11, 12, 14], .clashSub [1, 2, 4, 5, 10, 11, 12, 13, 14, 16], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 10, 12], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 14], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 10], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f x (f y (f (f z w) (f w y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0106

/-!
## dev0107
Law as stored: x = ((((y*(y*z))*z)*(x*y))*x)*z
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(x,y,h3) => C(<<<h2,z>,h3>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[107] (id dev0107, kind archive)
-/
namespace Cert_dev0107

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 2)) (.var 5)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 2)) (.node (.var 0) (.var 1))) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 2)) (.opq (.var 0) (.var 1))) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 2 [true], .clashSub [0, 1, 3, 4], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6, 8, 9], .br [false, false], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 8, 9, 10], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 7, 12, 13, 14], .clashSub [0, 2, 3, 8, 9, 10], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 8, 9], .clashSub [0, 2, 3, 5, 6, 7, 10, 11], .split 0 [false], .split 0 [false], .split 0 [false], .split 5 [false], .clashSub [0, 1, 2, 3, 4, 9, 10, 11, 12], .clashSub [0, 2, 4, 5, 6, 11, 12, 14], .clashSub [0, 1, 3, 5, 10, 11, 13, 14], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 9, 10, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 7, 12, 13, 15, 16], .clashSub [0, 2, 3, 4, 9, 14, 15, 17, 18], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9], .clash, .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 10, 11], .clashSub [0, 2, 3, 5, 6, 7, 12, 13], .split 2 [false], .clashSub [0, 1, 6, 7, 8, 9, 10, 11, 12], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 10, 11, 12, 13, 14, 15, 16], .clashSub [0, 2, 3, 4, 5, 7, 12, 13, 14, 15, 16, 17, 18], .clashSub [0, 2, 3, 4, 6, 11, 12, 13, 14, 15, 16, 17], .clashSub [0, 1, 2, 4, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f y z)) z) (f x y)) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0107

/-!
## dev0108
Law as stored: x = (y*z)*(x*(z*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(z,z,h2) => C(h1,<x,<z,h2>>,x)
Provenance: runs8/clause/rows_clause.json[108] (id dev0108, kind archive)
-/
namespace Cert_dev0108

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 2), (.var 4))], head := ((.var 3), (.node (.var 0) (.node (.var 2) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.opq (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f z (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0108

/-!
## dev0109
Law as stored: x = (y*(x*x))*((y*((z*x)*x))*y)
Program (stored text, orientation law): S(z,x,h1) & S(h1,x,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[109] (id dev0109, kind archive)
-/
namespace Cert_dev0109

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 0))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.opq (.var 2) (.var 0)) (.var 0))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 0)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, true], .br [false, false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f (f z x) x)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0109

/-!
## dev0110
Law as stored: x = (((y*y)*y)*x)*(y*((y*z)*y))
Program (stored text, orientation law): S(<y,y>,y,h1) & S(y,z,h2) & S(y,<h2,y>,h3) => C(<h1,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[110] (id dev0110, kind archive)
-/
namespace Cert_dev0110

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 1), (.node (.var 4) (.var 1)), (.var 5))], head := ((.node (.var 3) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))))
def m0 : MTm := (.free (.opq (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.free (.opq (.var 1) (.var 2)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1)))))]
def I : List Ins := [.split 0 [true], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, true], .split 0 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .split 1 [false], .clashSub [0, 4, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7, 8], .br [false, true], .split 2 [false], .clashSub [0, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 2, 3, 5, 7, 8, 9], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .br [false, true], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8], .clashSub [0, 2, 3, 4, 6, 8, 9, 10], .clashSub [0, 2, 3, 5, 7, 8, 9], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 2, 3, 5, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f y (f (f y z) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0110

/-!
## dev0111
Law as stored: x = (y*(x*x))*((y*(y*(z*y)))*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[111] (id dev0111, kind archive)
-/
namespace Cert_dev0111

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 1)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3], .split 0 [false], .split 2 [false], .clashSub [0, 1, 5, 8, 9, 12], .clashSub [0, 2, 3, 7, 9, 10, 11, 14], .split 2 [false], .split 1 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 11, 16], .split 2 [false], .clashSub [0, 2, 14, 19], .clashSub [0, 2, 4, 16, 21], .clashSub [0, 2, 3, 4, 6, 10, 13, 14, 17], .clashSub [0, 2, 3, 5, 9, 12, 13, 16], .clashSub [0, 2, 4, 5, 6], .br [false, true], .clashSub [0, 1, 2], .split 8 [false], .clashSub [0, 2, 3, 4, 5, 9], .split 2 [false], .clashSub [0, 1, 6, 7, 8, 12], .clashSub [0, 2, 3, 8, 9, 10, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f y (f z y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0111

/-!
## dev0112
Law as stored: x = (y*((z*(z*x))*y))*((x*x)*y)
Program (stored text, orientation law): S(z,x,h1) & S(z,h1,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[112] (id dev0112, kind archive)
-/
namespace Cert_dev0112

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 5)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 2) (.node (.var 2) (.var 0))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.var 2) (.opq (.var 2) (.var 0))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.node (.var 2) (.node (.var 2) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 0 [false], .split 0 [false], .split 1 [false], .split 0 [false], .split 1 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], .split 2 [false], .clashSub [0, 1, 2, 6], .clashSub [1, 2, 3, 4, 8], .clashSub [1, 2, 3, 8, 11], .split 0 [true], .split 0 [true], .clashSub [0, 3, 4, 9, 12], .split 2 [false], .clashSub [0, 1, 2, 4, 8, 12, 13, 14, 15], .clashSub [1, 2, 3, 6, 10], .split 2 [false], .clashSub [0, 1, 2, 7], .clashSub [1, 2, 3, 4, 9], .split 0 [true], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14], .clashSub [1, 2, 3, 10, 13], .split 2 [false], .split 2 [false], .split 2 [false], .clashSub [0, 4, 5, 12, 15], .clashSub [0, 1, 3, 8, 9, 14, 15, 16, 17], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 14, 15], .clashSub [1, 2, 3, 9, 10], .split 0 [false], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16], .clashSub [1, 2, 3, 9, 12], .split 2 [true], .clashSub [0, 2, 3, 9, 12], .split 0 [false], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 15, 16, 17, 18], .clashSub [0, 1, 2, 3, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 17, 18, 19, 20], .clashSub [1, 2, 4, 5, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 2, 3, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22], .clashSub [1, 2, 4, 5, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 17, 18, 19, 20], .clashSub [0, 1, 2, 3, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22], .split 1 [false], .clashSub [0, 1, 2, 8, 9, 19, 20, 21, 22], .clashSub [1, 2, 4, 5, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 8], .clashSub [0, 1, 2, 3, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24], .clashSub [1, 2, 4, 5, 12, 13, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26], .split 0 [false], .split 0 [false], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14], .clashSub [1, 2, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16], .clashSub [1, 2, 3, 9, 12], .split 2 [true], .clashSub [0, 2, 3, 9, 12], .split 0 [false], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 15, 16, 17, 18], .clashSub [0, 1, 2, 3, 6, 7, 9, 10, 12, 13, 14, 17, 18, 19, 20], .split 1 [false], .clashSub [0, 2, 3, 4, 6, 7, 9, 10, 12, 13, 14, 17, 18, 19, 20], .clashSub [0, 1, 3, 4, 5, 11, 12, 14, 15, 16, 20, 21], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 2, 3, 8, 9, 11, 12, 14, 15, 16, 19, 20, 21, 22], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16, 19, 20, 21, 22], .clashSub [0, 1, 3, 4, 5, 13, 14, 16, 17, 18, 22, 23], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 17, 18, 19, 20], .clashSub [0, 1, 2, 3, 8, 9, 11, 12, 14, 15, 16, 19, 20, 21, 22], .split 1 [false], .clashSub [0, 2, 3, 4, 8, 9, 11, 12, 14, 15, 16, 19, 20, 21, 22], .clashSub [0, 1, 3, 4, 5, 13, 14, 16, 17, 18, 22, 23], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 8], .clashSub [0, 1, 2, 3, 10, 11, 13, 14, 16, 17, 18, 21, 22, 23, 24], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 10, 11, 13, 14, 16, 17, 18, 21, 22, 23, 24], .clashSub [0, 1, 3, 4, 5, 15, 16, 18, 19, 20, 24, 25], .split 0 [false], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 16], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 16], .clashSub [1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18], .clashSub [1, 2, 3, 11, 14], .split 2 [true], .clashSub [0, 2, 3, 11, 14], .split 0 [false], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 17, 18, 19, 20], .clashSub [0, 1, 2, 3, 6, 7, 9, 10, 13, 14, 16, 17, 19, 20, 21, 22], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 19, 20, 21, 22], .clashSub [1, 2, 4, 5, 8, 9, 11, 12, 15, 16, 18, 19, 21, 22, 23, 24], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 2, 3, 8, 9, 11, 12, 15, 16, 18, 19, 21, 22, 23, 24], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 12, 15, 16, 18, 19, 21, 22, 23, 24], .clashSub [1, 2, 4, 5, 10, 11, 13, 14, 17, 18, 20, 21, 23, 24, 25, 26], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 19, 20, 21, 22], .clashSub [0, 1, 2, 3, 8, 9, 11, 12, 15, 16, 18, 19, 21, 22, 23, 24], .split 1 [false], .clashSub [0, 1, 2, 8, 9, 21, 22, 23, 24], .clashSub [1, 2, 4, 5, 10, 11, 13, 14, 17, 18, 20, 21, 23, 24, 25, 26], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 8], .clashSub [0, 1, 2, 3, 10, 11, 13, 14, 17, 18, 20, 21, 23, 24, 25, 26], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 10, 11, 13, 14, 17, 18, 20, 21, 23, 24, 25, 26], .clashSub [1, 2, 4, 5, 12, 13, 15, 16, 19, 20, 22, 23, 25, 26, 27, 28]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f z (f z x)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0112

/-!
## dev0114
Law as stored: x = (y*((y*z)*z))*((z*(x*x))*z)
Program (stored text, orientation law): S(y,z,h1) & S(h1,z,h2) => C(<y,h2>,<<z,<x,x>>,z>,x)
Provenance: runs8/clause/rows_clause.json[114] (id dev0114, kind archive)
-/
namespace Cert_dev0114

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.node (.var 1) (.var 4)), (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 2))) (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 2)))
def m1 : MTm := (.free (.free (.var 2) (.free (.var 0) (.var 0))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 1 [false], .clash, .clashSub [1, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 0 [true], .split 0 [true], .clashSub [0, 1, 2, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .clashSub [1, 2, 3, 4, 6, 7, 8], .split 3 [false], .split 2 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 7, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [1, 2, 3, 7, 8, 9], .clashSub [1, 2, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 3 [false], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 6, 7], .clashSub [1, 4, 5, 7, 12, 14], .clashSub [1, 3, 4, 6, 11, 13], .clashSub [1, 2, 3, 10, 11, 12], .clashSub [1, 2, 9, 10, 11], .br [false, false], .clashSub [1, 2, 3, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 0 [true], .split 0 [true], .clashSub [0, 1, 2, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 7, 13], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .clashSub [1, 2, 3, 4, 6, 7, 8], .split 0 [false], .split 0 [false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13], .split 2 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13], .clashSub [1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15], .split 1 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 9, 10, 11, 13], .clashSub [1, 2, 3, 5, 9, 10, 11, 12, 13, 15], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15], .clashSub [1, 2, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 9, 10, 11, 13], .clashSub [1, 2, 3, 6, 9, 10, 11, 12, 13, 15], .split 2 [false], .clashSub [0, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15], .clashSub [1, 2, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17], .split 1 [false], .split 0 [false], .clashSub [0, 1, 9, 10, 11, 12, 13, 15], .clashSub [1, 2, 3, 8, 11, 12, 13, 14, 15, 17], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17], .clashSub [1, 2, 4, 5, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 0 [true], .split 0 [true], .clashSub [0, 1, 2, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 7, 15], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .clashSub [1, 2, 3, 4, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y z) z)) (f (f z (f x x)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0114

/-!
## dev0115
Law as stored: x = (((y*y)*y)*x)*((y*x)*(y*z))
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) & S(h1,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[115] (id dev0115, kind archive)
-/
namespace Cert_dev0115

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.var 2))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.opq (.var 1) (.var 0)) (.opq (.var 1) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.split 0 [false], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .split 0 [false], .split 1 [true], .clash, .split 3 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9], .clashSub [0, 2, 3, 4, 6, 7, 9, 10, 11], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 10], .clashSub [0, 3, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f (f y x) (f y z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0115

/-!
## dev0116
Law as stored: x = y*((x*(y*((z*x)*(z*x))))*y)
Program (stored text, orientation law): S(z,x,h1) & S(z,x,h2) & S(y,<h1,h2>,h3) => C(y,<<x,h3>,y>,x)
Provenance: runs8/clause/rows_clause.json[116] (id dev0116, kind archive)
-/
namespace Cert_dev0116

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 1), (.node (.var 3) (.var 4)), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.var 2) (.var 0))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.free (.opq (.var 2) (.var 0)) (.opq (.var 2) (.var 0))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.var 2) (.var 0))))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .split 5 [false], .clashSub [0, 5, 6], .split 4 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 9, 11], .clashSub [1, 2, 3, 4, 10, 11], .clashSub [0, 1, 2, 4, 5, 6, 8], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 9, 11], .clashSub [0, 1, 2, 4, 5, 6, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y (f (f z x) (f z x)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0116

/-!
## dev0118
Law as stored: x = (((((y*x)*y)*z)*(x*y))*x)*z
Program (stored text, orientation law): S(y,x,h1) & S(x,y,h2) => C(<<<<h1,y>,z>,h2>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[118] (id dev0118, kind archive)
-/
namespace Cert_dev0118

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.node (.node (.var 3) (.var 1)) (.var 2)) (.var 4)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 2)) (.node (.var 0) (.var 1))) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.var 2)) (.opq (.var 0) (.var 1))) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6], .br [false, false], .clash, .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [1, 2, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) y) z) (f x y)) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0118

/-!
## dev0119
Law as stored: x = y*(x*(x*(y*(((z*y)*z)*z))))
Program (stored text, orientation law): S(z,y,h1) & S(h1,z,h2) & S(h2,z,h3) => C(y,<x,<x,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[119] (id dev0119, kind archive)
-/
namespace Cert_dev0119

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.node (.var 2) (.var 1)) (.var 2)) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.opq (.opq (.opq (.var 2) (.var 1)) (.var 2)) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 2)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.var 2)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clash, .clashSub [1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 3, 4, 6, 8, 9], .clashSub [0, 1, 2, 3, 4, 5, 7, 9, 10], .clashSub [0, 1, 2, 4, 9, 10], .clashSub [1, 2, 3, 5, 10, 11], .clashSub [0, 1, 2, 3, 4, 6, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f (f (f z y) z) z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0119

#print axioms Cert_dev0100.model
#print axioms Cert_dev0101.model
#print axioms Cert_dev0102.model
#print axioms Cert_dev0103.model
#print axioms Cert_dev0105.model
#print axioms Cert_dev0106.model
#print axioms Cert_dev0107.model
#print axioms Cert_dev0108.model
#print axioms Cert_dev0109.model
#print axioms Cert_dev0110.model
#print axioms Cert_dev0111.model
#print axioms Cert_dev0112.model
#print axioms Cert_dev0114.model
#print axioms Cert_dev0115.model
#print axioms Cert_dev0116.model
#print axioms Cert_dev0118.model
#print axioms Cert_dev0119.model

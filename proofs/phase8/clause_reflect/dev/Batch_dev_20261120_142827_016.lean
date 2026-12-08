import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142827_016
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0320
Law as stored: x = (y*((((x*z)*(x*z))*y)*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(x,z,h2) => C(<y,<<<h1,h2>,y>,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[320] (id dev0320, kind archive)
-/
namespace Cert_dev0320

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.node (.node (.var 3) (.var 4)) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 2))) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.opq (.var 0) (.var 2)) (.opq (.var 0) (.var 2))) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 3], .br [true, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f x z) (f x z)) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0320

/-!
## dev0321
Law as stored: x = (((y*y)*y)*x)*(y*((z*y)*y))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) & S(y,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[321] (id dev0321, kind archive)
-/
namespace Cert_dev0321

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 1))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.opq (.var 2) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 1)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f y (f (f z y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0321

/-!
## dev0322
Law as stored: x = (y*(((y*z)*x)*y))*((x*x)*y)
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[322] (id dev0322, kind archive)
-/
namespace Cert_dev0322

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 5)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.opq (.var 1) (.var 2)) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 8, 9, 10], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 9, 10, 11], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 9, 10, 11, 12, 13], .clashSub [1, 2, 3, 4, 6, 11, 12, 13, 14, 15], .split 0 [false], .split 0 [true], .clashSub [0, 1, 9, 10, 11, 12, 13], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 12, 13, 14, 15, 16], .clashSub [1, 2, 3, 4, 5, 6, 14, 15, 16, 17, 18], .split 0 [false], .clashSub [0, 2, 3, 11, 12, 13, 14, 15], .clashSub [0, 1, 2, 4, 5, 13, 14, 15, 16, 17], .clashSub [0, 1, 3, 4], .split 3 [false], .clashSub [0, 1, 2, 4, 7, 10], .split 0 [false], .split 1 [false], .split 0 [true], .clashSub [0, 1, 3, 4], .split 2 [false], .clashSub [0, 1, 15, 18], .clashSub [1, 2, 3, 17, 20], .clashSub [1, 2, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16], .clashSub [0, 1, 4, 6, 7, 8, 9, 12, 15], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9, 10, 11, 12, 13], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 11, 12, 13, 14, 15], .clashSub [1, 2, 3, 4, 6, 13, 14, 15, 16, 17], .split 0 [false], .split 0 [true], .clashSub [0, 1, 11, 12, 13, 14, 15], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 14, 15, 16, 17, 18], .clashSub [1, 2, 3, 4, 5, 6, 16, 17, 18, 19, 20], .split 0 [false], .clashSub [0, 2, 3, 13, 14, 15, 16, 17], .clashSub [0, 1, 2, 4, 5, 15, 16, 17, 18, 19], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 11, 12, 13, 14, 15], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 13, 14, 15, 16, 17], .clashSub [1, 2, 3, 4, 6, 15, 16, 17, 18, 19], .split 0 [false], .split 0 [true], .clashSub [0, 1, 13, 14, 15, 16, 17], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 16, 17, 18, 19, 20], .clashSub [1, 2, 3, 4, 5, 6, 18, 19, 20, 21, 22], .split 0 [false], .clashSub [0, 2, 3, 15, 16, 17, 18, 19], .clashSub [0, 1, 2, 4, 5, 17, 18, 19, 20, 21], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 11, 12, 13, 14, 15], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 13, 14, 15, 16, 17], .clashSub [1, 2, 3, 4, 6, 15, 16, 17, 18, 19], .split 0 [false], .split 0 [true], .clashSub [0, 1, 13, 14, 15, 16, 17], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 16, 17, 18, 19, 20], .clashSub [1, 2, 3, 4, 5, 6, 18, 19, 20, 21, 22], .split 0 [false], .clashSub [0, 2, 3, 15, 16, 17, 18, 19], .clashSub [0, 1, 2, 4, 5, 17, 18, 19, 20, 21], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 12, 15], .clashSub [1, 2, 3, 4, 7, 8, 14, 17], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y z) x) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0322

/-!
## dev0323
Law as stored: x = (y*y)*((z*(x*(z*(z*x))))*z)
Program (stored text, orientation law): S(z,x,h1) & S(z,h1,h2) => C(<y,y>,<<z,<x,h2>>,z>,x)
Provenance: runs8/clause/rows_clause.json[323] (id dev0323, kind archive)
-/
namespace Cert_dev0323

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 2) (.node (.var 0) (.var 4))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 0))))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 2) (.free (.var 0) (.opq (.var 2) (.opq (.var 2) (.var 0))))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .br [false, false], .clashSub [0, 5], .clashSub [1, 2, 3, 4, 6], .clashSub [1, 6], .clashSub [0, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [1, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f z (f x (f z (f z x)))) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0323

/-!
## dev0325
Law as stored: x = (y*((x*x)*(y*(x*z))))*(z*z)
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) => C(<y,<<x,x>,h2>>,<z,z>,x)
Provenance: runs8/clause/rows_clause.json[325] (id dev0325, kind archive)
-/
namespace Cert_dev0325

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 4))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.var 0) (.var 2))))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 0) (.var 0)) (.opq (.var 1) (.opq (.var 0) (.var 2)))))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 5], .clashSub [0, 2, 3, 7], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 7], .clashSub [0, 2, 3, 9], .split 0 [false], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 10], .clashSub [0, 2, 3, 5, 9], .split 0 [true], .split 0 [false], .clashSub [0, 2, 4, 6, 10], .clashSub [1, 3, 9, 10, 11, 13, 14, 15], .split 1 [false], .clashSub [0, 1, 9, 10, 11, 15], .clashSub [0, 2, 3, 11, 12, 13, 17], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 10], .clashSub [1, 3, 9, 10, 11, 13, 14, 15], .split 1 [false], .clashSub [0, 1, 9, 10, 11, 15], .clashSub [0, 2, 3, 11, 12, 13, 17], .split 0 [true], .split 0 [false], .clashSub [0, 2, 4, 8, 12], .clashSub [1, 3, 11, 12, 13, 15, 16, 17], .split 1 [false], .clashSub [0, 1, 11, 12, 13, 17], .clashSub [0, 2, 3, 13, 14, 15, 19], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .br [false, false], .split 1 [false], .clashSub [0, 1, 7], .clashSub [0, 2, 3, 9], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 8], .clashSub [0, 2, 3, 10], .split 1 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .split 0 [false], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13], .clashSub [0, 2, 3, 4, 5, 6, 10], .clashSub [0, 2, 3, 5, 9], .split 0 [true], .split 0 [false], .clashSub [0, 2, 4, 6, 10], .clashSub [1, 3, 9, 10, 11, 13, 14, 15, 17], .split 1 [false], .clashSub [0, 1, 9, 10, 11, 17], .clashSub [0, 2, 3, 11, 12, 13, 19], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 10], .clashSub [1, 3, 9, 10, 11, 13, 14, 15, 17], .split 1 [false], .clashSub [0, 1, 9, 10, 11, 17], .clashSub [0, 2, 3, 11, 12, 13, 19], .split 0 [true], .split 0 [false], .clashSub [0, 2, 4, 8, 12], .clashSub [1, 3, 11, 12, 13, 15, 16, 17, 19], .split 1 [false], .clashSub [0, 1, 11, 12, 13, 19], .clashSub [0, 2, 3, 13, 14, 15, 21], .split 1 [false], .clashSub [0, 1, 10], .clashSub [0, 2, 3, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x x) (f y (f x z)))) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0325

/-!
## dev0326
Law as stored: x = ((((y*y)*z)*((z*x)*y))*x)*z
Program (stored text, orientation law): S(y,y,h1) & S(z,x,h2) & S(h2,y,h3) => C(<<<h1,z>,h3>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[326] (id dev0326, kind archive)
-/
namespace Cert_dev0326

def P : Program := [{ prem := [((.var 1), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.node (.node (.var 3) (.var 2)) (.var 5)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.var 2) (.var 0)) (.var 1))) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 1)) (.var 2)) (.opq (.opq (.var 2) (.var 0)) (.var 1))) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, true], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 1, 3, 5, 6, 8, 9], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 7, 8, 9, 10, 11], .clashSub [0, 1, 3, 6, 7, 8, 9, 10], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 10, 12, 13, 14], .clashSub [0, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16], .clashSub [0, 1, 7, 8, 9, 11, 12, 13, 14, 15], .clashSub [0, 1], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13], .clashSub [0, 1, 4, 5, 6, 7, 8, 10], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 6, 7], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 1, 3, 5, 6, 10, 11], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 10, 11], .clashSub [0, 2, 3, 4, 7, 8, 9, 10, 12, 13], .clashSub [0, 1, 3, 6, 7, 8, 9, 11, 12], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 1, 3, 5, 7, 8, 9, 11, 12, 14], .clashSub [0, 2, 3, 5, 7, 9, 11, 12, 13, 14, 16, 17], .clashSub [0, 1], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) z) (f (f z x) y)) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0326

/-!
## dev0327
Law as stored: x = (y*(x*x))*((y*(y*(x*z)))*y)
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[327] (id dev0327, kind archive)
-/
namespace Cert_dev0327

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 1) (.node (.var 0) (.var 2)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 0) (.var 2)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 0) (.var 2))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f y (f x z))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0327

/-!
## dev0328
Law as stored: x = y*(x*(x*(y*((y*z)*(z*y)))))
Program (stored text, orientation law): S(y,z,h1) & S(z,y,h2) => C(y,<x,<x,<y,<h1,h2>>>>,x)
Provenance: runs8/clause/rows_clause.json[328] (id dev0328, kind archive)
-/
namespace Cert_dev0328

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.var 3) (.var 4))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.free (.opq (.var 1) (.var 2)) (.opq (.var 2) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 7], .clashSub [0, 1, 2, 3, 4, 8], .br [false, true], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 8, 10], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f (f y z) (f z y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0328

/-!
## dev0329
Law as stored: x = (y*z)*(x*((z*(z*x))*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(z,x,h2) & S(z,h2,h3) => C(h1,<x,<h3,<z,z>>>,x)
Provenance: runs8/clause/rows_clause.json[329] (id dev0329, kind archive)
-/
namespace Cert_dev0329

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 3), (.node (.var 0) (.node (.var 5) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.node (.var 2) (.node (.var 2) (.var 0))) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 2) (.opq (.var 2) (.var 0))) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [1, 2, 4, 5, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .split 1 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 3, 4, 6, 8, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 10, 11], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 12, 13], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .split 1 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 3, 4, 6, 8, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .split 0 [false], .split 5 [false], .clashSub [0, 1, 2, 3, 4, 5, 10, 11], .clashSub [1, 2, 3, 4, 5, 6, 7, 12, 13], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [1, 2, 4, 5, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .split 1 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 3, 4, 6, 8, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 10, 11], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 12, 13], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .split 1 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 3, 4, 6, 8, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .split 0 [false], .split 5 [false], .clashSub [0, 1, 2, 3, 4, 5, 10, 11], .clashSub [1, 2, 3, 4, 5, 6, 7, 12, 13], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f (f z (f z x)) (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0329

/-!
## dev0330
Law as stored: x = (((y*y)*y)*x)*(y*z)
Program (stored text, orientation law): S(y,y,h1) & S(y,z,h2) => C(<<h1,y>,x>,h2,x)
Provenance: runs8/clause/rows_clause.json[330] (id dev0330, kind archive)
-/
namespace Cert_dev0330

def P : Program := [{ prem := [((.var 1), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.var 3) (.var 1)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, true], .split 1 [false], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .br [false, false], .split 1 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0330

/-!
## dev0331
Law as stored: x = y*(x*(x*(y*(z*((x*z)*y)))))
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) & S(z,h2,h3) => C(y,<x,<x,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[331] (id dev0331, kind archive)
-/
namespace Cert_dev0331

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.node (.node (.var 0) (.var 2)) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.opq (.var 2) (.opq (.opq (.var 0) (.var 2)) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.node (.var 0) (.var 2)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [1, 2, 3, 4], .clash, .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 10], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 12], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 6, 7, 8], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 8, 9, 10], .br [false, false], .br [false, false], .clashSub [1, 2, 3, 4, 6], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 11], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 13], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 5, 6, 7, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clash, .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 5, 6, 7, 9, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f z (f (f x z) y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0331

/-!
## dev0332
Law as stored: x = (y*((z*x)*x))*(x*(z*(z*z)))
Program (stored text, orientation law): S(z,x,h1) & S(y,<h1,x>,h2) & S(z,z,h3) => C(h2,<x,<z,h3>>,x)
Provenance: runs8/clause/rows_clause.json[332] (id dev0332, kind archive)
-/
namespace Cert_dev0332

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.node (.var 3) (.var 0)), (.var 4)), ((.var 2), (.var 2), (.var 5))], head := ((.var 4), (.node (.var 0) (.node (.var 2) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 0))) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.free (.opq (.var 2) (.var 0)) (.var 0)))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.opq (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 0))))), (.var (.opq (.node (.var 2) (.var 2))))]
def I : List Ins := [.br [false, false], .split 0 [false], .split 0 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 7, 8], .br [false, false], .br [false, true], .split 1 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 7, 8], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [true], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 3 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 9, 11, 12], .clashSub [1, 2, 4, 5, 7, 8], .br [false, true], .split 1 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 7, 8], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [true], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 3 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 9, 11, 12], .clashSub [1, 2, 4, 5, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 4, 5, 6, 7, 8, 10], .br [false, true], .br [false, true], .split 1 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 7, 8], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [true], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 3 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 9, 11, 12], .clashSub [1, 2, 4, 5, 7, 8], .split 0 [false], .split 0 [false], .split 0 [true], .split 2 [false], .clashSub [0, 1, 6, 7, 10], .clashSub [1, 2, 3, 8, 9, 12], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 6, 7, 8, 13, 14, 17], .clashSub [1, 2, 3, 4, 8, 9, 10, 15, 16, 19], .clashSub [1, 2, 3, 5, 6, 7, 8], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [true], .split 2 [false], .clashSub [0, 1, 8, 9, 12], .clashSub [1, 2, 3, 10, 11, 14], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 6, 7, 8, 15, 16, 19], .clashSub [1, 2, 3, 4, 8, 9, 10, 17, 18, 21], .clashSub [1, 2, 3, 5, 6, 7, 8], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .split 0 [true], .split 2 [false], .clashSub [0, 1, 8, 9, 12], .clashSub [1, 2, 3, 10, 11, 14], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 6, 7, 8, 15, 16, 19], .clashSub [1, 2, 3, 4, 8, 9, 10, 17, 18, 21], .clashSub [1, 2, 3, 5, 6, 7, 8], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [true], .split 2 [false], .clashSub [0, 1, 10, 11, 14], .clashSub [1, 2, 3, 12, 13, 16], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 6, 7, 8, 17, 18, 21], .clashSub [1, 2, 3, 4, 8, 9, 10, 19, 20, 23], .clashSub [1, 2, 3, 5, 6, 7, 8], .clashSub [1, 2, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f z x) x)) (f x (f z (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0332

/-!
## dev0333
Law as stored: x = (y*((y*(x*z))*y))*((x*x)*y)
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[333] (id dev0333, kind archive)
-/
namespace Cert_dev0333

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 5)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.var 1) (.opq (.var 0) (.var 2))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 7, 8], .clashSub [1, 2, 3, 9, 10], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 9, 10], .clashSub [1, 2, 3, 11, 12], .clashSub [0, 1, 2, 5, 6, 7, 9, 10], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f x z)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0333

/-!
## dev0334
Law as stored: x = y*(x*((z*x)*(y*((y*z)*z))))
Program (stored text, orientation law): S(z,x,h1) & S(y,z,h2) & S(h2,z,h3) => C(y,<x,<h1,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[334] (id dev0334, kind archive)
-/
namespace Cert_dev0334

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 3) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 2) (.var 0)) (.free (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 3, 4, 6, 7, 8, 12], .clashSub [1, 2, 3], .br [false, false], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 7, 8, 9], .clashSub [1, 2, 4, 5, 6, 9, 10, 11], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 5, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 9, 10, 11], .clashSub [1, 2, 4, 5, 6, 11, 12, 13], .br [false, false], .br [false, true], .split 0 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10, 11], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3], .br [false, false], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 10], .clashSub [1, 2, 3, 4, 7, 8, 9, 12], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6, 7, 8, 10], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 4, 7, 8, 9, 11, 12], .clashSub [0, 1, 2, 3, 4, 5, 7, 9, 10], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13], .clashSub [1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14], .clashSub [0, 1, 2, 3, 4, 6, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f z x) (f y (f (f y z) z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0334

/-!
## dev0335
Law as stored: x = (y*(((z*z)*(y*(x*y)))*x))*y
Program (stored text, orientation law): S(z,z,h1) & S(x,y,h2) & S(y,h2,h3) => C(<y,<<h1,h3>,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[335] (id dev0335, kind archive)
-/
namespace Cert_dev0335

def P : Program := [{ prem := [((.var 2), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 5)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 2)) (.node (.var 1) (.node (.var 0) (.var 1)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 2) (.var 2)) (.opq (.var 1) (.opq (.var 0) (.var 1)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, true], .br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 1, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 8, 9, 10, 11], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .split 1 [false], .clashSub [0, 2, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 9], .split 1 [false], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 6, 7], .split 1 [false], .split 1 [false], .clashSub [0, 2, 10], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 11], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 10, 11, 12], .clashSub [0, 1, 2, 8, 9], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z z) (f y (f x y))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0335

/-!
## dev0336
Law as stored: x = (y*(z*y))*((x*((y*x)*y))*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) & S(h2,y,h3) => C(<y,h1>,<<x,h3>,y>,x)
Provenance: runs8/clause/rows_clause.json[336] (id dev0336, kind archive)
-/
namespace Cert_dev0336

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 3)), (.node (.node (.var 0) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.var 0) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 1) (.var 0)) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .br [false, true], .split 2 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 5, 6, 7, 9], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 6, 8], .split 1 [false], .split 1 [false], .clashSub [0, 3, 5, 6, 10, 12], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 6, 7, 11, 13], .clashSub [0, 1, 3], .split 2 [false], .split 2 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 10, 12], .split 2 [false], .clashSub [0, 2, 4, 7, 8, 13, 15], .clashSub [1, 2, 4, 5, 6, 9, 10, 11, 15, 17], .split 0 [true], .clashSub [0, 1, 2, 7, 8, 12, 14], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 6, 7, 10, 11, 16, 18], .clashSub [1, 2, 5, 8, 9, 12, 13, 18, 20], .clashSub [0, 1, 4, 5, 6, 7, 8, 12, 13, 17, 19], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 8, 10], .split 1 [false], .split 1 [false], .clashSub [0, 3, 5, 6, 12, 14], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 6, 7, 13, 15], .clashSub [0, 1, 3], .split 2 [false], .split 2 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 12, 14], .split 2 [false], .clashSub [0, 2, 4, 7, 8, 15, 17], .clashSub [1, 2, 4, 5, 6, 9, 10, 11, 17, 19], .split 0 [true], .clashSub [0, 1, 2, 7, 8, 14, 16], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 6, 7, 10, 11, 18, 20], .clashSub [1, 2, 5, 8, 9, 12, 13, 20, 22], .clashSub [0, 1, 4, 5, 6, 7, 8, 12, 13, 19, 21], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 7, 8, 10, 11, 12, 13], .clashSub [0, 1, 2, 4], .br [false, true], .br [false, true], .split 2 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3], .split 0 [true], .split 4 [false], .clashSub [0, 1, 3, 8], .split 3 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 6, 8, 13], .split 0 [false], .split 0 [false], .split 0 [false], .split 3 [false], .split 3 [false], .clashSub [0, 1, 2, 6, 9, 14], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 7, 8, 10, 15], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 5, 6, 10, 13, 18], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 6, 12, 15, 20], .clashSub [0, 1, 2, 4, 5, 9, 10, 14, 15, 17, 22], .clashSub [0, 1, 3], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 7, 8, 12, 15, 20], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 8, 14, 17, 22], .clashSub [0, 1, 2, 4, 5, 11, 12, 16, 17, 19, 24], .split 1 [false], .split 1 [false], .clashSub [0, 1, 9, 10, 14, 17, 22], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 10, 16, 19, 24], .clashSub [0, 1, 2, 4, 5, 13, 14, 18, 19, 21, 26], .split 4 [false], .clashSub [0, 1, 2, 5, 6, 9, 10, 12, 17], .split 3 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 9, 10, 14, 15, 17, 22], .split 0 [false], .split 0 [false], .split 3 [false], .split 3 [false], .clashSub [0, 1, 2, 8, 11, 16], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 9, 10, 12, 17], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 5, 6, 12, 15, 20], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 6, 14, 17, 22], .clashSub [0, 1, 2, 4, 5, 9, 10, 16, 17, 19, 24], .clashSub [0, 1, 3], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 7, 8, 14, 17, 22], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 8, 16, 19, 24], .clashSub [0, 1, 2, 4, 5, 11, 12, 18, 19, 21, 26], .split 1 [false], .split 1 [false], .clashSub [0, 1, 9, 10, 16, 19, 24], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 10, 18, 21, 26], .clashSub [0, 1, 2, 4, 5, 13, 14, 20, 21, 23, 28], .split 4 [false], .clashSub [0, 1, 2, 5, 6, 11, 12, 14, 19], .split 3 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 9, 10, 16, 17, 19, 24]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z y)) (f (f x (f (f y x) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0336

/-!
## dev0337
Law as stored: x = (y*z)*(x*(x*((y*z)*(z*z))))
Program (stored text, orientation law): S(y,z,h1) & S(y,z,h2) & S(h2,<z,z>,h3) => C(h1,<x,<x,h3>>,x)
Provenance: runs8/clause/rows_clause.json[337] (id dev0337, kind archive)
-/
namespace Cert_dev0337

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 4), (.node (.var 2) (.var 2)), (.var 5))], head := ((.var 3), (.node (.var 0) (.node (.var 0) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.opq (.opq (.var 1) (.var 2)) (.free (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 2 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [1], .br [false, true], .clashSub [1, 2, 3, 5], .split 2 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10], .clashSub [1], .clashSub [2, 3], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .split 2 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [1], .br [false, true], .clashSub [1, 2, 3, 7, 9], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 11], .clashSub [1], .clashSub [2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f x (f (f y z) (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0337

/-!
## dev0338
Law as stored: x = (y*(x*x))*(((y*z)*(y*w))*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,w,h2) => C(<y,<x,x>>,<<h1,h2>,y>,x)
Provenance: runs8/clause/rows_clause.json[338] (id dev0338, kind archive)
-/
namespace Cert_dev0338

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 3), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.node (.var 4) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 3))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.opq (.var 1) (.var 3))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 6], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f (f y z) (f y w)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0338

/-!
## dev0339
Law as stored: x = (y*(x*x))*((y*(z*(w*u)))*y)
Program (stored text, orientation law): S(w,u,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[339] (id dev0339, kind archive)
-/
namespace Cert_dev0339

def P : Program := [{ prem := [((.var 3), (.var 4), (.var 5)), ((.var 2), (.var 5), (.var 6)), ((.var 1), (.var 6), (.var 7))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 7) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 4)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 2) (.opq (.var 3) (.var 4)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.law 4)), (.var (.opq (.node (.var 3) (.var 4)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 4))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 4))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w u : M, x = f (f y (f x x)) (f (f y (f z (f w u))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w u =>
    law_holds cert (fun i => [x, y, z, w, u].getD i x)⟩

end Cert_dev0339

#print axioms Cert_dev0320.model
#print axioms Cert_dev0321.model
#print axioms Cert_dev0322.model
#print axioms Cert_dev0323.model
#print axioms Cert_dev0325.model
#print axioms Cert_dev0326.model
#print axioms Cert_dev0327.model
#print axioms Cert_dev0328.model
#print axioms Cert_dev0329.model
#print axioms Cert_dev0330.model
#print axioms Cert_dev0331.model
#print axioms Cert_dev0332.model
#print axioms Cert_dev0333.model
#print axioms Cert_dev0334.model
#print axioms Cert_dev0335.model
#print axioms Cert_dev0336.model
#print axioms Cert_dev0337.model
#print axioms Cert_dev0338.model
#print axioms Cert_dev0339.model

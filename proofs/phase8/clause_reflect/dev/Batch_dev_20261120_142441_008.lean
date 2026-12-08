import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142441_008
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0160
Law as stored: x = ((((y*y)*((z*y)*z))*x)*x)*z
Program (stored text, orientation law): S(z,y,h1) & S(<y,y>,<h1,z>,h2) => C(<<h2,x>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[160] (id dev0160, kind archive)
-/
namespace Cert_dev0160

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.node (.var 1) (.var 1)), (.node (.var 3) (.var 2)), (.var 4))], head := ((.node (.node (.var 4) (.var 0)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.var 1)) (.var 2))) (.var 0)) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.opq (.free (.var 1) (.var 1)) (.free (.opq (.var 2) (.var 1)) (.var 2))) (.var 0)) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.var 1)) (.var 2)))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0], .br [false, true], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clash, .clashSub [0], .clashSub [1, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0], .br [false, true], .split 3 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 10], .clashSub [0], .clashSub [0, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f (f z y) z)) x) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0160

/-!
## dev0162
Law as stored: x = (y*((z*(y*x))*y))*((x*x)*y)
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[162] (id dev0162, kind archive)
-/
namespace Cert_dev0162

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 5)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.var 2) (.opq (.var 1) (.var 0))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 9, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f z (f y x)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0162

/-!
## dev0163
Law as stored: x = (y*((((x*y)*y)*x)*y))*(z*z)
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) => C(<y,<<h2,x>,y>>,<z,z>,x)
Provenance: runs8/clause/rows_clause.json[163] (id dev0163, kind archive)
-/
namespace Cert_dev0163

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 4) (.var 0)) (.var 1))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.var 0)) (.var 1))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.opq (.var 0) (.var 1)) (.var 1)) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8, 9], .br [false, false], .clashSub [1, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f x y) y) x) y)) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0163

/-!
## dev0164
Law as stored: x = (y*((((x*z)*(x*z))*y)*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(x,z,h2) & S(h1,h2,h3) => C(<y,<<h3,y>,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[164] (id dev0164, kind archive)
-/
namespace Cert_dev0164

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 5) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 2))) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.opq (.var 0) (.var 2)) (.opq (.var 0) (.var 2))) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [1, 2], .clashSub [0, 1, 3], .br [true, false], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2, 3], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f x z) (f x z)) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0164

/-!
## dev0165
Law as stored: x = y*(x*(x*((y*(z*y))*(z*z))))
Program (stored text, orientation law): S(z,y,h1) & S(z,z,h2) & S(x,<<y,h1>,h2>,h3) => C(y,<x,h3>,x)
Provenance: runs8/clause/rows_clause.json[165] (id dev0165, kind archive)
-/
namespace Cert_dev0165

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 2), (.var 4)), ((.var 0), (.node (.node (.var 1) (.var 3)) (.var 4)), (.var 5))], head := ((.var 1), (.node (.var 0) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.opq (.var 0) (.free (.free (.var 1) (.opq (.var 2) (.var 1))) (.opq (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.var 2) (.var 2))))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .br [false, true], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 3, 4, 5, 6, 7], .br [false, true], .split 2 [false], .clash, .split 0 [true], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10], .split 2 [true], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13], .split 3 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20], .clashSub [1, 2, 3, 6, 8], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8, 9, 11, 14, 15, 17, 18, 19, 21, 22], .clashSub [1, 2, 4, 5, 8, 9, 10, 11, 13, 16, 17, 19, 20, 21, 23, 24], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 9, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22], .clashSub [1, 2, 3, 8, 10], .split 0 [false], .clashSub [0, 2, 3, 8, 9, 10, 11, 13, 16, 17, 19, 20, 21, 23, 24], .clashSub [1, 2, 4, 5, 10, 11, 12, 13, 15, 18, 19, 21, 22, 23, 25, 26], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 9, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22], .clashSub [1, 2, 3, 8, 10], .split 0 [false], .clashSub [0, 2, 3, 8, 9, 10, 11, 13, 16, 17, 19, 20, 21, 23, 24], .clashSub [1, 2, 4, 5, 10, 11, 12, 13, 15, 18, 19, 21, 22, 23, 25, 26], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9, 10, 11, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24], .clashSub [1, 2, 3, 10, 12], .split 0 [false], .clashSub [0, 2, 3, 10, 11, 12, 13, 15, 18, 19, 21, 22, 23, 25, 26], .clashSub [1, 2, 4, 5, 12, 13, 14, 15, 17, 20, 21, 23, 24, 25, 27, 28], .clashSub [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18], .split 2 [false], .clashSub [0, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8], .clashSub [1, 2, 4, 5, 8, 9, 10], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .br [false, true], .split 2 [false], .clashSub [0, 2, 3], .split 4 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 11, 12], .br [false, true], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 6, 7, 8, 9], .split 3 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13], .clashSub [1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15], .split 1 [false], .split 3 [false], .clashSub [0, 1, 5, 6, 7, 8, 9, 10, 12, 13], .clashSub [1, 2, 3, 7, 8, 9, 10, 11, 12, 14, 15], .split 3 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 15], .clashSub [1, 2, 4, 5, 7, 8, 10, 11, 12, 13, 14, 16, 17], .split 0 [false], .split 1 [false], .split 3 [false], .clashSub [0, 1, 5, 6, 7, 8, 10, 11], .clashSub [1, 2, 3, 7, 8, 9, 10, 12, 13], .clashSub [1, 2, 3, 6, 7, 8], .split 1 [false], .split 3 [false], .clashSub [0, 1, 7, 8, 9, 10, 12, 13], .clashSub [1, 2, 3, 9, 10, 11, 12, 14, 15], .clashSub [1, 2, 4, 5, 8, 9, 10], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f (f y (f z y)) (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0165

/-!
## dev0166
Law as stored: x = y*(x*(((x*z)*y)*(y*(z*z))))
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) => C(y,<x,<h2,<y,<z,z>>>>,x)
Provenance: runs8/clause/rows_clause.json[166] (id dev0166, kind archive)
-/
namespace Cert_dev0166

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 4) (.node (.var 1) (.node (.var 2) (.var 2))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 0) (.var 2)) (.var 1)) (.node (.var 1) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.opq (.var 0) (.var 2)) (.var 1)) (.free (.var 1) (.free (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 1, 4, 5], .clash, .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 7, 8, 9], .clashSub [0, 1], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .clashSub [1, 2, 5, 6, 7], .clashSub [0, 1, 4, 5, 6, 8, 9, 10], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7, 8, 9], .clashSub [1, 2, 4, 5, 6, 7, 9, 10, 11], .br [false, false], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 10], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 1, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 11], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f (f x z) y) (f y (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0166

/-!
## dev0167
Law as stored: x = ((((y*(y*z))*z)*x)*(x*y))*z
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(x,y,h3) => C(<<<h2,z>,x>,h3>,z,x)
Provenance: runs8/clause/rows_clause.json[167] (id dev0167, kind archive)
-/
namespace Cert_dev0167

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 2)) (.var 0)) (.var 5)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 2)) (.var 0)) (.node (.var 0) (.var 1))) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 2)) (.var 0)) (.opq (.var 0) (.var 1)))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .split 2 [true], .clashSub [0, 1, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 8, 9, 10], .br [false, false], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 11], .clashSub [1, 2, 3], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8], .split 3 [false], .clashSub [0, 1, 3, 7, 9, 10, 11], .clashSub [0, 2, 3, 5, 9, 11, 12, 13], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7, 8, 10, 11], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 11, 12], .split 0 [false], .clashSub [0, 1, 3, 7, 9, 10, 12, 13], .clashSub [0, 1, 3, 5, 9, 11, 12, 13, 14], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7, 10, 11], .clashSub [0, 2, 3, 6, 7, 8, 9, 12, 13], .clash, .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7, 12, 13], .clashSub [0, 2, 3, 6, 7, 8, 9, 14, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f y z)) z) x) (f x y)) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0167

/-!
## dev0168
Law as stored: x = ((y*x)*(y*(((z*y)*z)*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) & S(h2,z,h3) => C(<h1,<y,<h3,x>>>,y,x)
Provenance: runs8/clause/rows_clause.json[168] (id dev0168, kind archive)
-/
namespace Cert_dev0168

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.node (.var 3) (.node (.var 1) (.node (.var 5) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.node (.node (.node (.var 2) (.var 1)) (.var 2)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 0)) (.free (.var 1) (.free (.opq (.opq (.var 2) (.var 1)) (.var 2)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, true], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 6, 7, 8, 10, 12, 14], .clashSub [0, 2, 3, 6, 8, 9, 10, 12, 14, 16], .split 0 [false], .clashSub [0, 1, 2, 6, 8, 9, 10, 12, 14, 16], .clashSub [0, 1, 3, 5], .clashSub [0, 2, 3, 4, 6, 10, 12, 14], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 8, 9, 10, 12, 14, 16], .clashSub [0, 2, 3, 8, 10, 11, 12, 14, 16, 18], .split 0 [false], .clashSub [0, 1, 2, 8, 10, 11, 12, 14, 16, 18], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 8], .clashSub [1, 2, 3, 4], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, true], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .split 2 [false], .clashSub [0, 4, 5, 6, 8, 9, 11, 12], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 11, 13, 14], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 8, 9], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y x) (f y (f (f (f z y) z) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0168

/-!
## dev0169
Law as stored: x = (((y*y)*y)*x)*(y*(z*(z*w)))
Program (stored text, orientation law): S(z,w,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[169] (id dev0169, kind archive)
-/
namespace Cert_dev0169

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 2) (.node (.var 2) (.var 3)))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.var 2) (.opq (.var 2) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 2) (.node (.var 2) (.var 3))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 2) (.var 3))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) y) x) (f y (f z (f z w))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0169

/-!
## dev0170
Law as stored: x = (y*z)*(x*(x*(y*(z*(x*z)))))
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) => C(h1,<x,<x,<y,<z,h2>>>>,x)
Provenance: runs8/clause/rows_clause.json[170] (id dev0170, kind archive)
-/
namespace Cert_dev0170

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 3), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.var 4))))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 2)))))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.free (.var 2) (.opq (.var 0) (.var 2))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3, 4, 7, 8, 9], .split 1 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 5], .split 1 [true], .clashSub [0, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 10], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 12], .split 0 [true], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10, 11], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 11, 13], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3, 4, 7, 8, 9], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 5], .split 4 [false], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [1, 2, 4, 5, 6, 11, 12], .split 0 [true], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10, 11], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 11, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f x (f y (f z (f x z))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0170

/-!
## dev0172
Law as stored: x = (((y*y)*y)*x)*(y*z)
Program (stored text, orientation law): S(y,z,h1) => C(<<<y,y>,y>,x>,h1,x)
Provenance: runs8/clause/rows_clause.json[172] (id dev0172, kind archive)
-/
namespace Cert_dev0172

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 3), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [0, 2, 3, 4], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0172

/-!
## dev0173
Law as stored: x = (((((y*z)*z)*y)*x)*(z*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,z,h2) & S(z,x,h3) => C(<<<h2,y>,x>,h3>,y,x)
Provenance: runs8/clause/rows_clause.json[173] (id dev0173, kind archive)
-/
namespace Cert_dev0173

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 2), (.var 0), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 0)) (.var 5)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.var 1)) (.var 0)) (.node (.var 2) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 2)) (.var 2)) (.var 1)) (.var 0)) (.opq (.var 2) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 2, 3, 5, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 11], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9], .clashSub [0, 2, 3, 4, 6, 7, 9, 10, 11], .clashSub [0, 1, 3, 4, 6, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3, 5], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 7], .split 0 [false], .split 0 [false], .clashSub [0, 2, 4, 5, 7, 8, 9, 11], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 11, 13], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 12], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 5, 8, 9, 10, 11, 13], .clashSub [0, 1, 3, 4, 5, 7, 10, 11, 12, 13, 15], .clashSub [0, 1, 3, 4, 6, 9, 10, 11, 12, 14], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7, 9, 10, 11], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 5, 10, 11, 12, 13, 15], .clashSub [0, 1, 3, 4, 5, 7, 12, 13, 14, 15, 17], .clashSub [0, 1, 3, 4, 6, 11, 12, 13, 14, 16], .br [false, false], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 2, 3, 5, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 6, 7, 9, 10, 11, 12], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 5, 7, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 11, 12], .clashSub [0, 2, 3, 4, 6, 7, 9, 10, 11, 13, 14], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 10, 11], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 12, 13], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 5, 8, 9, 10, 11, 13, 14], .clashSub [0, 1, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16], .clashSub [0, 1, 3, 4, 6, 9, 10, 11, 12, 14, 15], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7, 12, 13], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 5, 10, 11, 12, 13, 15, 16], .clashSub [0, 1, 3, 4, 5, 7, 12, 13, 14, 15, 17, 18], .clashSub [0, 1, 3, 4, 6, 11, 12, 13, 14, 16, 17]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y z) z) y) x) (f z x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0173

/-!
## dev0174
Law as stored: x = (y*(z*y))*(((x*(z*x))*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(z,x,h2) & S(x,h2,h3) => C(<y,h1>,<<h3,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[174] (id dev0174, kind archive)
-/
namespace Cert_dev0174

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.var 1) (.var 3)), (.node (.node (.var 5) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.free (.opq (.var 0) (.opq (.var 2) (.var 0))) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 5, 6, 9, 10], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z y)) (f (f (f x (f z x)) x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0174

/-!
## dev0176
Law as stored: x = y*(x*((z*(x*y))*(y*(z*z))))
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) & S(z,z,h3) => C(y,<x,<h2,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[176] (id dev0176, kind archive)
-/
namespace Cert_dev0176

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 2), (.var 2), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 4) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.node (.var 1) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 2) (.opq (.var 0) (.var 1))) (.free (.var 1) (.opq (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.var 2) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 5, 6, 7, 9, 10], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [1, 2], .br [false, true], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 11], .clashSub [0, 1, 4, 5, 6, 8, 9, 10], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 9, 11, 12, 13], .clashSub [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14, 15], .clashSub [0, 1, 6, 7, 8, 9, 10, 12, 13, 14], .clashSub [0, 1], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 1, 3, 4, 5, 8, 10, 11], .clashSub [1, 2], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 9, 10], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [1, 2], .br [false, true], .clashSub [0, 1, 2, 4, 5, 6, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 11], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 11, 13], .clashSub [0, 1, 4, 5, 6, 8, 9, 10, 12], .split 2 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 12], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8, 10, 12, 13, 15], .clashSub [1, 2, 4, 5, 8, 9, 10, 11, 13, 14, 15, 17], .clashSub [0, 1], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f z (f x y)) (f y (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0176

/-!
## dev0177
Law as stored: x = (((((y*z)*(z*y))*y)*x)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(z,y,h2) & S(<<h1,h2>,y>,x,h3) => C(<h3,x>,y,x)
Provenance: runs8/clause/rows_clause.json[177] (id dev0177, kind archive)
-/
namespace Cert_dev0177

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.node (.node (.var 3) (.var 4)) (.var 1)), (.var 0), (.var 5))], head := ((.node (.var 5) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 1))) (.var 1)) (.var 0)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.opq (.free (.free (.opq (.var 1) (.var 2)) (.opq (.var 2) (.var 1))) (.var 1)) (.var 0)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 1))) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 7], .br [false, true], .split 2 [true], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 8, 9, 10], .clashSub [0, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14], .clashSub [0, 2, 3, 7, 8, 10, 11, 12], .split 1 [false], .clashSub [0, 1, 3, 7, 8, 10, 11, 12], .clashSub [0, 2, 3, 5, 9, 10, 11, 12, 13, 14, 15, 16, 18], .split 2 [true], .clashSub [0, 2, 4, 5, 6], .split 0 [false], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 4], .split 0 [true], .clashSub [0, 1, 3, 4, 7, 8, 9, 11, 13, 14, 16], .split 2 [false], .clashSub [0, 1, 10, 12, 14, 16, 17, 18, 19], .clashSub [0, 2, 3, 4, 6, 8, 9, 12], .split 0 [false], .clashSub [0, 1, 3, 6, 7, 8, 10, 12, 13, 15], .clashSub [0, 2, 3, 5, 8, 9, 10, 12, 14, 15, 16], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 4, 5, 6, 8, 10, 12, 13, 14, 15], .split 2 [false], .clashSub [0, 1, 9, 11, 13, 15, 16, 17, 18], .split 2 [false], .clashSub [0, 7, 12], .clashSub [0, 2, 3, 5, 6, 7, 9, 14], .split 0 [false], .clashSub [0, 1, 3, 8, 9, 10, 12, 14, 15, 17], .clashSub [0, 2, 3, 5, 10, 11, 12, 14, 16, 17, 18], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 3, 5, 6, 7, 8, 10, 12, 13, 15], .split 2 [false], .clashSub [0, 1, 9, 11, 13, 15, 16, 17, 18], .split 2 [false], .clashSub [0, 7, 12], .clashSub [0, 2, 3, 5, 6, 7, 9, 14], .split 0 [false], .clashSub [0, 1, 3, 8, 9, 10, 12, 14, 15, 17], .clashSub [0, 2, 3, 5, 10, 11, 12, 14, 16, 17, 18], .split 0 [false], .split 0 [true], .clashSub [0, 1, 5, 7, 8, 9, 10, 12, 14, 15, 17], .split 2 [false], .clashSub [0, 1, 11, 13, 15, 17, 18, 19, 20], .split 2 [false], .clashSub [0, 7, 14], .clashSub [0, 2, 3, 5, 6, 7, 9, 16], .split 0 [false], .clashSub [0, 1, 3, 10, 11, 12, 14, 16, 17, 19], .clashSub [0, 2, 3, 5, 12, 13, 14, 16, 18, 19, 20], .split 0 [false], .split 0 [false], .split 0 [true], .split 2 [false], .clashSub [0, 1, 4, 7, 8, 9], .clashSub [0, 2, 3, 6, 9, 10, 11], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 13], .split 0 [true], .split 2 [false], .clashSub [0, 1, 6, 9, 10, 11], .clashSub [0, 2, 3, 8, 11, 12, 13], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 5, 7, 8], .split 3 [false], .clashSub [0, 1, 3, 5, 6, 8, 10, 11, 12, 15, 17], .clashSub [0, 2, 3, 5, 7, 8, 9, 13, 14, 17, 18, 19], .split 1 [false], .clashSub [0, 1, 3, 4, 7, 9, 10], .split 3 [false], .clashSub [0, 1, 3, 7, 8, 10, 12, 13, 14, 17, 19], .clashSub [0, 2, 3, 5, 9, 10, 11, 15, 16, 19, 20, 21], .split 0 [false], .split 0 [true], .split 2 [false], .clashSub [0, 1, 6, 9, 10, 11], .clashSub [0, 2, 3, 8, 11, 12, 13], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 4, 6, 10, 11, 12, 13, 15], .split 0 [true], .split 2 [false], .clashSub [0, 1, 8, 11, 12, 13], .clashSub [0, 2, 3, 10, 13, 14, 15], .split 2 [false], .clashSub [0, 1, 2, 7, 9, 10, 11, 12, 13, 15], .split 4 [false], .clashSub [0, 1, 3, 4, 5, 10, 12, 13, 14, 15, 16, 18], .clashSub [0, 2, 3, 5, 6, 7, 8, 12, 14, 15, 18, 19, 20], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 2, 3, 4, 5, 9], .br [false, true], .split 0 [false], .split 1 [true], .clashSub [0, 1, 2, 3, 4, 5, 6, 10], .split 2 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .split 1 [true], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 12], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 17], .split 0 [true], .split 1 [true], .clashSub [0, 1, 3, 5, 6, 7, 8, 10], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 11, 12, 16], .clashSub [0, 2, 3, 4, 5, 6, 8, 10, 11, 15], .split 4 [true], .clashSub [0, 1, 3, 5, 7, 8, 9, 10, 12], .split 5 [false], .clashSub [0, 1, 3, 4, 8, 10, 11, 12, 13, 15], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 7], .clashSub [0, 2, 3, 6, 8, 9, 12, 13], .split 2 [false], .clashSub [0, 1, 3, 9, 10, 11, 16, 18, 19, 23], .split 4 [false], .clashSub [0, 1, 3, 4, 6, 9, 11, 12, 13, 14, 15, 16, 19, 21, 22, 24, 25, 26], .clashSub [0, 2, 3, 5, 6, 8, 11, 13, 14, 15, 16, 17, 18, 21, 23, 24, 26, 27, 28], .split 0 [false], .split 2 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 8, 10, 11, 14, 15], .split 2 [false], .clashSub [0, 1, 3, 11, 12, 13, 18, 20, 21, 25], .split 4 [false], .clashSub [0, 1, 3, 4, 6, 11, 13, 14, 15, 16, 17, 18, 21, 23, 24, 26, 27, 28], .clashSub [0, 2, 3, 5, 6, 8, 13, 15, 16, 17, 18, 19, 20, 23, 25, 26, 28, 29, 30], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 8, 10, 11, 14, 15], .split 2 [false], .clashSub [0, 1, 3, 11, 12, 13, 18, 20, 21, 25], .split 4 [false], .clashSub [0, 1, 3, 4, 6, 11, 13, 14, 15, 16, 17, 18, 21, 23, 24, 26, 27, 28], .clashSub [0, 2, 3, 5, 6, 8, 13, 15, 16, 17, 18, 19, 20, 23, 25, 26, 28, 29, 30], .split 0 [false], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 10, 12, 13, 16, 17], .split 2 [false], .clashSub [0, 1, 3, 13, 14, 15, 20, 22, 23, 27], .split 4 [false], .clashSub [0, 1, 3, 4, 6, 13, 15, 16, 17, 18, 19, 20, 23, 25, 26, 28, 29, 30], .clashSub [0, 2, 3, 5, 6, 8, 15, 17, 18, 19, 20, 21, 22, 25, 27, 28, 30, 31, 32], .br [false, true], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 7, 8], .br [false, true], .split 2 [true], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 8, 9, 10], .clashSub [0, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], .clashSub [0, 2, 3, 7, 8, 10, 11, 12], .split 1 [false], .clashSub [0, 1, 3, 7, 8, 10, 11, 12], .clashSub [0, 2, 3, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17], .split 2 [true], .clashSub [0, 2, 4, 5, 6], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 10, 11, 13, 14], .split 3 [false], .clashSub [0, 1, 3, 4, 6, 7, 9, 11, 13, 14, 15, 17, 18], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 13, 15, 16, 17, 19, 20], .split 0 [false], .clashSub [0, 1, 3, 6, 7, 8, 10, 12, 13, 14], .clashSub [0, 2, 3, 5, 8, 9, 10, 12, 14, 15, 16], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 8, 10, 12, 13, 15, 16], .split 3 [false], .clashSub [0, 1, 3, 4, 8, 9, 11, 13, 15, 16, 17, 19, 20], .clashSub [0, 2, 3, 5, 6, 10, 11, 13, 15, 17, 18, 19, 21, 22], .split 0 [false], .clashSub [0, 1, 3, 8, 9, 10, 12, 14, 15, 16], .clashSub [0, 2, 3, 5, 10, 11, 12, 14, 16, 17, 18], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 9, 10, 11, 13, 15, 16, 18, 19], .split 2 [false], .clashSub [0, 1, 3, 7, 8, 12, 14, 16, 18, 19, 20, 22, 23], .clashSub [0, 2, 3, 5, 9, 10, 14, 16, 18, 20, 21, 22, 24, 25], .split 0 [false], .clashSub [0, 1, 3, 8, 9, 10, 12, 14, 15, 16], .clashSub [0, 2, 3, 5, 10, 11, 12, 14, 16, 17, 18], .split 0 [false], .split 1 [false], .clashSub [0, 1, 8], .split 0 [true], .clashSub [0, 1, 3, 4, 11, 12, 13, 15, 17, 18, 20, 21], .split 2 [false], .clashSub [0, 1, 14, 16, 18, 20, 21, 22, 23, 24], .clashSub [0, 2, 3, 4, 6, 8, 9, 16], .split 0 [false], .clashSub [0, 1, 3, 10, 11, 12, 14, 16, 17, 18], .clashSub [0, 2, 3, 5, 12, 13, 14, 16, 18, 19, 20], .split 0 [false], .split 1 [false], .split 3 [false], .clashSub [0, 1, 4, 5, 7, 8], .clashSub [0, 2, 3, 6, 7, 9, 10], .split 3 [false], .clashSub [0, 1, 3, 6, 7, 9, 10], .clashSub [0, 2, 3, 5, 8, 9, 11, 12], .split 1 [false], .split 3 [false], .clashSub [0, 1, 6, 7, 9, 10], .clashSub [0, 2, 3, 8, 9, 11, 12], .split 3 [false], .clashSub [0, 1, 3, 8, 9, 11, 12], .clashSub [0, 2, 3, 5, 10, 11, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y z) (f z y)) y) x) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0177

/-!
## dev0178
Law as stored: x = (((y*y)*y)*x)*(y*((x*z)*w))
Program (stored text, orientation law): S(x,z,h1) & S(h1,w,h2) & S(y,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[178] (id dev0178, kind archive)
-/
namespace Cert_dev0178

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 3))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.opq (.var 0) (.var 2)) (.var 3)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 3)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) y) x) (f y (f (f x z) w)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0178

/-!
## dev0179
Law as stored: x = y*((x*(((y*x)*y)*(z*z)))*y)
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) & S(h2,<z,z>,h3) => C(y,<<x,h3>,y>,x)
Provenance: runs8/clause/rows_clause.json[179] (id dev0179, kind archive)
-/
namespace Cert_dev0179

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.node (.var 2) (.var 2)), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.var 2) (.var 2)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.opq (.var 1) (.var 0)) (.var 1)) (.free (.var 2) (.var 2)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.var 2) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 10], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 9, 10], .clashSub [0, 1, 2, 3, 5, 6, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 9, 10], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .clashSub [0, 1, 2, 7, 8], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 5, 6], .clashSub [0, 1], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 9, 11, 12], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 7, 9, 11, 12], .clashSub [0, 1, 2, 9, 10], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f y x) y) (f z z))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0179

#print axioms Cert_dev0160.model
#print axioms Cert_dev0162.model
#print axioms Cert_dev0163.model
#print axioms Cert_dev0164.model
#print axioms Cert_dev0165.model
#print axioms Cert_dev0166.model
#print axioms Cert_dev0167.model
#print axioms Cert_dev0168.model
#print axioms Cert_dev0169.model
#print axioms Cert_dev0170.model
#print axioms Cert_dev0172.model
#print axioms Cert_dev0173.model
#print axioms Cert_dev0174.model
#print axioms Cert_dev0176.model
#print axioms Cert_dev0177.model
#print axioms Cert_dev0178.model
#print axioms Cert_dev0179.model

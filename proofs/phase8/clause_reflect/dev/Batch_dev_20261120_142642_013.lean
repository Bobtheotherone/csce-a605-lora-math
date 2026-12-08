import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142642_013
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0260
Law as stored: x = y*(x*(((x*z)*y)*(y*(z*z))))
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) & S(z,z,h3) => C(y,<x,<h2,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[260] (id dev0260, kind archive)
-/
namespace Cert_dev0260

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 2), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 4) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 0) (.var 2)) (.var 1)) (.node (.var 1) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.opq (.var 0) (.var 2)) (.var 1)) (.free (.var 1) (.opq (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1], .clash, .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 10], .clashSub [0, 1], .clashSub [1, 2], .br [false, true], .clashSub [0, 1, 2, 4, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 1], .clashSub [1, 2, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7, 8, 9], .clashSub [1, 2, 4, 5, 6, 7, 9, 10, 11], .clashSub [1, 2], .br [false, false], .br [false, true], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 3, 6, 7], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [1, 2], .br [false, true], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 9], .split 0 [false], .clashSub [0, 1, 2, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 11], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 1], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f (f x z) y) (f y (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0260

/-!
## dev0261
Law as stored: x = (y*(((z*x)*x)*y))*((x*x)*y)
Program (stored text, orientation law): S(z,x,h1) & S(h1,x,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[261] (id dev0261, kind archive)
-/
namespace Cert_dev0261

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 5)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 0)) (.var 0)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.opq (.var 2) (.var 0)) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 0)))), (.var (.opq (.node (.node (.node (.var 2) (.var 0)) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 2 [true], .clashSub [0, 2, 4, 5], .split 1 [false], .split 1 [true], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 4], .split 2 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 6], .split 0 [false], .split 0 [true], .clashSub [0, 1, 3, 5, 6, 7], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20], .clashSub [1, 2, 3, 4, 5, 8, 9, 10, 12], .split 0 [true], .clashSub [0, 2, 3, 5, 7, 8, 9], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22], .clashSub [1, 2, 3, 4, 5, 10, 11, 12, 14], .split 2 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 8, 9, 11, 13, 14], .clashSub [1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 15, 16], .clashSub [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15], .clashSub [1, 2, 3, 4, 6, 8, 9, 11, 13, 14], .split 1 [false], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 6], .split 2 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 6], .split 1 [true], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 18, 20, 21], .clashSub [1, 2, 3, 4, 5, 7, 8, 9, 13], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 5, 6, 8], .clashSub [1, 6, 8, 9, 12, 13, 14, 15, 16, 18, 20, 21], .clashSub [1, 5, 7, 8, 11, 12, 13, 14, 15, 17, 19, 20], .split 1 [true], .clashSub [0, 2, 3, 5, 6, 10], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 7, 8, 10, 11, 15], .clashSub [0, 1, 3, 4, 5, 6, 9, 10], .clashSub [1, 6, 10, 11, 14, 15, 16, 17, 18, 20, 22, 23], .clashSub [1, 5, 9, 10, 13, 14, 15, 16, 17, 19, 21, 22], .split 2 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4, 6, 7, 8], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .br [false, true], .br [false, true], .clashSub [1, 2, 3, 4, 6], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 2 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 4, 6, 9], .split 2 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 6], .split 0 [true], .clashSub [0, 2, 3, 4, 6, 8, 11], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 11, 14], .clashSub [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16], .clashSub [1, 2, 4, 6, 7, 9], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 8], .clashSub [0, 1, 3, 4, 6, 7, 8, 10], .split 2 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 6], .split 0 [false], .split 0 [true], .clashSub [0, 1, 6, 7, 8, 10], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 9, 10, 11, 13], .clashSub [1, 2, 3, 6, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 8, 9, 10, 12], .clashSub [0, 1, 4, 5, 10, 11, 12, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z x) x) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0261

/-!
## dev0263
Law as stored: x = y*(x*(x*(y*((z*(x*y))*z))))
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) & S(h2,z,h3) => C(y,<x,<x,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[263] (id dev0263, kind archive)
-/
namespace Cert_dev0263

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 2) (.opq (.var 0) (.var 1))) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 7, 8], .clashSub [0, 1, 2, 4, 6, 7, 8], .clashSub [1, 2, 3, 5, 7, 8, 9], .clashSub [1, 2, 3, 9, 10], .br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6, 7, 9], .clashSub [1, 2, 3, 9, 10], .clashSub [0, 1, 2, 4, 6, 7, 8, 10], .clashSub [1, 2, 3, 5, 7, 8, 9, 11], .clashSub [1, 2, 3, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f (f z (f x y)) z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0263

/-!
## dev0264
Law as stored: x = ((y*(z*y))*y)*(x*(y*(y*y)))
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) & S(h2,y,h3) => C(h3,<x,<y,<y,y>>>,x)
Provenance: runs8/clause/rows_clause.json[264] (id dev0264, kind archive)
-/
namespace Cert_dev0264

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 5), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.opq (.opq (.var 1) (.opq (.var 2) (.var 1))) (.var 1))
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f z y)) y) (f x (f y (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0264

/-!
## dev0265
Law as stored: x = (((y*y)*((x*y)*y))*x)*(y*z)
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) & S(y,z,h3) => C(<<<y,y>,h2>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[265] (id dev0265, kind archive)
-/
namespace Cert_dev0265

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 4)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 1)) (.var 1))) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.opq (.var 0) (.var 1)) (.var 1))) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .br [false, false], .br [false, false], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 7], .clashSub [0, 2, 3, 4, 6, 9], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 9], .clashSub [0, 2, 3, 5, 6, 8, 9, 11], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 8, 9], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 4, 9], .clashSub [0, 2, 3, 4, 6, 11], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 10, 11], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 12, 13], .br [false, false], .br [false, false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 8], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 11], .clashSub [0, 2, 3, 4, 6, 7, 13], .split 0 [false], .clashSub [0, 1, 3, 4, 10], .clashSub [0, 2, 3, 5, 6, 12], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 9], .clashSub [0, 2, 3, 4, 6, 11], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 11], .clashSub [0, 2, 3, 5, 6, 8, 9, 13], .br [false, false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 10], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 13], .clashSub [0, 2, 3, 4, 6, 7, 15], .split 0 [false], .clashSub [0, 1, 3, 4, 12], .clashSub [0, 2, 3, 5, 6, 14], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 11], .clashSub [0, 2, 3, 4, 6, 13], .split 1 [false], .split 6 [false], .clashSub [0, 1, 5, 6, 7, 12, 13, 14], .clashSub [0, 2, 3, 7, 8, 9, 14, 15, 16], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 18], .br [false, false]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f (f x y) y)) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0265

/-!
## dev0266
Law as stored: x = (y*y)*(((y*z)*((x*y)*x))*z)
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<y,y>,<<h1,<h2,x>>,z>,x)
Provenance: runs8/clause/rows_clause.json[266] (id dev0266, kind archive)
-/
namespace Cert_dev0266

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 3) (.node (.var 4) (.var 0))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 0) (.var 1)) (.var 0))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 4], .clashSub [1, 2, 4, 6], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 6, 7], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 5, 11], .clashSub [0, 3, 5, 6, 7], .split 0 [false], .clashSub [0, 3, 5], .clashSub [1, 2, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f (f y z) (f (f x y) x)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0266

/-!
## dev0267
Law as stored: x = (y*y)*((z*((z*(x*z))*x))*z)
Program (stored text, orientation law): S(x,z,h1) & S(z,h1,h2) => C(<y,y>,<<z,<h2,x>>,z>,x)
Provenance: runs8/clause/rows_clause.json[267] (id dev0267, kind archive)
-/
namespace Cert_dev0267

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 2) (.node (.var 4) (.var 0))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.var 0))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 2) (.free (.opq (.var 2) (.opq (.var 0) (.var 2))) (.var 0))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 6], .clashSub [1, 3, 5, 6, 7, 8], .clashSub [1, 3, 4, 5, 6], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 5, 7, 8, 9], .clashSub [1, 3], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 5], .br [false, true], .clashSub [1, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4], .clashSub [1, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f z (f (f z (f x z)) x)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0267

/-!
## dev0268
Law as stored: x = ((y*z)*((x*x)*(y*z)))*(z*z)
Program (stored text, orientation law): S(y,z,h1) & S(y,z,h2) => C(<h1,<<x,x>,h2>>,<z,z>,x)
Provenance: runs8/clause/rows_clause.json[268] (id dev0268, kind archive)
-/
namespace Cert_dev0268

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 3) (.node (.node (.var 0) (.var 0)) (.var 4))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.var 2)))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 0) (.var 0)) (.opq (.var 1) (.var 2))))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.nobr, .split 0 [false], .clash, .split 0 [false], .clashSub [0, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .nobr, .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10], .split 0 [false], .clashSub [0, 1, 3, 4, 7, 8, 10], .clashSub [0, 2, 3, 5, 6, 9, 10, 12], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 2, 3, 5, 6, 8], .split 0 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 4, 5], .clashSub [0, 2, 3, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f x x) (f y z))) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0268

/-!
## dev0269
Law as stored: x = (((((y*(z*x))*z)*y)*x)*x)*y
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) & S(h2,z,h3) => C(<<<h3,y>,x>,x>,y,x)
Provenance: runs8/clause/rows_clause.json[269] (id dev0269, kind archive)
-/
namespace Cert_dev0269

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.var 0)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 2)) (.var 1)) (.var 0)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.opq (.var 2) (.var 0))) (.var 2)) (.var 1)) (.var 0)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 2, 3, 4], .clash, .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 2, 3, 5, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 8, 9, 10], .br [false, false], .br [false, false], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 2, 3, 5, 6, 7, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clash, .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6, 7, 8, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y (f z x)) z) y) x) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0269

/-!
## dev0270
Law as stored: x = (y*(((z*z)*(y*(x*y)))*x))*y
Program (stored text, orientation law): S(x,y,h1) & S(y,h1,h2) => C(<y,<<<z,z>,h2>,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[270] (id dev0270, kind archive)
-/
namespace Cert_dev0270

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.node (.node (.var 2) (.var 2)) (.var 4)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 2)) (.node (.var 1) (.node (.var 0) (.var 1)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.var 2) (.var 2)) (.opq (.var 1) (.opq (.var 0) (.var 1)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .split 1 [false], .clashSub [0, 1, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 8, 9, 10, 11], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 9], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 2, 10], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 11], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 10, 11, 12], .clashSub [0, 1, 2, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z z) (f y (f x y))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0270

/-!
## dev0271
Law as stored: x = (y*(x*x))*((y*((y*x)*z))*y)
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[271] (id dev0271, kind archive)
-/
namespace Cert_dev0271

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.var 2))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.opq (.var 1) (.var 0)) (.var 2))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.var 2)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 11, 12], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 11, 13, 14], .clashSub [0, 1, 4, 5, 6, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f (f y x) z)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0271

/-!
## dev0272
Law as stored: x = (y*z)*(x*(z*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(z,<z,z>,h2) => C(h1,<x,h2>,x)
Provenance: runs8/clause/rows_clause.json[272] (id dev0272, kind archive)
-/
namespace Cert_dev0272

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.node (.var 2) (.var 2)), (.var 4))], head := ((.var 3), (.node (.var 0) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.opq (.var 2) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 2) (.var 2)))))]
def I : List Ins := [.br [false, false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .br [false, true], .split 1 [true], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .br [false, true], .split 1 [true], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f z (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0272

/-!
## dev0273
Law as stored: x = (((((y*x)*y)*z)*x)*(z*x))*z
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) & S(z,x,h3) => C(<<<h2,z>,x>,h3>,z,x)
Provenance: runs8/clause/rows_clause.json[273] (id dev0273, kind archive)
-/
namespace Cert_dev0273

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 0), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 2)) (.var 0)) (.var 5)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 2)) (.var 0)) (.node (.var 2) (.var 0))) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 1)) (.var 2)) (.var 0)) (.opq (.var 2) (.var 0)))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [0, 1, 3, 5], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8], .clashSub [0, 1, 3, 5], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3], .br [false, true], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 5, 7, 8, 9, 10], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 3, 5, 6, 7, 8], .br [false, false], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 2 [false], .clashSub [0, 1, 6, 7, 8, 10, 11], .clashSub [0, 1, 3, 6, 7, 8, 9, 10, 12, 13], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) y) z) x) (f z x)) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0273

/-!
## dev0274
Law as stored: x = (((y*y)*y)*x)*(y*((z*w)*w))
Program (stored text, orientation law): S(z,w,h1) & S(h1,w,h2) & S(y,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[274] (id dev0274, kind archive)
-/
namespace Cert_dev0274

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 3))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.opq (.var 2) (.var 3)) (.var 3)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 3)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) y) x) (f y (f (f z w) w)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0274

/-!
## dev0276
Law as stored: x = ((y*(z*y))*y)*(x*(y*(y*y)))
Program (stored text, orientation law): S(z,y,h1) => C(<<y,h1>,y>,<x,<y,<y,y>>>,x)
Provenance: runs8/clause/rows_clause.json[276] (id dev0276, kind archive)
-/
namespace Cert_dev0276

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.node (.node (.var 1) (.var 3)) (.var 1)), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.free (.free (.var 1) (.opq (.var 2) (.var 1))) (.var 1))
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 3, 7], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [1, 2, 7], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f z y)) y) (f x (f y (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0276

/-!
## dev0277
Law as stored: x = y*(((x*(z*(y*z)))*y)*(x*y))
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(y,<<<x,<z,h1>>,y>,h2>,x)
Provenance: runs8/clause/rows_clause.json[277] (id dev0277, kind archive)
-/
namespace Cert_dev0277

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.node (.var 0) (.node (.var 2) (.var 3))) (.var 1)) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.node (.var 2) (.node (.var 1) (.var 2)))) (.var 1)) (.node (.var 0) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.free (.var 0) (.free (.var 2) (.opq (.var 1) (.var 2)))) (.var 1)) (.opq (.var 0) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clash, .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 8, 9, 12], .clashSub [0, 1, 4, 5, 6, 7, 10, 11, 14], .clashSub [0, 1, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x (f z (f y z))) y) (f x y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0277

/-!
## dev0278
Law as stored: x = ((((y*(y*(z*y)))*z)*x)*x)*z
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<<<h3,z>,x>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[278] (id dev0278, kind archive)
-/
namespace Cert_dev0278

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 2)) (.var 0)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 1)))) (.var 2)) (.var 0)) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 1)))) (.var 2)) (.var 0)) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 5], .clash, .clashSub [1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 4, 5, 8, 9], .clashSub [0, 1, 2, 3, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [0, 2, 3, 4, 10, 11], .clashSub [0, 1, 2, 3, 4, 5, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f y (f z y))) z) x) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0278

/-!
## dev0279
Law as stored: x = (y*(x*x))*((y*(y*(z*y)))*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<y,<x,x>>,<<y,h2>,y>,x)
Provenance: runs8/clause/rows_clause.json[279] (id dev0279, kind archive)
-/
namespace Cert_dev0279

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.node (.var 1) (.var 4)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 1)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.free (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.clash, .clashSub [1, 2], .br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .clashSub [0, 2, 3, 6], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 3, 5, 7, 8, 11], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f y (f z y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0279

#print axioms Cert_dev0260.model
#print axioms Cert_dev0261.model
#print axioms Cert_dev0263.model
#print axioms Cert_dev0264.model
#print axioms Cert_dev0265.model
#print axioms Cert_dev0266.model
#print axioms Cert_dev0267.model
#print axioms Cert_dev0268.model
#print axioms Cert_dev0269.model
#print axioms Cert_dev0270.model
#print axioms Cert_dev0271.model
#print axioms Cert_dev0272.model
#print axioms Cert_dev0273.model
#print axioms Cert_dev0274.model
#print axioms Cert_dev0276.model
#print axioms Cert_dev0277.model
#print axioms Cert_dev0278.model
#print axioms Cert_dev0279.model

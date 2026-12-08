import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142709_014
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0280
Law as stored: x = y*(x*(x*((y*(z*y))*(z*z))))
Program (stored text, orientation law): S(z,y,h1) & S(x,<<y,h1>,<z,z>>,h2) => C(y,<x,h2>,x)
Provenance: runs8/clause/rows_clause.json[280] (id dev0280, kind archive)
-/
namespace Cert_dev0280

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.node (.node (.var 1) (.var 3)) (.node (.var 2) (.var 2))), (.var 4))], head := ((.var 1), (.node (.var 0) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.opq (.var 0) (.free (.free (.var 1) (.opq (.var 2) (.var 1))) (.free (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.var 2) (.var 2))))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 3, 4, 5, 6, 7], .br [false, true], .split 1 [true], .clash, .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 5], .clashSub [1, 2, 4, 5, 7], .split 1 [false], .clashSub [0, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8], .clashSub [1, 2, 4, 5, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 11, 12], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13], .clashSub [1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 15], .clashSub [1, 2, 4, 5, 7, 8, 10, 11, 12, 13, 14, 16, 17], .split 1 [false], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 6, 7, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8], .clashSub [1, 2, 4, 5, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f (f y (f z y)) (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0280

/-!
## dev0283
Law as stored: x = ((((y*((y*z)*y))*z)*x)*x)*z
Program (stored text, orientation law): S(y,z,h1) & S(y,<h1,y>,h2) => C(<<<h2,z>,x>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[283] (id dev0283, kind archive)
-/
namespace Cert_dev0283

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.node (.var 3) (.var 1)), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 2)) (.var 0)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))) (.var 2)) (.var 0)) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.free (.opq (.var 1) (.var 2)) (.var 1))) (.var 2)) (.var 0)) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1)))))]
def I : List Ins := [.br [false, false], .clash, .br [false, true], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 5], .clash, .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3], .br [false, true], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f (f y z) y)) z) x) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0283

/-!
## dev0284
Law as stored: x = y*((x*(y*((x*z)*(y*z))))*y)
Program (stored text, orientation law): S(x,z,h1) & S(y,z,h2) & S(y,<h1,h2>,h3) => C(y,<<x,h3>,y>,x)
Provenance: runs8/clause/rows_clause.json[284] (id dev0284, kind archive)
-/
namespace Cert_dev0284

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 1), (.node (.var 3) (.var 4)), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 2))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.free (.opq (.var 0) (.var 2)) (.opq (.var 1) (.var 2))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 2))))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 9], .split 5 [false], .clashSub [0, 6, 7, 8, 10, 11], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 6, 9, 10, 12, 13, 14], .split 3 [false], .clashSub [0, 4, 5], .clashSub [1, 2, 4, 5, 6, 7, 8, 14, 15, 16, 18, 19], .br [false, false], .clashSub [0, 1, 2, 3, 5], .br [false, true], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5, 7], .br [false, true], .split 2 [true], .clashSub [0, 1, 2, 3, 6, 7, 9, 10], .split 4 [false], .clashSub [0, 1, 2], .split 3 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 16, 17, 19, 20], .split 0 [false], .clashSub [0, 4, 5], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 14], .clashSub [0, 1, 3, 4, 9, 10, 11, 14, 15, 17, 18], .clashSub [0, 1, 2, 6, 7, 9, 10], .split 2 [true], .clashSub [0, 3, 4, 5, 7, 8, 10], .split 4 [false], .clashSub [0, 1, 2], .split 3 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 13, 14, 15, 17, 18, 20], .split 0 [false], .clashSub [0, 4, 5], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 14], .clashSub [0, 1, 3, 4, 11, 12, 13, 15, 16, 18]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y (f (f x z) (f y z)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0284

/-!
## dev0285
Law as stored: x = (y*(x*z))*(x*((x*z)*(z*z)))
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(x,z,h3) => C(h2,<x,<h3,<z,z>>>,x)
Provenance: runs8/clause/rows_clause.json[285] (id dev0285, kind archive)
-/
namespace Cert_dev0285

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 2), (.var 5))], head := ((.var 4), (.node (.var 0) (.node (.var 5) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.opq (.var 0) (.var 2)))
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 0) (.var 2)) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [1, 2, 3, 4, 5, 6, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 9], .clashSub [1, 2, 4, 5, 6, 7, 8, 11], .split 2 [false], .clashSub [0, 2, 3, 4, 7], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 2, 4], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 9], .clashSub [1, 2, 3, 4, 5, 6, 11], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 11], .clashSub [1, 2, 4, 5, 6, 7, 8, 13], .split 2 [false], .clashSub [0, 2, 3, 4, 9], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 2, 6], .br [false, false], .br [true, false], .clashSub [0, 2, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 2 [false], .clashSub [0, 2, 3], .split 4 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 8, 13, 15], .clashSub [1, 2, 3, 8, 9, 10, 15, 17], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8, 9, 10, 15, 17], .clashSub [1, 2, 4, 5, 8, 9, 10, 11, 12, 17, 19], .clashSub [1, 2, 7, 8, 15], .split 2 [false], .split 4 [true], .clashSub [0, 3, 4, 5, 12], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 7, 8, 9, 16], .clashSub [1, 2, 3, 4, 6, 9, 10, 11, 18], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 9, 10, 11, 18], .clashSub [1, 2, 4, 5, 6, 7, 11, 12, 13, 20], .clashSub [1, 2, 4, 5, 6], .br [true, false], .clashSub [0, 4, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 5 [false], .split 10 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 13, 15], .clashSub [1, 2, 3, 6, 7, 8, 15, 17], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 15, 17], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 17, 19], .clashSub [1, 2, 5, 6, 15], .clashSub [1, 2, 4, 5, 14], .split 2 [false], .split 4 [false], .clashSub [0, 3, 4, 5, 14], .split 6 [false], .split 8 [true], .clashSub [0, 7, 8, 9, 18], .split 2 [false], .clashSub [0, 2, 10, 11, 12, 18, 19, 21], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7, 10, 11, 14, 15, 16, 25], .clashSub [1, 2, 3, 7, 9, 16, 17, 18, 27], .split 0 [false], .clashSub [0, 2, 3, 7, 8, 16, 17, 18, 27], .clashSub [1, 2, 4, 5, 9, 10, 18, 19, 20, 29], .clashSub [1, 2, 8, 9, 10, 16, 17, 19], .clashSub [1, 2, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x z)) (f x (f (f x z) (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0285

/-!
## dev0286
Law as stored: x = (y*y)*(((y*z)*((x*y)*x))*z)
Program (stored text, orientation law): S(y,y,h1) & S(y,z,h2) & S(x,y,h3) => C(h1,<<h2,<h3,x>>,z>,x)
Provenance: runs8/clause/rows_clause.json[286] (id dev0286, kind archive)
-/
namespace Cert_dev0286

def P : Program := [{ prem := [((.var 1), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.var 3), (.node (.node (.var 4) (.node (.var 5) (.var 0))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 2)))
def m0 : MTm := (.opq (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 0) (.var 1)) (.var 0))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, true], .br [false, false], .br [false, false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 9, 10, 11, 12], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 9], .clashSub [1, 2, 4, 5, 6, 7, 8, 11], .split 1 [false], .split 2 [true], .clashSub [0, 1, 3, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 2 [true], .clashSub [0, 2, 3, 5, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 11], .clashSub [1, 2, 4, 5, 6, 7, 8, 13], .br [false, true], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 9, 10, 11, 12], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .split 1 [false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 10, 12], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17], .split 1 [false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15], .split 2 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15], .clashSub [1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17], .split 1 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15], .clashSub [1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17], .clashSub [1, 2, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19], .split 1 [false], .split 2 [true], .clashSub [0, 1, 4, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 2 [true], .clashSub [0, 2, 3, 6, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 1 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f (f y z) (f (f x y) x)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0286

/-!
## dev0287
Law as stored: x = y*(x*(x*((y*(z*y))*(z*z))))
Program (stored text, orientation law): S(z,y,h1) => C(y,<x,<x,<<y,h1>,<z,z>>>>,x)
Provenance: runs8/clause/rows_clause.json[287] (id dev0287, kind archive)
-/
namespace Cert_dev0287

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.node (.var 1) (.var 3)) (.node (.var 2) (.var 2))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.free (.var 1) (.opq (.var 2) (.var 1))) (.free (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 5], .clash, .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f (f y (f z y)) (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0287

/-!
## dev0288
Law as stored: x = (((y*z)*w)*y)*(x*(y*(y*y)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,w,h2) & S(h2,y,h3) => C(h3,<x,<y,<y,y>>>,x)
Provenance: runs8/clause/rows_clause.json[288] (id dev0288, kind archive)
-/
namespace Cert_dev0288

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.var 6), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 3)) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.opq (.opq (.opq (.var 1) (.var 2)) (.var 3)) (.var 1))
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 3)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 3)) (.var 1))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y z) w) y) (f x (f y (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0288

/-!
## dev0289
Law as stored: x = (y*((((z*y)*(z*x))*y)*x))*y
Program (stored text, orientation law): S(z,y,h1) & S(z,x,h2) => C(<y,<<<h1,h2>,y>,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[289] (id dev0289, kind archive)
-/
namespace Cert_dev0289

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4))], head := ((.node (.var 1) (.node (.node (.node (.var 3) (.var 4)) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 2) (.var 1)) (.node (.var 2) (.var 0))) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.opq (.var 2) (.var 1)) (.opq (.var 2) (.var 0))) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 2, 3, 7], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 5, 6, 8, 9], .clashSub [0, 1, 2, 6, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f z y) (f z x)) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0289

/-!
## dev0290
Law as stored: x = ((((y*y)*((z*y)*z))*x)*x)*z
Program (stored text, orientation law): S(z,y,h1) => C(<<<<y,y>,<h1,z>>,x>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[290] (id dev0290, kind archive)
-/
namespace Cert_dev0290

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 3) (.var 2))) (.var 0)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.var 1)) (.var 2))) (.var 0)) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 2) (.var 1)) (.var 2))) (.var 0)) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4], .clashSub [0, 2, 3, 4, 5], .clash, .clashSub [0, 1, 2, 3], .clashSub [0, 6], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3, 4, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f (f z y) z)) x) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0290

/-!
## dev0291
Law as stored: x = (y*(x*x))*((y*(x*(x*z)))*y)
Program (stored text, orientation law): S(x,z,h1) & S(y,<x,h1>,h2) => C(<y,<x,x>>,<h2,y>,x)
Provenance: runs8/clause/rows_clause.json[291] (id dev0291, kind archive)
-/
namespace Cert_dev0291

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.node (.var 0) (.var 3)), (.var 4))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 4) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 0) (.node (.var 0) (.var 2)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.free (.var 0) (.opq (.var 0) (.var 2)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 0) (.var 2))))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .br [false, true], .clashSub [0, 2, 3, 4], .split 1 [true], .clashSub [0, 3, 4, 5], .split 1 [true], .split 1 [false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 4, 6], .clashSub [0, 2, 3, 6, 8], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 7, 10, 11, 12], .clashSub [0, 2, 3, 4, 5, 7, 9, 12, 13, 14], .clashSub [0, 2, 3, 4, 6, 8, 11, 12, 13], .split 1 [true], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 3, 4, 5, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .br [false, true], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 7], .clashSub [0, 2, 3, 6, 7, 9], .clashSub [0, 2, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f x (f x z))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0291

/-!
## dev0292
Law as stored: x = (((y*z)*z)*w)*(x*(w*(w*w)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,z,h2) & S(h2,w,h3) => C(h3,<x,<w,<w,w>>>,x)
Provenance: runs8/clause/rows_clause.json[292] (id dev0292, kind archive)
-/
namespace Cert_dev0292

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 2), (.var 5)), ((.var 5), (.var 3), (.var 6))], head := ((.var 6), (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.var 3)) (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))))
def m0 : MTm := (.opq (.opq (.opq (.var 1) (.var 2)) (.var 2)) (.var 3))
def m1 : MTm := (.free (.var 0) (.free (.var 3) (.free (.var 3) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.var 3))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y z) z) w) (f x (f w (f w w))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0292

/-!
## dev0293
Law as stored: x = y*(x*((x*(y*x))*(y*(z*z))))
Program (stored text, orientation law): S(y,x,h1) & S(y,<z,z>,h2) => C(y,<x,<<x,h1>,h2>>,x)
Provenance: runs8/clause/rows_clause.json[293] (id dev0293, kind archive)
-/
namespace Cert_dev0293

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.node (.var 2) (.var 2)), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.node (.var 0) (.var 3)) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 1) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.opq (.var 1) (.free (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 2)))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [1], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1], .br [false, true], .split 1 [false], .clash, .clashSub [1], .clashSub [1, 2, 3, 5, 6], .clashSub [2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1], .br [false, true], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1], .clashSub [1], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 9], .clashSub [1], .clashSub [2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f x (f y x)) (f y (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0293

/-!
## dev0294
Law as stored: x = (y*(x*x))*((y*((y*z)*w))*y)
Program (stored text, orientation law): S(y,z,h1) & S(h1,w,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[294] (id dev0294, kind archive)
-/
namespace Cert_dev0294

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 6) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 3))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 3))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 3)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f y (f (f y z) w)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0294

/-!
## dev0295
Law as stored: x = y*(((x*(z*(y*z)))*y)*(x*y))
Program (stored text, orientation law): S(y,z,h1) & S(z,h1,h2) & S(x,y,h3) => C(y,<<<x,h2>,y>,h3>,x)
Provenance: runs8/clause/rows_clause.json[295] (id dev0295, kind archive)
-/
namespace Cert_dev0295

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.node (.var 0) (.var 4)) (.var 1)) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.node (.var 2) (.node (.var 1) (.var 2)))) (.var 1)) (.node (.var 0) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.free (.var 0) (.opq (.var 2) (.opq (.var 1) (.var 2)))) (.var 1)) (.opq (.var 0) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clash, .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .split 4 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 8, 11, 12, 15], .clashSub [1, 2, 3, 7, 8, 9, 10, 13, 14, 17], .split 0 [false], .clashSub [0, 1, 2, 7, 8, 9, 10, 13, 14, 17], .clashSub [0, 1, 4, 5], .clashSub [1, 2, 3, 5, 6, 11, 12, 15], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 9, 10, 13, 14, 17], .clashSub [1, 2, 3, 9, 10, 11, 12, 15, 16, 19], .split 0 [false], .clashSub [0, 1, 2, 9, 10, 11, 12, 15, 16, 19], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x (f z (f y z))) y) (f x y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0295

/-!
## dev0296
Law as stored: x = (y*(x*((x*z)*x)))*((y*z)*y)
Program (stored text, orientation law): S(x,z,h1) & S(h1,x,h2) & S(y,z,h3) => C(<y,<x,h2>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[296] (id dev0296, kind archive)
-/
namespace Cert_dev0296

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 4))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.var 0)))) (.node (.node (.var 1) (.var 2)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.opq (.opq (.var 0) (.var 2)) (.var 0))))
def m1 : MTm := (.free (.opq (.var 1) (.var 2)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x (f (f x z) x))) (f (f y z) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0296

/-!
## dev0297
Law as stored: x = (((((y*z)*z)*y)*(x*y))*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,z,h2) & S(x,y,h3) => C(<<<h2,y>,h3>,x>,y,x)
Provenance: runs8/clause/rows_clause.json[297] (id dev0297, kind archive)
-/
namespace Cert_dev0297

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 5)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.var 1)) (.node (.var 0) (.var 1))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 2)) (.var 2)) (.var 1)) (.opq (.var 0) (.var 1))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .br [false, false], .split 2 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 6, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 10, 11, 12], .clashSub [0, 1, 2, 3, 4, 6, 7, 12, 13, 14], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 12, 13, 14], .clashSub [0, 2, 3, 5, 6, 8, 9, 14, 15, 16], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 7], .clash, .br [false, false], .clash, .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 6, 7, 8, 9, 10], .split 7 [false], .clashSub [0, 1, 3, 4, 9, 10, 11, 13], .clashSub [0, 1, 13, 14, 15], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 6, 7, 9, 10], .clashSub [0, 1, 2, 3, 8, 9, 10, 11, 12], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .split 2 [false], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [0, 1, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 6, 7, 8, 10, 11], .clashSub [0, 2, 3, 8, 9, 10, 12, 13], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y z) z) y) (f x y)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0297

/-!
## dev0298
Law as stored: x = y*((x*(y*((x*z)*(y*z))))*y)
Program (stored text, orientation law): S(x,z,h1) & S(y,z,h2) => C(y,<<x,<y,<h1,h2>>>,y>,x)
Provenance: runs8/clause/rows_clause.json[298] (id dev0298, kind archive)
-/
namespace Cert_dev0298

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 1) (.node (.var 3) (.var 4)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 2))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 1) (.free (.opq (.var 0) (.var 2)) (.opq (.var 1) (.var 2))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 5, 6, 8, 9], .clashSub [0, 1, 2, 6, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y (f (f x z) (f y z)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0298

/-!
## dev0299
Law as stored: x = (y*z)*(x*(x*((y*z)*(z*z))))
Program (stored text, orientation law): S(y,z,h1) & S(y,z,h2) => C(h1,<x,<x,<h2,<z,z>>>>,x)
Provenance: runs8/clause/rows_clause.json[299] (id dev0299, kind archive)
-/
namespace Cert_dev0299

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.var 3), (.node (.var 0) (.node (.var 0) (.node (.var 4) (.node (.var 2) (.var 2))))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.opq (.var 1) (.var 2)) (.free (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .clashSub [1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .clashSub [1, 2, 3, 7, 9], .clashSub [1, 2, 3, 4, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f x (f (f y z) (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0299

#print axioms Cert_dev0280.model
#print axioms Cert_dev0283.model
#print axioms Cert_dev0284.model
#print axioms Cert_dev0285.model
#print axioms Cert_dev0286.model
#print axioms Cert_dev0287.model
#print axioms Cert_dev0288.model
#print axioms Cert_dev0289.model
#print axioms Cert_dev0290.model
#print axioms Cert_dev0291.model
#print axioms Cert_dev0292.model
#print axioms Cert_dev0293.model
#print axioms Cert_dev0294.model
#print axioms Cert_dev0295.model
#print axioms Cert_dev0296.model
#print axioms Cert_dev0297.model
#print axioms Cert_dev0298.model
#print axioms Cert_dev0299.model

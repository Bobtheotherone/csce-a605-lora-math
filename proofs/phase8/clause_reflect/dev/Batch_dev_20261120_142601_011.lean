import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142601_011
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0220
Law as stored: x = (y*((z*(w*z))*y))*((x*x)*y)
Program (stored text, orientation law): S(w,z,h1) & S(z,h1,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[220] (id dev0220, kind archive)
-/
namespace Cert_dev0220

def P : Program := [{ prem := [((.var 3), (.var 2), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.node (.var 1) (.var 6)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 2) (.node (.var 3) (.var 2))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.var 2) (.opq (.var 3) (.var 2))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 2))))), (.var (.opq (.node (.node (.var 2) (.node (.var 3) (.var 2))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3], .br [false, true], .br [false, false], .clashSub [1, 2, 3, 4, 6], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f z (f w z)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0220

/-!
## dev0221
Law as stored: x = (y*(x*x))*((y*((y*z)*y))*y)
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[221] (id dev0221, kind archive)
-/
namespace Cert_dev0221

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3], .clashSub [1, 2, 3], .br [false, true], .br [false, true], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f (f y z) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0221

/-!
## dev0222
Law as stored: x = (y*(x*x))*((y*(x*(z*x)))*y)
Program (stored text, orientation law): S(z,x,h1) & S(y,<x,h1>,h2) => C(<y,<x,x>>,<h2,y>,x)
Provenance: runs8/clause/rows_clause.json[222] (id dev0222, kind archive)
-/
namespace Cert_dev0222

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.node (.var 0) (.var 3)), (.var 4))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 4) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 0)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.free (.var 0) (.opq (.var 2) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 0))))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 3, 4, 5], .clashSub [0, 2, 5, 6, 7], .split 3 [true], .clashSub [0, 1, 2, 3, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f x (f z x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0222

/-!
## dev0223
Law as stored: x = y*(x*((x*z)*(y*(z*(x*z)))))
Program (stored text, orientation law): S(x,z,h1) & S(x,z,h2) & S(z,h2,h3) => C(y,<x,<h1,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[223] (id dev0223, kind archive)
-/
namespace Cert_dev0223

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 3) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 2)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 0) (.var 2)) (.free (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 2))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [1, 2, 3, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 8], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 4, 5], .clashSub [1, 2, 4], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .br [false, true], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 8, 10], .clashSub [1, 2, 3, 5, 6, 10, 12], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 10, 12], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [1, 2, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f x z) (f y (f z (f x z))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0223

/-!
## dev0225
Law as stored: x = (y*(z*y))*(((x*(z*x))*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(z,x,h2) => C(<y,h1>,<<<x,h2>,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[225] (id dev0225, kind archive)
-/
namespace Cert_dev0225

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4))], head := ((.node (.var 1) (.var 3)), (.node (.node (.node (.var 0) (.var 4)) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 5, 6, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z y)) (f (f (f x (f z x)) x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0225

/-!
## dev0226
Law as stored: x = (y*z)*(x*(x*((y*x)*(z*z))))
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(h1,<x,<x,<h2,<z,z>>>>,x)
Provenance: runs8/clause/rows_clause.json[226] (id dev0226, kind archive)
-/
namespace Cert_dev0226

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.var 3), (.node (.var 0) (.node (.var 0) (.node (.var 4) (.node (.var 2) (.var 2))))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.var 0) (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.opq (.var 1) (.var 0)) (.free (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 0 [false], .split 0 [true], .clashSub [0, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 10, 11], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 3, 5, 7], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 3, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f x (f (f y x) (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0226

/-!
## dev0227
Law as stored: x = (y*(((y*x)*z)*y))*((x*x)*y)
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[227] (id dev0227, kind archive)
-/
namespace Cert_dev0227

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 5)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2)))), (.var (.opq (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 8, 10], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y x) z) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0227

/-!
## dev0230
Law as stored: x = (((y*y)*((y*z)*x))*x)*(y*w)
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) & S(y,w,h3) => C(<<<y,y>,h2>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[230] (id dev0230, kind archive)
-/
namespace Cert_dev0230

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 0), (.var 5)), ((.var 1), (.var 3), (.var 6))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 5)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 1) (.var 2)) (.var 0))) (.var 0)) (.node (.var 1) (.var 3)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.opq (.var 1) (.var 2)) (.var 0))) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 3))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0)))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .nobr, .nobr, .split 0 [false], .split 0 [true], .clashSub [0, 2, 4], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 2, 3, 4, 6, 7, 9], .split 0 [true], .clashSub [0, 4, 6], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 9], .clashSub [0, 2, 3, 4, 6, 8, 9, 11], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 4, 5], .split 1 [true], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 7, 9, 10, 11, 13, 14], .clashSub [0, 2, 3, 6, 7, 9, 11, 12, 13, 15, 16], .split 0 [false], .clashSub [0, 1, 3, 6, 7, 9, 11, 12, 13, 15, 16], .clashSub [0, 2, 3, 5, 8, 9, 11, 13, 14, 15, 17, 18], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 9, 11, 12, 13, 15, 16], .clashSub [0, 2, 3, 8, 9, 11, 13, 14, 15, 17, 18], .split 0 [false], .clashSub [0, 1, 3, 8, 9, 11, 13, 14, 15, 17, 18], .clashSub [0, 2, 3, 5, 10, 11, 13, 15, 16, 17, 19, 20], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 9, 11, 12, 13, 15, 16], .clashSub [0, 2, 3, 8, 9, 11, 13, 14, 15, 17, 18], .split 0 [false], .clashSub [0, 1, 3, 8, 9, 11, 13, 14, 15, 17, 18], .clashSub [0, 2, 3, 5, 10, 11, 13, 15, 16, 17, 19, 20], .split 0 [false], .split 0 [false], .clashSub [0, 1, 8, 9, 11, 13, 14, 15, 17, 18], .clashSub [0, 2, 3, 10, 11, 13, 15, 16, 17, 19, 20], .split 0 [false], .clashSub [0, 1, 3, 10, 11, 13, 15, 16, 17, 19, 20], .clashSub [0, 2, 3, 5, 12, 13, 15, 17, 18, 19, 21, 22], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6, 8, 9], .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) (f (f y z) x)) x) (f y w) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0230

/-!
## dev0231
Law as stored: x = (y*(x*x))*((y*(x*(z*x)))*y)
Program (stored text, orientation law): S(y,<x,x>,h1) & S(z,x,h2) => C(h1,<<y,<x,h2>>,y>,x)
Provenance: runs8/clause/rows_clause.json[231] (id dev0231, kind archive)
-/
namespace Cert_dev0231

def P : Program := [{ prem := [((.var 1), (.node (.var 0) (.var 0)), (.var 3)), ((.var 2), (.var 0), (.var 4))], head := ((.var 3), (.node (.node (.var 1) (.node (.var 0) (.var 4))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 0)))) (.var 1)))
def m0 : MTm := (.opq (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.free (.var 1) (.free (.var 0) (.opq (.var 2) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0))))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [1], .br [false, true], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1], .clashSub [1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [1], .clashSub [2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f x (f z x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0231

/-!
## dev0232
Law as stored: x = (((((y*z)*(x*z))*y)*x)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) & S(h1,h2,h3) => C(<<<h3,y>,x>,x>,y,x)
Provenance: runs8/clause/rows_clause.json[232] (id dev0232, kind archive)
-/
namespace Cert_dev0232

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.var 0)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 2))) (.var 1)) (.var 0)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 2)) (.opq (.var 0) (.var 2))) (.var 1)) (.var 0)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 2, 3, 4], .split 0 [false], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 2, 3, 4, 7], .clashSub [0, 2, 3, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 2, 3, 4, 5, 10], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 2, 3, 4, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y z) (f x z)) y) x) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0232

/-!
## dev0233
Law as stored: x = (((((y*x)*y)*z)*(y*x))*x)*z
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) & S(y,x,h3) => C(<<<h2,z>,h3>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[233] (id dev0233, kind archive)
-/
namespace Cert_dev0233

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 2)) (.var 5)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 2)) (.node (.var 1) (.var 0))) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 1)) (.var 2)) (.opq (.var 1) (.var 0))) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [0, 1, 3, 5], .br [false, true], .clashSub [0, 1, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 5], .clashSub [1, 2, 3], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8], .clashSub [0, 1, 3, 5], .br [true, false], .clashSub [0, 3, 4], .clashSub [0, 1, 5, 6], .clashSub [0, 1, 2, 6, 7, 9, 10], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) y) z) (f y x)) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0233

/-!
## dev0235
Law as stored: x = (((y*y)*y)*x)*(y*(y*(y*z)))
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[235] (id dev0235, kind archive)
-/
namespace Cert_dev0235

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 1) (.node (.var 1) (.var 2)))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.var 1) (.opq (.var 1) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 1) (.var 2))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f y (f y (f y z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0235

/-!
## dev0236
Law as stored: x = ((((y*y)*z)*((x*z)*x))*x)*z
Program (stored text, orientation law): S(y,y,h1) & S(x,z,h2) => C(<<<h1,z>,<h2,x>>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[236] (id dev0236, kind archive)
-/
namespace Cert_dev0236

def P : Program := [{ prem := [((.var 1), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 2)) (.node (.var 4) (.var 0))) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 1)) (.var 2)) (.free (.opq (.var 0) (.var 2)) (.var 0))) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, true], .clashSub [0, 2], .br [false, false], .clashSub [0, 1, 2], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) z) (f (f x z) x)) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0236

/-!
## dev0237
Law as stored: x = (y*(x*x))*((y*((z*x)*x))*y)
Program (stored text, orientation law): S(z,x,h1) & S(y,<h1,x>,h2) => C(<y,<x,x>>,<h2,y>,x)
Provenance: runs8/clause/rows_clause.json[237] (id dev0237, kind archive)
-/
namespace Cert_dev0237

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.node (.var 3) (.var 0)), (.var 4))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 4) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 0))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.free (.opq (.var 2) (.var 0)) (.var 0))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 0)))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .br [false, false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 3 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 5, 8], .clashSub [0, 1, 3, 4, 5, 7], .br [false, true], .clashSub [0, 1, 2], .split 1 [true], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 8], .clashSub [0, 1, 3, 6, 7, 8, 10], .split 1 [false], .split 1 [true], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9, 10, 12], .clashSub [0, 2, 3, 4, 5, 6, 10, 11, 14], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .split 3 [false], .clashSub [0, 1, 2, 4, 9, 10, 13], .clashSub [0, 2, 3, 4, 6, 11, 12, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f (f z x) x)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0237

/-!
## dev0238
Law as stored: x = (y*(x*x))*((y*z)*y)
Program (stored text, orientation law): S(y,z,h1) => C(<y,<x,x>>,<h1,y>,x)
Provenance: runs8/clause/rows_clause.json[238] (id dev0238, kind archive)
-/
namespace Cert_dev0238

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 3) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.var 2)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.var 2)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y z) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0238

#print axioms Cert_dev0220.model
#print axioms Cert_dev0221.model
#print axioms Cert_dev0222.model
#print axioms Cert_dev0223.model
#print axioms Cert_dev0225.model
#print axioms Cert_dev0226.model
#print axioms Cert_dev0227.model
#print axioms Cert_dev0230.model
#print axioms Cert_dev0231.model
#print axioms Cert_dev0232.model
#print axioms Cert_dev0233.model
#print axioms Cert_dev0235.model
#print axioms Cert_dev0236.model
#print axioms Cert_dev0237.model
#print axioms Cert_dev0238.model

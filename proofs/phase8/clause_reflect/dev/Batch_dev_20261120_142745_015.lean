import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142745_015
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0300
Law as stored: x = (y*((z*(y*w))*y))*((x*x)*y)
Program (stored text, orientation law): S(y,w,h1) & S(z,h1,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[300] (id dev0300, kind archive)
-/
namespace Cert_dev0300

def P : Program := [{ prem := [((.var 1), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.node (.var 1) (.var 6)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 2) (.node (.var 1) (.var 3))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.var 2) (.opq (.var 1) (.var 3))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 3)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 3))))), (.var (.opq (.node (.node (.var 2) (.node (.var 1) (.var 3))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f z (f y w)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0300

/-!
## dev0301
Law as stored: x = (y*(x*x))*((y*(x*(x*z)))*y)
Program (stored text, orientation law): S(x,z,h1) & S(x,h1,h2) => C(<y,<x,x>>,<<y,h2>,y>,x)
Provenance: runs8/clause/rows_clause.json[301] (id dev0301, kind archive)
-/
namespace Cert_dev0301

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.node (.var 1) (.var 4)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 0) (.node (.var 0) (.var 2)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.free (.var 1) (.opq (.var 0) (.opq (.var 0) (.var 2)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.clash, .clashSub [1, 2], .br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [0, 2, 3, 4], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 2, 4, 5, 6], .br [false, true], .split 0 [false], .split 0 [true], .clashSub [0, 1, 3, 4, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 8], .clashSub [0, 1, 2, 3, 5, 7, 8, 10], .clashSub [0, 2, 3, 4, 5], .split 1 [true], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 7, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f x (f x z))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0301

/-!
## dev0303
Law as stored: x = y*((z*x)*(x*(y*((y*z)*z))))
Program (stored text, orientation law): S(z,x,h1) & S(y,z,h2) & S(h2,z,h3) => C(y,<h1,<x,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[303] (id dev0303, kind archive)
-/
namespace Cert_dev0303

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 2) (.var 0)) (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [1, 2, 4, 5, 7, 8, 9, 10], .split 0 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 3], .br [false, false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 7, 9], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [1, 2, 4, 5, 7, 8, 9, 11], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 5, 6, 7, 9, 10], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 9, 11], .clashSub [1, 2, 3, 4, 5, 8, 9, 10, 11, 13], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 12], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 3, 4, 6, 10], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 3], .br [false, false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 7, 9], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [1, 2, 4, 5, 7, 8, 9, 11], .clashSub [0, 1, 2, 3, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 7, 8, 10, 11], .clashSub [1, 2, 4, 5, 6, 9, 10, 12, 13], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 5, 10, 11], .split 0 [false], .clashSub [0, 2, 3, 4, 9, 10, 12, 13], .clashSub [1, 2, 4, 5, 6, 11, 12, 14, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f z x) (f x (f y (f (f y z) z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0303

/-!
## dev0304
Law as stored: x = y*(x*(x*(y*((z*x)*(z*y)))))
Program (stored text, orientation law): S(z,x,h1) & S(z,y,h2) & S(h1,h2,h3) => C(y,<x,<x,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[304] (id dev0304, kind archive)
-/
namespace Cert_dev0304

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.var 2) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 2) (.var 0)) (.opq (.var 2) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [1, 2, 3, 4], .split 1 [false], .split 1 [false], .clash, .clashSub [1, 2, 3, 5, 6, 7, 8, 9], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 5, 6, 7, 9, 10], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 6, 8], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 3, 4, 8, 10], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f (f z x) (f z y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0304

/-!
## dev0305
Law as stored: x = y*(x*((x*(y*x))*(y*(z*z))))
Program (stored text, orientation law): S(y,x,h1) & S(z,z,h2) => C(y,<x,<<x,h1>,<y,h2>>>,x)
Provenance: runs8/clause/rows_clause.json[305] (id dev0305, kind archive)
-/
namespace Cert_dev0305

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.node (.var 0) (.var 3)) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 1) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.free (.var 1) (.opq (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .br [false, true], .clashSub [1, 2], .clash, .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2], .clashSub [0, 1, 2, 4], .br [false, true], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 5, 7, 8], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f x (f y x)) (f y (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0305

/-!
## dev0306
Law as stored: x = ((y*(z*y))*y)*(x*(y*(y*y)))
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) & S(y,y,h3) => C(<h2,y>,<x,<y,h3>>,x)
Provenance: runs8/clause/rows_clause.json[306] (id dev0306, kind archive)
-/
namespace Cert_dev0306

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 1), (.var 5))], head := ((.node (.var 4) (.var 1)), (.node (.var 0) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.var 1))
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clash, .br [false, true], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, true], .split 2 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 9, 10, 12], .clashSub [0, 1], .br [false, true], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [1, 2], .split 2 [false], .split 4 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 9], .clashSub [0, 1, 3, 4, 7, 11], .split 0 [false], .clashSub [0, 2, 3, 7, 8, 9, 11], .clashSub [1, 2, 4, 5, 9, 10, 11, 13], .clashSub [0, 1], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f z y)) y) (f x (f y (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0306

/-!
## dev0307
Law as stored: x = y*((x*(((y*x)*y)*(z*z)))*y)
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) => C(y,<<x,<h2,<z,z>>>,y>,x)
Provenance: runs8/clause/rows_clause.json[307] (id dev0307, kind archive)
-/
namespace Cert_dev0307

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 4) (.node (.var 2) (.var 2)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.var 2) (.var 2)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.opq (.var 1) (.var 0)) (.var 1)) (.free (.var 2) (.var 2)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 3, 4, 5, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 8, 9], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 7, 9, 10], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 11, 12], .clashSub [0, 1, 2, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f y x) y) (f z z))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0307

/-!
## dev0308
Law as stored: x = ((((((y*z)*z)*z)*y)*x)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,z,h2) & S(h2,z,h3) => C(<<<h3,y>,x>,x>,y,x)
Provenance: runs8/clause/rows_clause.json[308] (id dev0308, kind archive)
-/
namespace Cert_dev0308

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.var 0)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.var 2)) (.var 1)) (.var 0)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.opq (.var 1) (.var 2)) (.var 2)) (.var 2)) (.var 1)) (.var 0)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clash, .split 0 [false], .clash, .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11], .split 0 [false], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 11], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 4, 5, 7, 8, 9, 10], .clashSub [0, 2, 3, 5, 6, 7, 9, 10, 11, 12], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 11, 12], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14], .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 4, 5, 7, 8, 9, 10], .clashSub [0, 2, 3, 5, 6, 7, 9, 10, 11, 12], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 11, 12], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7], .clash, .br [false, true], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 2, 3, 5, 7], .clashSub [0, 1, 2, 3, 4, 6, 8], .clashSub [1, 2, 3, 4, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 6, 7], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [0, 2, 3, 4, 6, 8, 9], .clashSub [0, 1, 2, 3, 4, 5, 7, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 8, 9], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [0, 1, 2, 3, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 6, 7, 9, 10], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f (f y z) z) z) y) x) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0308

/-!
## dev0309
Law as stored: x = ((((y*y)*z)*((z*x)*y))*x)*z
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) => C(<<<<y,y>,z>,h2>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[309] (id dev0309, kind archive)
-/
namespace Cert_dev0309

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 4)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.var 2) (.var 0)) (.var 1))) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.opq (.opq (.var 2) (.var 0)) (.var 1))) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.clash, .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 1, 3, 5, 6, 8, 9], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 7, 8, 9, 10, 11], .clashSub [0, 1, 3, 6, 7, 8, 9, 10], .split 2 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 7, 8, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13], .clashSub [0, 2, 3, 5, 7, 9, 11, 12, 13, 14, 15], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10, 11], .br [false, false], .clashSub [0, 1, 2, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 1, 3, 5, 6, 10, 11], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 10, 11], .clashSub [0, 2, 3, 4, 7, 8, 9, 10, 12, 13], .clashSub [0, 1, 3, 6, 7, 8, 9, 11, 12], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7, 8, 10, 11], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 11, 13], .clashSub [0, 2, 3, 5, 6, 8, 10, 11, 12, 13, 15, 16]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) z) (f (f z x) y)) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0309

/-!
## dev0310
Law as stored: x = (y*(x*x))*((y*((x*z)*z))*y)
Program (stored text, orientation law): S(x,z,h1) & S(h1,z,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[310] (id dev0310, kind archive)
-/
namespace Cert_dev0310

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 2))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.opq (.var 0) (.var 2)) (.var 2))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 2)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, true], .br [false, false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .split 1 [false], .split 0 [false], .split 1 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9, 11], .split 2 [false], .clashSub [0, 1, 2, 6], .clashSub [0, 2, 3, 4, 8], .clashSub [0, 2, 3, 9, 12], .split 0 [true], .split 0 [true], .clashSub [0, 2, 4, 10, 13], .split 2 [false], .clashSub [0, 1, 2, 4, 8, 12, 13, 14, 16], .clashSub [0, 2, 4, 6, 10], .split 2 [false], .clashSub [0, 1, 2, 7], .clashSub [0, 2, 3, 4, 9], .split 0 [true], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 13], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15], .clashSub [0, 2, 3, 11, 14], .split 2 [false], .split 2 [false], .split 2 [false], .clashSub [0, 3, 5, 13, 16], .clashSub [0, 1, 3, 8, 9, 14, 15, 16, 18], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15], .clashSub [0, 2, 4, 9, 10], .split 0 [false], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17], .clashSub [0, 2, 3, 10, 13], .split 2 [true], .clashSub [0, 1, 3, 10, 13], .split 0 [false], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 15, 16, 17, 19], .clashSub [0, 1, 2, 3, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 17, 18, 19, 21], .clashSub [0, 2, 3, 5, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 7], .clashSub [0, 1, 2, 3, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23], .clashSub [0, 2, 3, 5, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 25], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 17, 18, 19, 21], .clashSub [0, 1, 2, 3, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23], .split 1 [false], .clashSub [0, 1, 2, 8, 9, 19, 20, 21, 23], .clashSub [0, 2, 3, 5, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 25], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 9], .clashSub [0, 1, 2, 3, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 25], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 25], .clashSub [0, 2, 3, 5, 12, 13, 15, 16, 18, 19, 20, 21, 23, 24, 25, 27], .split 0 [false], .split 0 [false], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17], .clashSub [0, 2, 3, 10, 13], .split 2 [true], .clashSub [0, 1, 3, 10, 13], .split 0 [false], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 15, 16, 17, 19], .clashSub [0, 1, 2, 3, 6, 7, 9, 10, 12, 13, 14, 17, 18, 19, 21], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 14, 17, 18, 19, 21], .clashSub [0, 1, 3, 4, 5, 11, 12, 14, 15, 16, 19, 21], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 7], .clashSub [0, 1, 2, 3, 8, 9, 11, 12, 14, 15, 16, 19, 20, 21, 23], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 8, 9, 11, 12, 14, 15, 16, 19, 20, 21, 23], .clashSub [0, 1, 3, 4, 5, 13, 14, 16, 17, 18, 21, 23], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 17, 18, 19, 21], .clashSub [0, 1, 2, 3, 8, 9, 11, 12, 14, 15, 16, 19, 20, 21, 23], .split 1 [false], .clashSub [0, 1, 3, 4, 8, 9, 11, 12, 14, 15, 16, 19, 20, 21, 23], .clashSub [0, 1, 3, 4, 5, 13, 14, 16, 17, 18, 21, 23], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 9], .clashSub [0, 1, 2, 3, 10, 11, 13, 14, 16, 17, 18, 21, 22, 23, 25], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 10, 11, 13, 14, 16, 17, 18, 21, 22, 23, 25], .clashSub [0, 1, 3, 4, 5, 15, 16, 18, 19, 20, 23, 25], .split 0 [false], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 11, 12, 13, 15], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15, 17], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15, 17], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19], .clashSub [0, 2, 3, 12, 15], .split 2 [true], .clashSub [0, 1, 3, 12, 15], .split 0 [false], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 17, 18, 19, 21], .clashSub [0, 1, 2, 3, 6, 7, 9, 10, 12, 14, 15, 17, 19, 20, 21, 23], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 19, 20, 21, 23], .clashSub [0, 2, 3, 5, 8, 9, 11, 12, 14, 16, 17, 19, 21, 22, 23, 25], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 7], .clashSub [0, 1, 2, 3, 8, 9, 11, 12, 14, 16, 17, 19, 21, 22, 23, 25], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 8, 9, 11, 12, 14, 16, 17, 19, 21, 22, 23, 25], .clashSub [0, 2, 3, 5, 10, 11, 13, 14, 16, 18, 19, 21, 23, 24, 25, 27], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 19, 20, 21, 23], .clashSub [0, 1, 2, 3, 8, 9, 11, 12, 14, 16, 17, 19, 21, 22, 23, 25], .split 1 [false], .clashSub [0, 1, 2, 8, 9, 21, 22, 23, 25], .clashSub [0, 2, 3, 5, 10, 11, 13, 14, 16, 18, 19, 21, 23, 24, 25, 27], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 9], .clashSub [0, 1, 2, 3, 10, 11, 13, 14, 16, 18, 19, 21, 23, 24, 25, 27], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 10, 11, 13, 14, 16, 18, 19, 21, 23, 24, 25, 27], .clashSub [0, 2, 3, 5, 12, 13, 15, 16, 18, 20, 21, 23, 25, 26, 27, 29]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f (f x z) z)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0310

/-!
## dev0311
Law as stored: x = y*(x*((z*x)*(y*(z*(x*z)))))
Program (stored text, orientation law): S(z,x,h1) & S(x,z,h2) & S(z,h2,h3) => C(y,<x,<h1,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[311] (id dev0311, kind archive)
-/
namespace Cert_dev0311

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 3) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 2)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 2) (.var 0)) (.free (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 2))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 4, 5], .clash, .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 4, 5], .clashSub [1, 2, 3], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 5], .br [false, true], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [1, 2, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [1, 2, 3], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f z x) (f y (f z (f x z))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0311

/-!
## dev0312
Law as stored: x = (y*(((z*y)*y)*y))*((x*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[312] (id dev0312, kind archive)
-/
namespace Cert_dev0312

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 5)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.opq (.var 2) (.var 1)) (.var 1)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 5 [false], .split 4 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 10], .clashSub [1, 2, 7, 8, 9], .br [false, false], .br [false, true], .clashSub [1, 2, 3, 4, 6], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 2 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 9], .clashSub [1, 2, 3, 4, 6, 8, 11], .clashSub [1, 2, 3, 5, 7, 8, 10], .clashSub [1, 2, 4, 6, 7, 9], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z y) y) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0312

/-!
## dev0313
Law as stored: x = (((y*y)*y)*x)*(y*((z*w)*z))
Program (stored text, orientation law): S(z,w,h1) & S(h1,z,h2) & S(y,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[313] (id dev0313, kind archive)
-/
namespace Cert_dev0313

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 2), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 2))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.opq (.var 2) (.var 3)) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 2)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) y) x) (f y (f (f z w) z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0313

/-!
## dev0314
Law as stored: x = y*((x*(((y*x)*y)*(z*z)))*y)
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) & S(z,z,h3) => C(y,<<x,<h2,h3>>,y>,x)
Provenance: runs8/clause/rows_clause.json[314] (id dev0314, kind archive)
-/
namespace Cert_dev0314

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 2), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 4) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.var 2) (.var 2)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.opq (.var 1) (.var 0)) (.var 1)) (.opq (.var 2) (.var 2)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 3, 4, 5, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 8, 9], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 7, 9, 10], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 11, 12], .clashSub [0, 1, 2, 9, 10], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f y x) y) (f z z))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0314

/-!
## dev0315
Law as stored: x = (y*((y*(z*y))*y))*((x*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,<<y,h1>,y>,h2) => C(h2,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[315] (id dev0315, kind archive)
-/
namespace Cert_dev0315

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.node (.node (.var 1) (.var 3)) (.var 1)), (.var 4))], head := ((.var 4), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.opq (.var 1) (.free (.free (.var 1) (.opq (.var 2) (.var 1))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .split 0 [false], .clashSub [0, 2], .clashSub [1, 2, 4], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .br [false, true], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 2], .clashSub [1, 2, 4], .clashSub [2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [1, 2, 3, 4, 5], .br [false, true], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 2], .clashSub [1, 2, 4], .clashSub [2, 3, 4, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f z y)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0315

/-!
## dev0316
Law as stored: x = (y*(((z*(x*(z*y)))*y)*x))*y
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) & S(z,h2,h3) & S(h3,y,h4) => C(<y,<h4,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[316] (id dev0316, kind archive)
-/
namespace Cert_dev0316

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.node (.var 1) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.node (.var 0) (.node (.var 2) (.var 1)))) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.opq (.var 2) (.opq (.var 0) (.opq (.var 2) (.var 1)))) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 2) (.node (.var 0) (.node (.var 2) (.var 1)))))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.node (.var 2) (.var 1)))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 7, 9, 10, 11, 12, 13, 14], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17], .clashSub [0, 2, 3, 4, 6, 7, 12, 14, 15, 16, 17, 18, 19], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [1, 2, 3, 4], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 4, 7, 8, 9], .clashSub [0, 1, 2, 8, 9, 10], .clashSub [0, 1, 2, 3, 5, 6, 9, 10, 11], .clashSub [0, 1, 2, 10, 11, 12], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 6, 7], .br [false, true], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 10], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 7, 9, 10, 11, 12, 13, 14, 15, 16], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 10, 12, 13, 14, 15, 16, 17, 18, 19], .clashSub [0, 2, 3, 4, 6, 7, 12, 14, 15, 16, 17, 18, 19, 20, 21], .clashSub [0, 1, 2, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 8, 9], .br [false, false], .clashSub [0, 1, 2, 3, 4, 7, 8, 9, 10], .clashSub [0, 1, 2, 5, 6, 7, 8, 11, 12], .clashSub [0, 1, 2, 3, 5, 6, 9, 10, 11, 12], .clashSub [0, 1, 2, 7, 8, 9, 10, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z (f x (f z y))) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0316

/-!
## dev0317
Law as stored: x = y*((x*(y*((z*x)*(z*x))))*y)
Program (stored text, orientation law): S(z,x,h1) & S(z,x,h2) & S(h1,h2,h3) => C(y,<<x,<y,h3>>,y>,x)
Provenance: runs8/clause/rows_clause.json[317] (id dev0317, kind archive)
-/
namespace Cert_dev0317

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 1) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.var 2) (.var 0))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 2) (.var 0)) (.opq (.var 2) (.var 0))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [1, 2], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .br [false, true], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 1, 2, 3], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y (f (f z x) (f z x)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0317

/-!
## dev0318
Law as stored: x = (y*((y*(x*y))*x))*((y*z)*y)
Program (stored text, orientation law): S(x,y,h1) & S(y,z,h2) => C(<y,<<y,h1>,x>>,<h2,y>,x)
Provenance: runs8/clause/rows_clause.json[318] (id dev0318, kind archive)
-/
namespace Cert_dev0318

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 1) (.var 3)) (.var 0))), (.node (.var 4) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.var 0) (.var 1))) (.var 0))) (.node (.node (.var 1) (.var 2)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 1) (.opq (.var 0) (.var 1))) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.var 2)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 3 [false], .clashSub [0, 1, 5], .split 0 [false], .clashSub [0, 1, 4, 8], .clashSub [0, 3, 5, 6, 10], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6], .br [false, true], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 2, 9], .split 0 [false], .clashSub [0, 1, 5, 12], .clashSub [0, 3, 5, 7, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f x y)) x)) (f (f y z) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0318

/-!
## dev0319
Law as stored: x = (y*(x*x))*((y*(z*(y*x)))*y)
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[319] (id dev0319, kind archive)
-/
namespace Cert_dev0319

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 0)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 2) (.opq (.var 1) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 0))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f z (f y x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0319

#print axioms Cert_dev0300.model
#print axioms Cert_dev0301.model
#print axioms Cert_dev0303.model
#print axioms Cert_dev0304.model
#print axioms Cert_dev0305.model
#print axioms Cert_dev0306.model
#print axioms Cert_dev0307.model
#print axioms Cert_dev0308.model
#print axioms Cert_dev0309.model
#print axioms Cert_dev0310.model
#print axioms Cert_dev0311.model
#print axioms Cert_dev0312.model
#print axioms Cert_dev0313.model
#print axioms Cert_dev0314.model
#print axioms Cert_dev0315.model
#print axioms Cert_dev0316.model
#print axioms Cert_dev0317.model
#print axioms Cert_dev0318.model
#print axioms Cert_dev0319.model

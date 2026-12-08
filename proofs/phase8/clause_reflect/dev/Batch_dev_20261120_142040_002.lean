import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142040_002
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0041
Law as stored: x = ((((y*y)*z)*(z*(y*x)))*x)*z
Program (stored text, orientation law): S(y,y,h1) & S(y,x,h2) & S(z,h2,h3) => C(<<<h1,z>,h3>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[41] (id dev0041, kind archive)
-/
namespace Cert_dev0041

def P : Program := [{ prem := [((.var 1), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 3) (.var 2)) (.var 5)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 2) (.node (.var 1) (.var 0)))) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 1)) (.var 2)) (.opq (.var 2) (.opq (.var 1) (.var 0)))) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, true], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1], .br [false, false], .br [false, false], .clash, .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10], .clashSub [0, 1], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 6, 7, 8, 9, 10], .clashSub [0, 2, 5, 11, 12], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 11], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 5, 7, 8, 9, 10, 11], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 5, 6, 7, 8], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 6, 7, 8, 9, 11, 12], .clashSub [0, 2, 3, 4, 5, 13, 14], .clashSub [0, 2, 4, 12, 13], .clashSub [0, 1], .clashSub [0, 1, 2, 7, 8, 9, 10], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) z) (f z (f y x))) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0041

/-!
## dev0042
Law as stored: x = ((y*(z*w))*w)*(x*(w*(w*w)))
Program (stored text, orientation law): S(z,w,h1) & S(y,h1,h2) & S(h2,w,h3) => C(h3,<x,<w,<w,w>>>,x)
Provenance: runs8/clause/rows_clause.json[42] (id dev0042, kind archive)
-/
namespace Cert_dev0042

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 5), (.var 3), (.var 6))], head := ((.var 6), (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 2) (.var 3))) (.var 3)) (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))))
def m0 : MTm := (.opq (.opq (.var 1) (.opq (.var 2) (.var 3))) (.var 3))
def m1 : MTm := (.free (.var 0) (.free (.var 3) (.free (.var 3) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 3))))), (.var (.opq (.node (.node (.var 1) (.node (.var 2) (.var 3))) (.var 3))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f z w)) w) (f x (f w (f w w))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0042

/-!
## dev0043
Law as stored: x = (y*(x*x))*((y*((z*w)*z))*y)
Program (stored text, orientation law): S(z,w,h1) & S(y,<h1,z>,h2) & S(h2,y,h3) => C(<y,<x,x>>,h3,x)
Provenance: runs8/clause/rows_clause.json[43] (id dev0043, kind archive)
-/
namespace Cert_dev0043

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.node (.var 4) (.var 2)), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 2))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.opq (.opq (.var 1) (.free (.opq (.var 2) (.var 3)) (.var 2))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 2))))), (.var (.opq (.node (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 2))) (.var 1))))]
def I : List Ins := [.split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 2, 3, 5, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 3, 7, 8], .clashSub [0, 2, 3, 5, 9, 10], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5], .clashSub [0, 3, 4], .split 0 [true], .clashSub [0, 1, 3, 6, 7], .split 2 [false], .clashSub [0, 1, 2, 4, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 5, 6, 7, 9, 11], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7], .clashSub [0, 3, 4, 6], .split 0 [true], .clashSub [0, 1, 3, 8, 9], .split 2 [false], .clashSub [0, 1, 2, 4, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 5, 6, 7, 9, 11], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 5, 6, 7, 8], .br [false, false], .br [false, true], .clashSub [1, 3, 4, 5], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 5, 7, 8, 9, 10], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .br [false, false], .br [false, true], .clashSub [1, 3, 4, 5, 6], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 5, 7, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f y (f (f z w) z)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0043

/-!
## dev0044
Law as stored: x = ((y*x)*(x*x))*((y*(y*z))*y)
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) & S(y,h2,h3) => C(<h1,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[44] (id dev0044, kind archive)
-/
namespace Cert_dev0044

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 3) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 0)) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)))
def m0 : MTm := (.free (.opq (.var 1) (.var 0)) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .split 0 [true], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 2, 3, 5, 7, 8, 9], .br [false, false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .split 4 [false], .clashSub [0, 1, 5, 8, 9, 10], .clashSub [0, 2, 3, 7, 10, 11, 12], .split 0 [true], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 2, 3, 5, 7, 8, 9], .br [false, false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .split 4 [false], .clashSub [0, 1, 5, 8, 9, 10], .clashSub [0, 2, 3, 7, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y x) (f x x)) (f (f y (f y z)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0044

/-!
## dev0045
Law as stored: x = (y*((z*(z*w))*y))*((x*x)*y)
Program (stored text, orientation law): S(z,w,h1) & S(z,h1,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[45] (id dev0045, kind archive)
-/
namespace Cert_dev0045

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.node (.var 1) (.var 6)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 2) (.node (.var 2) (.var 3))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.var 2) (.opq (.var 2) (.var 3))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 2) (.node (.var 2) (.var 3))))), (.var (.opq (.node (.node (.var 2) (.node (.var 2) (.var 3))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f z (f z w)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0045

/-!
## dev0047
Law as stored: x = (((y*y)*y)*x)*(y*(z*(w*z)))
Program (stored text, orientation law): S(w,z,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[47] (id dev0047, kind archive)
-/
namespace Cert_dev0047

def P : Program := [{ prem := [((.var 3), (.var 2), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 2)))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.var 2) (.opq (.var 3) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 2))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 2))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) y) x) (f y (f z (f w z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0047

/-!
## dev0048
Law as stored: x = (y*(x*x))*((y*((z*w)*w))*y)
Program (stored text, orientation law): S(z,w,h1) & S(h1,w,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[48] (id dev0048, kind archive)
-/
namespace Cert_dev0048

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 6) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 3))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.opq (.var 2) (.var 3)) (.var 3))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 3)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, true], .br [false, false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f y (f (f z w) w)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0048

/-!
## dev0049
Law as stored: x = (y*z)*(x*((z*(x*z))*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) & S(z,h2,h3) => C(h1,<x,<h3,<z,z>>>,x)
Provenance: runs8/clause/rows_clause.json[49] (id dev0049, kind archive)
-/
namespace Cert_dev0049

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 3), (.node (.var 0) (.node (.var 5) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 2) (.opq (.var 0) (.var 2))) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 0 [false], .clash, .clashSub [1, 2, 3, 4], .split 1 [true], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 5, 6], .clashSub [1, 2, 3, 4, 7, 8], .split 1 [false], .split 1 [true], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f (f z (f x z)) (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0049

/-!
## dev0050
Law as stored: x = (y*(((x*z)*x)*y))*((x*x)*y)
Program (stored text, orientation law): S(x,z,h1) & S(x,x,h2) & S(h2,y,h3) => C(<y,<<h1,x>,y>>,h3,x)
Provenance: runs8/clause/rows_clause.json[50] (id dev0050, kind archive)
-/
namespace Cert_dev0050

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 0)) (.var 1))), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 2)) (.var 0)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 0) (.var 2)) (.var 0)) (.var 1)))
def m1 : MTm := (.opq (.opq (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clash, .split 1 [true], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1], .clashSub [0, 2, 3, 5, 6, 7, 8], .br [false, true], .br [false, true], .clashSub [1, 3], .split 2 [false], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 1], .clashSub [0, 2, 3, 5, 7, 8], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 1], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1], .clashSub [0, 2, 3, 5, 6, 7, 8], .br [false, true], .br [false, true], .clashSub [1, 3], .split 2 [false], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 1], .clashSub [0, 2, 3, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f x z) x) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0050

/-!
## dev0051
Law as stored: x = (y*(z*y))*((x*((y*x)*y))*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) => C(<y,h1>,<<x,<h2,y>>,y>,x)
Provenance: runs8/clause/rows_clause.json[51] (id dev0051, kind archive)
-/
namespace Cert_dev0051

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.var 1) (.var 3)), (.node (.node (.var 0) (.node (.var 4) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.var 0) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 1) (.var 0)) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 5, 6, 7], .split 2 [false], .clashSub [0, 2, 4], .split 1 [false], .clashSub [0, 2, 5, 7], .clashSub [1, 4, 5, 7, 9], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 4], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 7], .split 2 [false], .clashSub [0, 2, 5, 10], .clashSub [1, 4, 5, 7, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z y)) (f (f x (f (f y x) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0051

/-!
## dev0052
Law as stored: x = (y*(x*x))*((y*(y*(y*z)))*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[52] (id dev0052, kind archive)
-/
namespace Cert_dev0052

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 1) (.node (.var 1) (.var 2)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 1) (.var 2)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 1) (.var 2))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .split 5 [false], .split 4 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10], .clashSub [0, 2, 7, 8, 9], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 8], .clashSub [0, 2, 3, 4, 7, 8, 10], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 2, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f y (f y z))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0052

/-!
## dev0054
Law as stored: x = (((y*y)*y)*x)*(y*((z*y)*w))
Program (stored text, orientation law): S(z,y,h1) & S(h1,w,h2) & S(y,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[54] (id dev0054, kind archive)
-/
namespace Cert_dev0054

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 3))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.opq (.var 2) (.var 1)) (.var 3)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 3)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) y) x) (f y (f (f z y) w)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0054

/-!
## dev0055
Law as stored: x = (((y*y)*y)*x)*((y*x)*(y*z))
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) => C(<<<y,y>,y>,x>,<h1,h2>,x)
Provenance: runs8/clause/rows_clause.json[55] (id dev0055, kind archive)
-/
namespace Cert_dev0055

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.node (.var 3) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.var 2))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.free (.opq (.var 1) (.var 0)) (.opq (.var 1) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [0, 2, 3, 4], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 3, 5], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f (f y x) (f y z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0055

/-!
## dev0056
Law as stored: x = (((y*y)*y)*x)*(y*((y*z)*y))
Program (stored text, orientation law): S(y,y,h1) & S(y,z,h2) => C(<<h1,y>,x>,<y,<h2,y>>,x)
Provenance: runs8/clause/rows_clause.json[56] (id dev0056, kind archive)
-/
namespace Cert_dev0056

def P : Program := [{ prem := [((.var 1), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.var 3) (.var 1)) (.var 0)), (.node (.var 1) (.node (.var 4) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.free (.var 1) (.free (.opq (.var 1) (.var 2)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, true], .clash, .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 4, 5, 6, 7], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .clashSub [0, 1], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f y (f (f y z) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0056

/-!
## dev0057
Law as stored: x = (y*((((x*z)*(x*z))*y)*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(x,z,h2) & S(<h1,h2>,y,h3) => C(<y,<h3,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[57] (id dev0057, kind archive)
-/
namespace Cert_dev0057

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.node (.var 3) (.var 4)), (.var 1), (.var 5))], head := ((.node (.var 1) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 2))) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.free (.opq (.var 0) (.var 2)) (.opq (.var 0) (.var 2))) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 2))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .split 5 [false], .clashSub [0, 4, 6], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 11], .clashSub [0, 2, 3, 4, 9, 11], .clashSub [0, 1, 2, 4, 5, 6, 8], .clashSub [0, 1, 3], .br [true, false], .clashSub [0, 1, 2], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 9, 10], .clashSub [0, 1, 2, 4, 5, 6, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f x z) (f x z)) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0057

/-!
## dev0059
Law as stored: x = (y*(((y*(y*x))*x)*y))*(z*z)
Program (stored text, orientation law): S(y,x,h1) & S(y,h1,h2) => C(<y,<<h2,x>,y>>,<z,z>,x)
Provenance: runs8/clause/rows_clause.json[59] (id dev0059, kind archive)
-/
namespace Cert_dev0059

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 4) (.var 0)) (.var 1))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.node (.var 1) (.var 0))) (.var 0)) (.var 1))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 0))) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 3, 4, 5], .clashSub [1, 4], .clashSub [1, 2, 3, 6, 7], .clashSub [0, 1], .br [false, false], .clashSub [0, 2, 3, 4], .clashSub [1, 5], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 7], .clashSub [1, 2, 3, 4, 5, 9], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y (f y x)) x) y)) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0059

#print axioms Cert_dev0041.model
#print axioms Cert_dev0042.model
#print axioms Cert_dev0043.model
#print axioms Cert_dev0044.model
#print axioms Cert_dev0045.model
#print axioms Cert_dev0047.model
#print axioms Cert_dev0048.model
#print axioms Cert_dev0049.model
#print axioms Cert_dev0050.model
#print axioms Cert_dev0051.model
#print axioms Cert_dev0052.model
#print axioms Cert_dev0054.model
#print axioms Cert_dev0055.model
#print axioms Cert_dev0056.model
#print axioms Cert_dev0057.model
#print axioms Cert_dev0059.model

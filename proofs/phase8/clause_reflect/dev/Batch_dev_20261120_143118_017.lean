import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_143118_017
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0340
Law as stored: x = (((((y*x)*y)*z)*x)*(z*x))*z
Program (stored text, orientation law): S(y,x,h1) & S(z,x,h2) => C(<<<<h1,y>,z>,x>,h2>,z,x)
Provenance: runs8/clause/rows_clause.json[340] (id dev0340, kind archive)
-/
namespace Cert_dev0340

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 0), (.var 4))], head := ((.node (.node (.node (.node (.var 3) (.var 1)) (.var 2)) (.var 0)) (.var 4)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 2)) (.var 0)) (.node (.var 2) (.var 0))) (.var 2))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.var 2)) (.var 0)) (.opq (.var 2) (.var 0)))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 1, 3, 6, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) y) z) x) (f z x)) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0340

/-!
## dev0341
Law as stored: x = ((y*(y*z))*w)*(x*(w*(w*w)))
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(h2,w,h3) => C(h3,<x,<w,<w,w>>>,x)
Provenance: runs8/clause/rows_clause.json[341] (id dev0341, kind archive)
-/
namespace Cert_dev0341

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 5), (.var 3), (.var 6))], head := ((.var 6), (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 3)) (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))))
def m0 : MTm := (.opq (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 3))
def m1 : MTm := (.free (.var 0) (.free (.var 3) (.free (.var 3) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 3))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f y z)) w) (f x (f w (f w w))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0341

/-!
## dev0342
Law as stored: x = y*(x*(x*(y*(((z*y)*y)*z))))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(y,<x,<x,<y,<h2,z>>>>,x)
Provenance: runs8/clause/rows_clause.json[342] (id dev0342, kind archive)
-/
namespace Cert_dev0342

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.var 4) (.var 2))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.free (.opq (.opq (.var 2) (.var 1)) (.var 1)) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clash, .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .clash, .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f (f (f z y) y) z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0342

/-!
## dev0343
Law as stored: x = (y*(x*x))*((y*((z*y)*w))*y)
Program (stored text, orientation law): S(z,y,h1) & S(h1,w,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[343] (id dev0343, kind archive)
-/
namespace Cert_dev0343

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 6) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 3))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.opq (.var 2) (.var 1)) (.var 3))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 3)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f y (f (f z y) w)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0343

/-!
## dev0344
Law as stored: x = y*((x*((x*y)*(z*(z*x))))*y)
Program (stored text, orientation law): S(x,y,h1) & S(z,x,h2) & S(z,h2,h3) & S(h1,h3,h4) => C(y,<<x,h4>,y>,x)
Provenance: runs8/clause/rows_clause.json[344] (id dev0344, kind archive)
-/
namespace Cert_dev0344

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 3), (.var 5), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 6)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.var 2) (.var 0))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 0) (.var 1)) (.opq (.var 2) (.opq (.var 2) (.var 0))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.var 2) (.var 0))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6], .split 0 [false], .split 2 [false], .clashSub [0, 1, 4, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 8, 9, 10], .clashSub [0, 1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [1, 2, 4, 5, 6, 7, 9], .clashSub [0, 1, 4, 5, 6, 7, 8], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 8], .clashSub [1, 2, 3, 4, 5, 6, 7], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 8], .clashSub [1, 2, 3, 4, 6, 7], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 3, 10], .clashSub [1, 2, 3, 5, 6, 8, 9], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 7, 8], .split 0 [true], .split 2 [false], .clashSub [0, 1, 4, 5, 6], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 9, 10, 11], .clashSub [0, 1, 2, 3, 5, 6, 8], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8], .clashSub [1, 2, 4, 5, 7, 8, 10], .clashSub [0, 1, 8, 9, 10, 11, 12, 13], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 4, 6, 7, 10, 11, 12], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 10, 11, 14, 15, 16], .clashSub [0, 1, 2, 3, 5, 6, 7, 10, 12, 16, 17, 18], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 12, 13, 16, 17, 18], .clashSub [1, 2, 4, 5, 7, 8, 9, 12, 14, 18, 19, 20], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 12, 13, 16, 17, 18], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 18, 19, 20], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 14, 15, 18, 19, 20], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 21, 22], .split 0 [false], .split 2 [false], .clashSub [0, 1, 6, 8, 9, 12, 13, 14], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 12, 13, 16, 17, 18], .clashSub [0, 1, 2, 3, 5, 6, 7, 12, 14, 18, 19, 20], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 14, 15, 18, 19, 20], .clashSub [1, 2, 4, 5, 7, 8, 9, 14, 16, 20, 21, 22], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 5 [false], .split 1 [false], .split 3 [false], .clashSub [0, 1, 6, 8, 9, 12, 13, 14], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 12, 13, 16, 17, 18], .clashSub [0, 1, 2, 3, 5, 6, 7, 12, 14, 18, 19, 20], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 14, 15, 18, 19, 20], .clashSub [1, 2, 4, 5, 7, 8, 9, 14, 16, 20, 21, 22], .split 0 [false], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [1, 2, 3, 4, 8, 9, 10], .clashSub [0, 1, 11, 12, 13, 14, 15, 16], .clashSub [0, 1, 3, 4, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 11, 12], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [0, 1, 2, 11, 12], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 11, 12], .clashSub [0, 1, 2, 4, 5, 7, 8, 10], .clashSub [0, 1, 2, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f x y) (f z (f z x)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0344

/-!
## dev0345
Law as stored: x = (((y*y)*y)*x)*(y*((x*y)*z))
Program (stored text, orientation law): S(x,y,h1) & S(h1,z,h2) & S(y,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[345] (id dev0345, kind archive)
-/
namespace Cert_dev0345

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 2))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.opq (.var 0) (.var 1)) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 2)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f y (f (f x y) z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0345

/-!
## dev0346
Law as stored: x = (y*((((y*z)*(z*x))*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(z,x,h2) & S(h1,h2,h3) => C(<y,<<h3,y>,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[346] (id dev0346, kind archive)
-/
namespace Cert_dev0346

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 5) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 0))) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.opq (.var 1) (.var 2)) (.opq (.var 2) (.var 0))) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 2, 3, 7], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 7, 9], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 9, 11], .clashSub [0, 2, 3, 4, 6, 8, 11, 13], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 9, 11], .clashSub [0, 1, 3, 4, 6, 8, 11, 13], .clashSub [0, 1, 3, 4, 7, 10, 12], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 6, 7], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 11], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 13], .clashSub [0, 3, 4, 6, 7, 9, 11, 12, 13, 14, 15, 16], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7, 13], .clashSub [0, 1, 3, 4, 6, 7, 9, 15], .clashSub [0, 1, 3, 4, 6, 8, 14], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 5, 6, 8, 9], .clashSub [0, 1, 2, 6, 7, 9, 10], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 7, 8, 10, 11], .clashSub [0, 1, 2, 8, 9, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f y z) (f z x)) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0346

/-!
## dev0347
Law as stored: x = (y*y)*(((y*z)*(x*x))*(z*y))
Program (stored text, orientation law): S(y,z,h1) & S(z,y,h2) => C(<y,y>,<<h1,<x,x>>,h2>,x)
Provenance: runs8/clause/rows_clause.json[347] (id dev0347, kind archive)
-/
namespace Cert_dev0347

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 3) (.node (.var 0) (.var 0))) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 0))) (.node (.var 2) (.var 1))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.free (.var 0) (.var 0))) (.opq (.var 2) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 0 [true], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5], .clashSub [1, 2, 3, 5, 7], .split 0 [false], .clashSub [0, 2, 3, 5, 7], .clashSub [1, 2, 3, 6, 7, 8, 9, 10, 11, 13, 14], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 0 [true], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5], .clashSub [1, 2, 3, 5, 7], .split 0 [false], .clashSub [0, 2, 3, 5, 7], .clashSub [1, 2, 3, 6, 7, 8, 9, 10, 11, 13, 14], .br [false, true], .split 0 [true], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10, 12], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10, 11], .split 1 [false], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 14], .clashSub [1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 14, 16], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 8], .clashSub [1, 2, 3, 6, 10], .split 0 [false], .clashSub [0, 2, 3, 6, 10], .split 1 [false], .clashSub [0, 2, 3, 4, 8, 9, 13, 14], .clashSub [1, 2, 4, 5, 10, 11, 15, 16]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f (f y z) (f x x)) (f z y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0347

/-!
## dev0348
Law as stored: x = (y*((x*x)*y))*(((y*z)*y)*z)
Program (stored text, orientation law): S(y,z,h1) => C(<y,<<x,x>,y>>,<<h1,y>,z>,x)
Provenance: runs8/clause/rows_clause.json[348] (id dev0348, kind archive)
-/
namespace Cert_dev0348

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 1))), (.node (.node (.var 3) (.var 1)) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 1))) (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 0) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .clashSub [0, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 4], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x x) y)) (f (f (f y z) y) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0348

/-!
## dev0349
Law as stored: x = (((y*z)*x)*w)*(x*(w*(w*w)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) & S(h2,w,h3) => C(h3,<x,<w,<w,w>>>,x)
Provenance: runs8/clause/rows_clause.json[349] (id dev0349, kind archive)
-/
namespace Cert_dev0349

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 0), (.var 5)), ((.var 5), (.var 3), (.var 6))], head := ((.var 6), (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.var 3)) (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))))
def m0 : MTm := (.opq (.opq (.opq (.var 1) (.var 2)) (.var 0)) (.var 3))
def m1 : MTm := (.free (.var 0) (.free (.var 3) (.free (.var 3) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.var 3))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y z) x) w) (f x (f w (f w w))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0349

/-!
## dev0350
Law as stored: x = (((y*z)*w)*z)*(x*(z*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,w,h2) & S(h2,z,h3) => C(h3,<x,<z,<z,z>>>,x)
Provenance: runs8/clause/rows_clause.json[350] (id dev0350, kind archive)
-/
namespace Cert_dev0350

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 5), (.var 2), (.var 6))], head := ((.var 6), (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 3)) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.opq (.opq (.var 1) (.var 2)) (.var 3)) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 3)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 3)) (.var 2))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y z) w) z) (f x (f z (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0350

/-!
## dev0351
Law as stored: x = y*(x*(x*(y*((z*(y*z))*z))))
Program (stored text, orientation law): S(y,z,h1) & S(z,h1,h2) => C(y,<x,<x,<y,<h2,z>>>>,x)
Provenance: runs8/clause/rows_clause.json[351] (id dev0351, kind archive)
-/
namespace Cert_dev0351

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.var 4) (.var 2))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.node (.var 1) (.var 2))) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.free (.opq (.var 2) (.opq (.var 1) (.var 2))) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clash, .clashSub [1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f (f z (f y z)) z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0351

/-!
## dev0352
Law as stored: x = ((((y*(z*(z*y)))*z)*x)*x)*z
Program (stored text, orientation law): S(z,y,h1) & S(z,h1,h2) => C(<<<<y,h2>,z>,x>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[352] (id dev0352, kind archive)
-/
namespace Cert_dev0352

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 4)) (.var 2)) (.var 0)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.node (.var 2) (.var 1)))) (.var 2)) (.var 0)) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.opq (.var 2) (.opq (.var 2) (.var 1)))) (.var 2)) (.var 0)) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clash, .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z (f z y))) z) x) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0352

#print axioms Cert_dev0340.model
#print axioms Cert_dev0341.model
#print axioms Cert_dev0342.model
#print axioms Cert_dev0343.model
#print axioms Cert_dev0344.model
#print axioms Cert_dev0345.model
#print axioms Cert_dev0346.model
#print axioms Cert_dev0347.model
#print axioms Cert_dev0348.model
#print axioms Cert_dev0349.model
#print axioms Cert_dev0350.model
#print axioms Cert_dev0351.model
#print axioms Cert_dev0352.model

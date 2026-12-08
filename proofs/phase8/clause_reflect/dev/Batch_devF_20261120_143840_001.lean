import ClauseReflectF
open ClauseReflect

/-!
# devF batch Batch_devF_20261120_143840_001
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0171
Law as stored: x = ((y*x)*(((z*z)*y)*(y*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(z,z,h2) & S(y,x,h3) => C(<h1,<<h2,y>,h3>>,y,x)
Provenance: runs8/clause/rows_clause.json[171] (id dev0171, kind archive)
-/
namespace Cert_dev0171

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 2), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.var 3) (.node (.node (.var 4) (.var 1)) (.var 5))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 0)) (.node (.node (.node (.var 2) (.var 2)) (.var 1)) (.node (.var 1) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 0)) (.free (.free (.opq (.var 2) (.var 2)) (.var 1)) (.opq (.var 1) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 0 [true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .br [false, true], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 3, 5, 8], .clashSub [1, 2], .br [false, true], .split 0 [true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .br [true, false], .split 0 [false], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 3, 6, 8], .split 1 [false], .split 3 [false], .split 5 [false], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 11, 12, 13, 14], .clashSub [0, 1, 3, 8, 9, 13, 15, 16], .clashSub [0, 1, 3, 7, 12, 13], .split 0 [true], .split 1 [false], .clashSub [0, 1, 2, 3, 8, 13, 16], .clashSub [0, 1, 3, 10, 11, 15, 17, 18], .split 1 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 5, 12, 13, 17, 19, 20], .clashSub [0, 1, 3, 5, 7, 14, 15, 19, 21, 22], .split 2 [false], .clashSub [0, 1, 2, 6, 7, 8, 9, 14, 15, 19, 21, 22], .clashSub [0, 1, 3, 4, 8, 9, 10, 11, 16, 17, 21, 23, 24], .clashSub [0, 1], .clashSub [0, 1], .clashSub [0, 1], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [1, 2]]
def IF : List EIns := [.split 1 [false], .split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 4 [false], .split 0 [false], .clash, .clash, .same, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y x) (f (f (f z z) y) (f y x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0171

/-!
## dev0180
Law as stored: x = (y*(x*x))*((y*(y*(z*y)))*y)
Program (stored text, orientation law): S(y,<x,x>,h1) & S(z,y,h2) & S(y,h2,h3) => C(h1,<<y,h3>,y>,x)
Provenance: runs8/clause/rows_clause.json[180] (id dev0180, kind archive)
-/
namespace Cert_dev0180

def P : Program := [{ prem := [((.var 1), (.node (.var 0) (.var 0)), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.var 3), (.node (.node (.var 1) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 1)))) (.var 1)))
def m0 : MTm := (.opq (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.free (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0))))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [1], .br [false, true], .br [false, false], .br [false, true], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1], .br [false, false], .split 2 [true], .clashSub [0, 2, 3, 6], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 3, 4, 6, 8, 9, 12], .clashSub [1], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 9], .clashSub [1], .clashSub [1], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1], .clashSub [2, 3]]
def IF : List EIns := [.split 0 [false], .split 2 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f y (f z y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0180

/-!
## dev0189
Law as stored: x = (y*(z*y))*(((x*(y*x))*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) & S(<x,h2>,x,h3) => C(<y,h1>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[189] (id dev0189, kind archive)
-/
namespace Cert_dev0189

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.node (.var 0) (.var 4)), (.var 0), (.var 5))], head := ((.node (.var 1) (.var 3)), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.opq (.free (.var 0) (.opq (.var 1) (.var 0))) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .split 5 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .br [false, true], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1], .clashSub [1, 2, 3], .split 5 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .br [false, true], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .split 2 [false], .split 4 [false], .split 0 [true], .split 2 [true], .clashSub [0, 1, 2, 5, 10], .split 0 [true], .clashSub [0, 1, 2, 4, 5, 8, 13], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 7, 8, 11, 16], .clashSub [0, 1], .split 2 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 8, 13], .clashSub [0, 1, 3, 5, 7, 10, 15], .clashSub [0, 1], .clashSub [0, 1], .clashSub [0, 1]]
def IF : List EIns := [.split 2 [false], .split 4 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z y)) (f (f (f x (f y x)) x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0189

/-!
## dev0208
Law as stored: x = ((((y*y)*z)*(z*x))*(x*y))*z
Program (stored text, orientation law): S(z,x,h1) & S(x,y,h2) => C(<<<<y,y>,z>,h1>,h2>,z,x)
Provenance: runs8/clause/rows_clause.json[208] (id dev0208, kind archive)
-/
namespace Cert_dev0208

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 3)) (.var 4)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 2) (.var 0))) (.node (.var 0) (.var 1))) (.var 2))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.opq (.var 2) (.var 0))) (.opq (.var 0) (.var 1)))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 4, 5, 7, 9], .split 0 [true], .clashSub [0, 1, 2, 4, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 9], .clashSub [0, 1, 4, 5, 9, 11], .br [false, false], .split 0 [true], .split 0 [false], .clash, .clashSub [0, 1, 3, 4, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 7, 8], .clashSub [0, 1, 3, 5, 6, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .split 1 [true], .clashSub [0, 1, 4, 5, 6, 7, 8, 9], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 10, 11, 12], .clashSub [0, 1, 4, 5, 7, 12, 14, 15], .clashSub [0, 1, 4, 5, 6, 9, 10, 11, 12, 13, 14], .split 0 [true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 1, 3, 4, 9, 10], .split 0 [false], .clashSub [0, 1, 3, 4, 9, 10], .clashSub [0, 1, 3, 5, 6, 11, 12], .br [false, false], .clashSub [0, 1, 2, 3, 7, 8], .split 0 [true], .clashSub [0, 1, 4, 5, 6, 8, 9, 10, 11], .split 0 [false], .clashSub [0, 1, 3, 4, 7, 8, 9, 11, 12, 13, 14], .clashSub [0, 1, 3, 5, 6, 9, 10, 11, 13, 14, 15, 16]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) z) (f z x)) (f x y)) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0208

/-!
## dev0212
Law as stored: x = (y*(((z*z)*(y*x))*(x*y)))*y
Program (stored text, orientation law): S(y,x,h1) & S(x,y,h2) => C(<y,<<<z,z>,h1>,h2>>,y,x)
Provenance: runs8/clause/rows_clause.json[212] (id dev0212, kind archive)
-/
namespace Cert_dev0212

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.var 1) (.node (.node (.node (.var 2) (.var 2)) (.var 3)) (.var 4))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 2)) (.node (.var 1) (.var 0))) (.node (.var 0) (.var 1)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.var 2) (.var 2)) (.opq (.var 1) (.var 0))) (.opq (.var 0) (.var 1))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .split 0 [false], .clashSub [0, 1, 4], .split 0 [false], .clashSub [0, 4, 7], .clashSub [0, 1, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 4, 5, 6, 7, 8], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 8, 9, 10, 11], .clashSub [0, 1, 4, 5, 6, 7, 10, 11, 12, 13], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 8, 10, 11], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10, 12, 13], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 2, 6, 7], .split 0 [false], .clashSub [0, 1, 6], .split 0 [false], .clashSub [0, 4, 9], .clashSub [0, 1, 3, 4], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 5, 6]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z z) (f y x)) (f x y))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0212

/-!
## dev0224
Law as stored: x = (y*(((y*z)*y)*y))*((x*x)*y)
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) & S(<x,x>,y,h3) => C(<y,<h2,y>>,h3,x)
Provenance: runs8/clause/rows_clause.json[224] (id dev0224, kind archive)
-/
namespace Cert_dev0224

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.node (.var 0) (.var 0)), (.var 1), (.var 5))], head := ((.node (.var 1) (.node (.var 4) (.var 1))), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)))
def m1 : MTm := (.opq (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0], .br [false, true], .clashSub [1, 3], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [0], .br [false, false], .split 1 [true], .clashSub [0, 1, 3, 5], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 3, 5, 6, 7, 9, 11], .clashSub [0], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [0], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0], .br [false, true], .clashSub [1, 3], .split 2 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 8], .clashSub [0], .clashSub [0], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [0], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0], .br [false, true], .clashSub [1, 3]]
def IF : List EIns := [.split 2 [false], .split 4 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y z) y) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0224

/-!
## dev0228
Law as stored: x = (y*y)*((z*((z*(x*z))*x))*z)
Program (stored text, orientation law): S(x,z,h1) & S(z,h1,h2) & S(h2,x,h3) => C(<y,y>,<<z,h3>,z>,x)
Provenance: runs8/clause/rows_clause.json[228] (id dev0228, kind archive)
-/
namespace Cert_dev0228

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 2) (.var 5)) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.var 0))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 2) (.opq (.opq (.var 2) (.opq (.var 0) (.var 2))) (.var 0))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 3, 4], .split 0 [true], .clashSub [0, 2, 4, 6, 7, 8, 9], .split 2 [false], .clashSub [0, 2, 3, 5, 7, 9, 10, 11, 12], .clashSub [1, 5, 11, 12, 13, 14], .clashSub [1, 3, 4, 5, 6], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4], .br [false, true], .split 3 [false], .split 3 [false], .split 3 [false], .clashSub [0, 4, 5, 6, 8, 9], .clashSub [0, 3, 4], .clashSub [1, 3, 5, 6, 7, 9, 10], .clashSub [1, 7, 8, 9], .clashSub [1, 5], .split 3 [false], .split 4 [false], .split 3 [false], .clashSub [0, 1, 5, 8, 9], .clashSub [1, 3, 4, 7, 10, 11], .clashSub [1, 5, 7], .clashSub [1, 7, 8, 9], .br [false, true], .br [false, true], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4], .clashSub [2, 5], .clashSub [1, 5]]
def IF : List EIns := [.split 0 [false], .split 1 [false], .split 3 [false], .same, .split 1 [false], .split 1 [true], .clash, .split 0 [false], .split 1 [false], .split 0 [false], .clash, .clash, .clash, .clash, .clash, .split 0 [true], .clash, .split 0 [false], .split 1 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 0 [false], .split 0 [false], .split 1 [false], .split 1 [false], .same, .split 0 [false], .clash, .clash, .clash, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f z (f (f z (f x z)) x)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0228

/-!
## dev0229
Law as stored: x = (y*((x*x)*y))*(((y*z)*y)*z)
Program (stored text, orientation law): S(x,x,h1) & S(y,z,h2) => C(<y,<h1,y>>,<<h2,y>,z>,x)
Provenance: runs8/clause/rows_clause.json[229] (id dev0229, kind archive)
-/
namespace Cert_dev0229

def P : Program := [{ prem := [((.var 0), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.var 3) (.var 1))), (.node (.node (.var 4) (.var 1)) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 1))) (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.var 0) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, true], .clashSub [0, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 2, 4], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2]]
def IF : List EIns := [.split 0 [false], .split 1 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x x) y)) (f (f (f y z) y) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0229

/-!
## dev0234
Law as stored: x = (y*(x*x))*((y*((y*z)*y))*y)
Program (stored text, orientation law): S(x,x,h1) & S(y,z,h2) & S(h2,y,h3) => C(<y,h1>,<<y,h3>,y>,x)
Provenance: runs8/clause/rows_clause.json[234] (id dev0234, kind archive)
-/
namespace Cert_dev0234

def P : Program := [{ prem := [((.var 0), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 3)), (.node (.node (.var 1) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 0) (.var 0)))
def m1 : MTm := (.free (.free (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, true], .clashSub [1, 2], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [1, 2]]
def IF : List EIns := [.split 0 [false], .split 2 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f (f y z) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0234

/-!
## dev0240
Law as stored: x = (y*((x*((y*x)*y))*y))*(z*z)
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) & S(x,h2,h3) => C(<y,<h3,y>>,<z,z>,x)
Provenance: runs8/clause/rows_clause.json[240] (id dev0240, kind archive)
-/
namespace Cert_dev0240

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 5) (.var 1))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 1))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.var 0) (.opq (.opq (.var 1) (.var 0)) (.var 1))) (.var 1)))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.node (.var 1) (.var 0)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [1, 3, 4], .split 0 [true], .clashSub [0, 1, 4, 5, 7, 8, 9], .split 2 [false], .clashSub [0, 1, 3, 4, 7, 8, 10, 11, 12], .clashSub [0, 5, 10, 12, 13, 14], .clashSub [0, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [2, 3, 4], .br [false, true], .split 3 [false], .split 3 [false], .split 3 [false], .clashSub [0, 3, 5, 6, 7, 9], .clashSub [1, 3, 4], .clashSub [0, 3, 4, 6, 7, 8, 10], .clashSub [0, 7, 8, 9], .clashSub [1, 2, 3, 5, 7], .clashSub [0, 1], .split 3 [false], .split 4 [false], .split 3 [false], .clashSub [0, 1, 4, 7, 9], .clashSub [0, 3, 4, 6, 9, 11], .clashSub [0, 6, 7], .clashSub [0, 7, 8, 9], .br [false, true], .br [false, true], .clashSub [1, 5], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 6], .clashSub [2, 4]]
def IF : List EIns := [.split 0 [false], .split 1 [false], .split 3 [false], .same, .split 1 [false], .split 1 [true], .clash, .split 0 [false], .split 1 [false], .split 0 [false], .clash, .clash, .clash, .clash, .clash, .split 0 [true], .clash, .split 0 [false], .split 1 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 0 [false], .split 0 [false], .split 1 [false], .split 1 [false], .same, .split 0 [false], .clash, .clash, .clash, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x (f (f y x) y)) y)) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0240

/-!
## dev0256
Law as stored: x = (y*(x*((x*y)*x)))*((y*z)*y)
Program (stored text, orientation law): S(x,y,h1) & S(x,<h1,x>,h2) & S(y,z,h3) => C(<y,h2>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[256] (id dev0256, kind archive)
-/
namespace Cert_dev0256

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.node (.var 3) (.var 0)), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.var 1) (.var 4)), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.var 0)))) (.node (.node (.var 1) (.var 2)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 0) (.free (.opq (.var 0) (.var 1)) (.var 0))))
def m1 : MTm := (.free (.opq (.var 1) (.var 2)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.var 0))))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .br [false, true], .clash, .br [false, false], .clashSub [0, 1, 2], .split 4 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 2, 3], .split 4 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .br [false, true], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1], .br [false, true], .clashSub [0, 1, 2], .split 1 [false], .split 3 [false], .split 1 [false], .split 1 [false], .split 1 [true], .split 0 [true], .clashSub [0, 1, 5, 7, 14], .split 2 [true], .clashSub [0, 1, 2, 4, 8, 10, 17], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 11, 13, 20], .clashSub [0, 1], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 8, 10, 17], .clashSub [0, 1, 3, 4, 10, 12, 19], .clashSub [0, 1], .split 1 [true], .split 0 [true], .clashSub [0, 1, 7, 9, 16], .split 2 [true], .clashSub [0, 1, 2, 4, 10, 12, 19], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 13, 15, 22], .clashSub [0, 1], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 10, 12, 19], .clashSub [0, 1, 3, 4, 12, 14, 21], .clashSub [0, 1], .split 1 [false], .split 1 [true], .split 0 [true], .clashSub [0, 1, 7, 9, 16], .split 2 [true], .clashSub [0, 1, 2, 4, 10, 12, 19], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 13, 15, 22], .clashSub [0, 1], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 10, 12, 19], .clashSub [0, 1, 3, 4, 12, 14, 21], .clashSub [0, 1], .split 1 [true], .split 0 [true], .clashSub [0, 1, 9, 11, 18], .split 2 [true], .clashSub [0, 1, 2, 4, 12, 14, 21], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 15, 17, 24], .clashSub [0, 1], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 12, 14, 21], .clashSub [0, 1, 3, 4, 14, 16, 23], .clashSub [0, 1], .clashSub [0, 1], .clashSub [0, 1], .clashSub [1, 2, 3]]
def IF : List EIns := [.split 1 [false], .split 3 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x (f (f x y) x))) (f (f y z) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0256

#print axioms Cert_dev0171.model
#print axioms Cert_dev0180.model
#print axioms Cert_dev0189.model
#print axioms Cert_dev0208.model
#print axioms Cert_dev0212.model
#print axioms Cert_dev0224.model
#print axioms Cert_dev0228.model
#print axioms Cert_dev0229.model
#print axioms Cert_dev0234.model
#print axioms Cert_dev0240.model
#print axioms Cert_dev0256.model

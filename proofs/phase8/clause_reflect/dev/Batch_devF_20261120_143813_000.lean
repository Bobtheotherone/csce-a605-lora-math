import ClauseReflectF
open ClauseReflect

/-!
# devF batch Batch_devF_20261120_143813_000
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0006
Law as stored: x = (y*((y*(z*y))*y))*((x*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) & S(x,x,h3) => C(<y,<h2,y>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[6] (id dev0006, kind archive)
-/
namespace Cert_dev0006

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 0), (.var 5))], head := ((.node (.var 1) (.node (.var 4) (.var 1))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.var 1)))
def m1 : MTm := (.free (.opq (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 0) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 2], .clashSub [1, 2], .clashSub [1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 2], .clashSub [1, 2], .split 5 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1]]
def IF : List EIns := [.split 2 [false], .split 4 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f z y)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0006

/-!
## dev0011
Law as stored: x = (y*y)*((z*(x*x))*z)
Program (stored text, orientation law): S(x,x,h1) => C(<y,y>,<<z,h1>,z>,x)
Provenance: runs8/clause/rows_clause.json[11] (id dev0011, kind archive)
-/
namespace Cert_dev0011

def P : Program := [{ prem := [((.var 0), (.var 0), (.var 3))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 2) (.var 3)) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 2) (.opq (.var 0) (.var 0))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 0))))]
def I : List Ins := [.clash, .br [false, true], .clashSub [1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2]]
def IF : List EIns := [.split 0 [false], .split 0 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f z (f x x)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0011

/-!
## dev0024
Law as stored: x = (y*(x*((x*z)*x)))*((y*z)*y)
Program (stored text, orientation law): S(x,z,h1) & S(x,<h1,x>,h2) & S(y,z,h3) => C(<y,h2>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[24] (id dev0024, kind archive)
-/
namespace Cert_dev0024

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.node (.var 3) (.var 0)), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.var 1) (.var 4)), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.var 0)))) (.node (.node (.var 1) (.var 2)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 0) (.free (.opq (.var 0) (.var 2)) (.var 0))))
def m1 : MTm := (.free (.opq (.var 1) (.var 2)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.var 0))))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .br [false, true], .split 2 [true], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .split 4 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 2, 3], .split 4 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .br [false, true], .split 2 [true], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .split 4 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 2, 3]]
def IF : List EIns := [.split 1 [false], .split 3 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x (f (f x z) x))) (f (f y z) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0024

/-!
## dev0040
Law as stored: x = (y*((x*x)*y))*(z*z)
Program (stored text, orientation law): S(x,x,h1) => C(<y,<h1,y>>,<z,z>,x)
Provenance: runs8/clause/rows_clause.json[40] (id dev0040, kind archive)
-/
namespace Cert_dev0040

def P : Program := [{ prem := [((.var 0), (.var 0), (.var 3))], head := ((.node (.var 1) (.node (.var 3) (.var 1))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 1))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.var 0) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 0))))]
def I : List Ins := [.br [false, true], .clashSub [0, 2], .clash, .clashSub [0, 1], .clashSub [1, 2]]
def IF : List EIns := [.split 0 [false], .split 0 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x x) y)) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0040

/-!
## dev0046
Law as stored: x = y*(((x*y)*(y*(z*z)))*(x*y))
Program (stored text, orientation law): S(x,y,h1) & S(z,z,h2) & S(x,y,h3) => C(y,<<h1,<y,h2>>,h3>,x)
Provenance: runs8/clause/rows_clause.json[46] (id dev0046, kind archive)
-/
namespace Cert_dev0046

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 2), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 3) (.node (.var 1) (.var 4))) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 1) (.node (.var 2) (.var 2)))) (.node (.var 0) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.opq (.var 0) (.var 1)) (.free (.var 1) (.opq (.var 2) (.var 2)))) (.opq (.var 0) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 2 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .clashSub [0, 1, 2, 4], .br [false, true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 7], .clashSub [0, 1, 3, 5, 9], .clashSub [1, 2], .br [false, true], .split 2 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .split 1 [false], .split 3 [false], .split 0 [true], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 11], .clashSub [0, 1, 3, 4, 8, 9, 13], .clashSub [0, 1, 3, 6, 7, 8, 10, 12], .split 1 [false], .split 2 [false], .clashSub [0, 2, 3, 8, 9, 10], .split 0 [false], .split 1 [false], .clashSub [0, 1, 7, 8, 11, 12, 13, 15, 17], .clashSub [0, 1, 3, 9, 10, 13, 14, 15, 17, 19], .split 1 [false], .clashSub [0, 1, 2, 9, 10, 13, 14, 15, 17, 19], .clashSub [0, 1, 3, 4, 11, 12, 15, 16, 17, 19, 21], .clashSub [0, 1], .clashSub [0, 1], .clashSub [0, 1], .br [true, false], .split 0 [false], .clashSub [0, 1, 5, 7], .clashSub [0, 1, 3, 7, 9], .clashSub [0, 1, 5], .clashSub [1, 2]]
def IF : List EIns := [.split 1 [false], .split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 4 [false], .split 0 [false], .clash, .clash, .same, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x y) (f y (f z z))) (f x y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0046

/-!
## dev0062
Law as stored: x = (y*(x*x))*((y*((y*z)*y))*y)
Program (stored text, orientation law): S(y,<x,x>,h1) & S(y,z,h2) & S(h2,y,h3) => C(h1,<<y,h3>,y>,x)
Provenance: runs8/clause/rows_clause.json[62] (id dev0062, kind archive)
-/
namespace Cert_dev0062

def P : Program := [{ prem := [((.var 1), (.node (.var 0) (.var 0)), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 3), (.node (.node (.var 1) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))) (.var 1)))
def m0 : MTm := (.opq (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.free (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0))))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [1], .br [false, true], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [1], .clashSub [1], .clashSub [2, 3]]
def IF : List EIns := [.split 0 [false], .split 2 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f (f y z) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0062

/-!
## dev0069
Law as stored: x = y*(((x*y)*(y*(z*z)))*(x*y))
Program (stored text, orientation law): S(x,y,h1) & S(x,y,h2) => C(y,<<h1,<y,<z,z>>>,h2>,x)
Provenance: runs8/clause/rows_clause.json[69] (id dev0069, kind archive)
-/
namespace Cert_dev0069

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 3) (.node (.var 1) (.node (.var 2) (.var 2)))) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 1) (.node (.var 2) (.var 2)))) (.node (.var 0) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.opq (.var 0) (.var 1)) (.free (.var 1) (.free (.var 2) (.var 2)))) (.opq (.var 0) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 1 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .clashSub [0, 1, 2, 4], .br [false, true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 7], .clashSub [0, 1, 3, 5, 9], .clashSub [0, 1], .split 1 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .split 0 [true], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9], .clashSub [0, 1, 3, 4, 6, 7, 11], .clashSub [0, 1, 3, 4, 5, 6, 8, 10], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 11], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 11, 13], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 11, 13], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 11, 13, 15], .br [true, false], .split 0 [false], .clashSub [0, 1, 5, 7], .clashSub [0, 1, 3, 7, 9], .clashSub [0, 1, 5]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x y) (f y (f z z))) (f x y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0069

/-!
## dev0088
Law as stored: x = (y*(z*y))*(((x*(z*x))*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(z,x,h2) & S(<x,h2>,x,h3) => C(<y,h1>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[88] (id dev0088, kind archive)
-/
namespace Cert_dev0088

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.node (.var 0) (.var 4)), (.var 0), (.var 5))], head := ((.node (.var 1) (.var 3)), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.opq (.free (.var 0) (.opq (.var 2) (.var 0))) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .br [false, true], .split 0 [true], .clashSub [0, 1, 3, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1], .clashSub [1, 2, 3], .split 5 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .br [false, true], .split 0 [true], .clashSub [0, 1, 3, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1], .clashSub [1, 2, 3], .split 5 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [1, 2, 3], .split 5 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6, 9, 10], .clashSub [1, 2, 3]]
def IF : List EIns := [.split 2 [false], .split 4 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z y)) (f (f (f x (f z x)) x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0088

/-!
## dev0096
Law as stored: x = ((((y*y)*z)*(z*x))*(x*y))*z
Program (stored text, orientation law): S(y,y,h1) & S(z,x,h2) & S(x,y,h3) => C(<<<h1,z>,h2>,h3>,z,x)
Provenance: runs8/clause/rows_clause.json[96] (id dev0096, kind archive)
-/
namespace Cert_dev0096

def P : Program := [{ prem := [((.var 1), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.node (.var 3) (.var 2)) (.var 4)) (.var 5)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 2) (.var 0))) (.node (.var 0) (.var 1))) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 1)) (.var 2)) (.opq (.var 2) (.var 0))) (.opq (.var 0) (.var 1)))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, true], .split 1 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 1 [true], .clashSub [0, 1, 2, 4, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 9], .clashSub [0, 1, 3, 5, 6, 7, 9, 11], .br [false, false], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 8, 9], .split 1 [false], .clashSub [0, 1, 3, 5, 8, 9], .clashSub [0, 1, 3, 5, 7, 10, 11], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [false], .split 1 [true], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 10], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 11, 12, 13], .clashSub [0, 1, 4, 5, 7, 8, 13, 15, 16], .clashSub [0, 1, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15], .clashSub [0, 1], .split 0 [false], .split 0 [true], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 11, 12], .clashSub [0, 1, 3, 4, 5, 10, 11], .split 1 [false], .clashSub [0, 1, 3, 5, 10, 11], .clashSub [0, 1, 3, 5, 7, 12, 13], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3, 7, 8], .split 1 [true], .clashSub [0, 1, 4, 5, 6, 8, 9, 10, 11], .split 1 [false], .clashSub [0, 1, 3, 4, 7, 8, 9, 11, 12, 13, 14], .clashSub [0, 1, 3, 5, 6, 9, 10, 11, 13, 14, 15, 16], .clashSub [1, 2]]
def IF : List EIns := [.split 0 [false], .split 2 [false], .split 0 [true], .split 1 [true], .same, .split 1 [false], .clash, .clash, .split 0 [false], .split 3 [false], .split 0 [false], .clash, .clash, .same, .clash, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) z) (f z x)) (f x y)) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0096

/-!
## dev0104
Law as stored: x = ((y*x)*(((z*z)*y)*(y*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,x,h2) => C(<h1,<<<z,z>,y>,h2>>,y,x)
Provenance: runs8/clause/rows_clause.json[104] (id dev0104, kind archive)
-/
namespace Cert_dev0104

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.var 3) (.node (.node (.node (.var 2) (.var 2)) (.var 1)) (.var 4))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 0)) (.node (.node (.node (.var 2) (.var 2)) (.var 1)) (.node (.var 1) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 0)) (.free (.free (.free (.var 2) (.var 2)) (.var 1)) (.opq (.var 1) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .br [false, true], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 3, 5, 8], .clashSub [0, 1], .split 0 [true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .br [true, false], .split 0 [false], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 3, 6, 8], .split 1 [true], .split 2 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 8, 9, 10, 11], .clashSub [0, 1, 3, 4, 5, 10, 13], .clashSub [0, 1, 3, 4, 5, 9, 11, 12], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 10, 12, 13], .clashSub [0, 1, 3, 4, 6, 7, 8, 12, 14, 15], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 12, 14, 15], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 14, 16, 17], .clashSub [0, 1, 2]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y x) (f (f (f z z) y) (f y x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0104

/-!
## dev0113
Law as stored: x = (y*(((z*z)*(y*x))*(x*y)))*y
Program (stored text, orientation law): S(z,z,h1) & S(y,x,h2) & S(x,y,h3) => C(<y,<<h1,h2>,h3>>,y,x)
Provenance: runs8/clause/rows_clause.json[113] (id dev0113, kind archive)
-/
namespace Cert_dev0113

def P : Program := [{ prem := [((.var 2), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 4)) (.var 5))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 2)) (.node (.var 1) (.var 0))) (.node (.var 0) (.var 1)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 2) (.var 2)) (.opq (.var 1) (.var 0))) (.opq (.var 0) (.var 1))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, true], .br [false, false], .split 1 [false], .clashSub [0, 1, 4], .split 1 [false], .clashSub [0, 4, 7], .clashSub [0, 1, 3, 4], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 4, 5, 6, 7, 8], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 3, 6, 7, 8, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 9, 10, 11, 12], .clashSub [0, 1, 4, 5, 6, 8, 11, 12, 13, 14], .split 0 [false], .split 1 [false], .clashSub [0, 1, 6, 7, 8, 9, 11, 12], .clashSub [0, 1, 3, 4, 5, 8, 9, 10, 11, 13, 14], .clashSub [0, 1, 3, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 6, 7], .split 1 [false], .clashSub [0, 1, 6], .split 1 [false], .clashSub [0, 4, 9], .clashSub [0, 1, 3, 4], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 5, 6], .clashSub [1, 2]]
def IF : List EIns := [.split 0 [false], .split 2 [false], .split 0 [true], .split 1 [true], .same, .split 1 [false], .clash, .clash, .split 0 [false], .split 2 [false], .split 2 [false], .split 0 [false], .clash, .clash, .same, .clash, .clash, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z z) (f y x)) (f x y))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0113

/-!
## dev0117
Law as stored: x = (y*(z*(y*z)))*((z*(x*x))*z)
Program (stored text, orientation law): S(y,z,h1) & S(x,x,h2) => C(<y,<z,h1>>,<<z,h2>,z>,x)
Provenance: runs8/clause/rows_clause.json[117] (id dev0117, kind archive)
-/
namespace Cert_dev0117

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 0), (.var 4))], head := ((.node (.var 1) (.node (.var 2) (.var 3))), (.node (.node (.var 2) (.var 4)) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 2)))) (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.var 2) (.opq (.var 1) (.var 2))))
def m1 : MTm := (.free (.free (.var 2) (.opq (.var 0) (.var 0))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [1, 2, 3], .br [false, true], .clashSub [1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2], .split 0 [false], .clashSub [0, 1, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 8], .clashSub [0, 1], .clashSub [0, 1, 2, 4, 5], .br [false, true], .clashSub [1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2]]
def IF : List EIns := [.split 1 [false], .split 2 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z (f y z))) (f (f z (f x x)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0117

#print axioms Cert_dev0006.model
#print axioms Cert_dev0011.model
#print axioms Cert_dev0024.model
#print axioms Cert_dev0040.model
#print axioms Cert_dev0046.model
#print axioms Cert_dev0062.model
#print axioms Cert_dev0069.model
#print axioms Cert_dev0088.model
#print axioms Cert_dev0096.model
#print axioms Cert_dev0104.model
#print axioms Cert_dev0113.model
#print axioms Cert_dev0117.model

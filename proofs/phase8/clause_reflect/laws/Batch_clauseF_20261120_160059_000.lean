import ClauseReflectF
open ClauseReflect

/-!
# clauseF batch Batch_clauseF_20261120_160059_000
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0004
Law as stored: x = y*(y*(((z*y)*(x*x))*y))
Program (stored text, orientation law): S(z,y,h1) & S(<h1,<x,x>>,y,h2) => C(y,<y,h2>,x)
Provenance: runs8/sweep/clause.jsonl:53 (id H0004, kind mask)
-/
namespace Cert_H0004

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.node (.var 3) (.node (.var 0) (.var 0))), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.opq (.free (.opq (.var 2) (.var 1)) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 1 [true], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 5], .clashSub [0, 1], .split 1 [true], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .br [false, false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 10], .split 3 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f z y) (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0004

/-!
## H0014
Law as stored: x = ((y*(((x*x)*(x*x))*z))*y)*y
Program (stored text, orientation law): S(y,<<<x,x>,<x,x>>,z>,h1) => C(<h1,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:63 (id H0014, kind mask)
-/
namespace Cert_H0014

def P : Program := [{ prem := [((.var 1), (.node (.node (.node (.var 0) (.var 0)) (.node (.var 0) (.var 0))) (.var 2)), (.var 3))], head := ((.node (.var 3) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.node (.var 0) (.var 0))) (.var 2))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.free (.free (.free (.var 0) (.var 0)) (.free (.var 0) (.var 0))) (.var 2))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.node (.var 0) (.var 0))) (.var 2)))))]
def I : List Ins := [.clash, .clashSub [0, 1], .clashSub [0, 1], .split 0 [true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 4, 6, 8], .clashSub [0, 1, 3, 5, 6, 8], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f x x) (f x x)) z)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0014

/-!
## H0036
Law as stored: x = (y*y)*((x*y)*((z*(y*y))*y))
Program (stored text, orientation law): S(x,y,h1) & S(z,<y,y>,h2) => C(<y,y>,<h1,<h2,y>>,x)
Provenance: runs8/sweep/clause.jsonl:85 (id H0036, kind mask)
-/
namespace Cert_H0036

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.node (.var 1) (.var 1)), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 3) (.node (.var 4) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.var 1))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.opq (.var 2) (.free (.var 1) (.var 1))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 5], .split 2 [false], .split 2 [true], .clashSub [0, 1, 2, 3, 4, 6, 9], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10, 13], .split 1 [true], .clashSub [0, 4, 6, 7, 8, 9, 10, 11, 13, 16], .split 0 [false], .clashSub [0, 2, 3, 7, 9, 10, 11, 12, 13, 14, 16, 19], .clashSub [0, 1, 4, 5, 9, 11, 12, 13, 14, 15, 16, 18, 21], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 11, 14], .clashSub [0, 1, 3, 4, 5, 7, 10], .clashSub [0, 1, 2, 7], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 7], .split 0 [true], .clashSub [0, 2, 3, 4, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 12], .clashSub [0, 1, 4, 5, 7, 8, 9, 14], .split 2 [false], .split 2 [true], .clashSub [0, 1, 2, 3, 4, 6, 11], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10, 15], .split 1 [false], .clashSub [0, 4, 6, 7, 8, 9, 10, 11, 13, 18], .split 2 [true], .clashSub [0, 7, 9, 10, 11, 12, 13, 14, 16, 20, 21], .split 0 [false], .clashSub [0, 2, 3, 10, 12, 13, 14, 15, 16, 17, 19, 23, 24], .clashSub [0, 1, 4, 5, 12, 14, 15, 16, 17, 18, 19, 21, 25, 26], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 11, 16], .clashSub [0, 1, 3, 4, 5, 7, 12], .split 4 [false], .split 1 [true], .clashSub [0, 1, 3, 4, 11], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 12, 14], .clashSub [0, 5, 6, 7, 8, 9, 14, 16], .clashSub [0, 1, 3, 4, 5, 10, 12]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x y) (f (f z (f y y)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0036

/-!
## H0095
Law as stored: x = ((y*x)*((y*y)*(x*z)))*(y*y)
Program (stored text, orientation law): S(y,x,h1) & S(x,z,h2) => C(<h1,<<y,y>,h2>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:144 (id H0095, kind mask)
-/
namespace Cert_H0095

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.var 3) (.node (.node (.var 1) (.var 1)) (.var 4))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 0)) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 2)))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.opq (.var 1) (.var 0)) (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 2))))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .split 0 [true], .clashSub [0, 1, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 7], .clashSub [0, 1, 3, 5, 6, 9], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .split 0 [true], .clashSub [0, 1, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 9], .clashSub [0, 1, 3, 5, 6, 11], .split 0 [true], .clashSub [0, 1, 2, 3, 7, 8], .split 0 [false], .clashSub [0, 1, 5, 6, 10], .clashSub [0, 1, 3, 5, 6, 7, 8, 12, 13], .clashSub [0, 1], .clashSub [0, 1], .br [false, true], .split 0 [true], .clashSub [0, 1, 4], .split 0 [false], .clashSub [0, 1, 5, 6, 10], .clashSub [0, 1, 3, 5, 6, 9], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 7], .split 0 [false], .clashSub [0, 1, 3, 5, 10], .clashSub [0, 1, 3, 5, 7, 12]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y x) (f (f y y) (f x z))) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0095

/-!
## H0107
Law as stored: x = (y*y)*(y*((x*y)*(z*((y*x)*y))))
Program (stored text, orientation law): S(x,y,h1) & S(y,x,h2) => C(<y,y>,<y,<h1,<z,<h2,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:156 (id H0107, kind mask)
-/
namespace Cert_H0107

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 1) (.node (.var 3) (.node (.var 2) (.node (.var 4) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.node (.var 1) (.var 0)) (.var 1))))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.free (.var 2) (.free (.opq (.var 1) (.var 0)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .clashSub [1, 3], .split 0 [true], .clashSub [0, 2, 3, 5], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8], .clashSub [0, 1, 4, 5, 7, 8, 10], .clashSub [0, 5, 6, 7], .clashSub [1, 2, 3, 4, 8], .br [false, true], .clashSub [0, 2, 4, 5], .clashSub [1, 2, 3], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 6, 8], .clashSub [1, 3, 8], .clashSub [0, 8], .clashSub [2, 4]]
def IF : List EIns := [.split 0 [false], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 0 [false], .split 1 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f y (f (f x y) (f z (f (f y x) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0107

/-!
## H0135
Law as stored: x = ((((y*y)*(y*z))*(y*x))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<<<<y,y>,h1>,h2>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:184 (id H0135, kind mask)
-/
namespace Cert_H0135

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 4)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))) (.node (.var 1) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 2))) (.opq (.var 1) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .nobr, .clashSub [0, 2], .nobr, .split 1 [true], .clashSub [0, 1, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3, 5, 6, 8, 9], .clash]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f y z)) (f y x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0135

/-!
## H0140
Law as stored: x = y*(y*((z*(x*x))*y))
Program (stored text, orientation law): S(<z,<x,x>>,y,h1) => C(y,<y,h1>,x)
Provenance: runs8/sweep/clause.jsonl:189 (id H0140, kind mask)
-/
namespace Cert_H0140

def P : Program := [{ prem := [((.node (.var 2) (.node (.var 0) (.var 0))), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 1) (.var 3)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.opq (.free (.var 2) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 1))))]
def I : List Ins := [.clash, .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 4, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f z (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0140

/-!
## H0167
Law as stored: x = ((y*((x*x)*((z*w)*(z*z))))*y)*y
Program (stored text, orientation law): S(z,w,h1) & S(y,<<x,x>,<h1,<z,z>>>,h2) => C(<h2,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:215 (id H0167, kind mask)
-/
namespace Cert_H0167

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 4) (.node (.var 2) (.var 2)))), (.var 5))], head := ((.node (.var 5) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.node (.var 2) (.var 3)) (.node (.var 2) (.var 2))))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.free (.free (.var 0) (.var 0)) (.free (.opq (.var 2) (.var 3)) (.free (.var 2) (.var 2))))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.node (.var 2) (.var 3)) (.node (.var 2) (.var 2)))))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1], .split 1 [true], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8, 9], .split 1 [true], .clashSub [0, 1, 6], .split 1 [false], .clashSub [0, 1, 5, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 11], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 1 [true], .clashSub [0, 1, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 11], .clashSub [0, 1, 3, 5, 6, 13], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f (f x x) (f (f z w) (f z z)))) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holdsF cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0167

/-!
## H0204
Law as stored: x = (((y*(z*y))*(y*x))*y)*(y*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) => C(<<<y,h1>,h2>,y>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:252 (id H0204, kind mask)
-/
namespace Cert_H0204

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 3)) (.var 4)) (.var 1)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.var 1) (.var 0))) (.var 1)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.var 1) (.opq (.var 2) (.var 1))) (.opq (.var 1) (.var 0))) (.var 1))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 3, 4], .clashSub [0, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 5, 6], .clashSub [1, 4], .clashSub [1, 5], .clashSub [0, 4], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 8], .clashSub [1, 6]]
def IF : List EIns := [.split 0 [false], .split 0 [true], .split 1 [true], .same, .split 1 [false], .clash, .clash, .split 3 [false], .split 1 [false], .clash, .clash, .same, .split 0 [false], .split 1 [false], .same, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f z y)) (f y x)) y) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0204

/-!
## H0212
Law as stored: x = y*(y*(z*(y*(x*y))))
Program (stored text, orientation law): S(x,y,h1) => C(y,<y,<z,<y,h1>>>,x)
Provenance: runs8/sweep/clause.jsonl:260 (id H0212, kind mask)
-/
namespace Cert_H0212

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 2) (.node (.var 1) (.node (.var 0) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 2) (.free (.var 1) (.opq (.var 0) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [1, 2, 3], .split 0 [true], .clash, .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 3, 4, 5, 6, 7, 9]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f z (f y (f x y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0212

/-!
## H0229
Law as stored: x = y*((x*y)*(((y*(z*y))*y)*y))
Program (stored text, orientation law): S(x,y,h1) & S(z,y,h2) => C(y,<h1,<<<y,h2>,y>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:277 (id H0229, kind mask)
-/
namespace Cert_H0229

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.node (.node (.var 1) (.var 4)) (.var 1)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.free (.free (.var 1) (.opq (.var 2) (.var 1))) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 9], .clashSub [0, 1, 3, 4, 5, 9, 11], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .split 4 [false], .clashSub [0, 2, 3, 11], .clashSub [0, 1, 3, 4, 5, 11, 13]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f (f (f y (f z y)) y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0229

/-!
## H0317
Law as stored: x = y*((x*y)*((z*w)*(y*y)))
Program (stored text, orientation law): S(x,y,h1) & S(z,w,h2) => C(y,<h1,<h2,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:363 (id H0317, kind mask)
-/
namespace Cert_H0317

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 4)), ((.var 2), (.var 3), (.var 5))], head := ((.var 1), (.node (.var 4) (.node (.var 5) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 2) (.var 3)) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.opq (.var 2) (.var 3)) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 7], .br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 5, 6, 10], .clashSub [0, 1, 4, 5, 7, 8], .split 2 [false], .clashSub [0, 2, 3, 4, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 10], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 5, 6, 12], .clashSub [0, 1, 4, 5, 7, 8], .split 4 [false], .clashSub [0, 2, 3, 4, 10], .clashSub [0, 1, 3, 4, 5, 6, 10, 12]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x y) (f (f z w) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holdsF cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0317

/-!
## H0342
Law as stored: x = y*(y*(z*((y*y)*(x*y))))
Program (stored text, orientation law): S(x,y,h1) => C(y,<y,<z,<<y,y>,h1>>>,x)
Provenance: runs8/sweep/clause.jsonl:388 (id H0342, kind mask)
-/
namespace Cert_H0342

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.var 2) (.node (.node (.var 1) (.var 1)) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 2) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 2) (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .clash, .clashSub [1, 2, 3, 4], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 1 [false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 4, 5, 6, 8, 9], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 3, 4, 5, 6, 7, 9]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f z (f (f y y) (f x y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0342

/-!
## H0383
Law as stored: x = ((((y*x)*y)*(z*y))*(y*(x*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) & S(y,<x,x>,h3) => C(<<<h1,y>,h2>,h3>,y,x)
Provenance: runs8/sweep/clause.jsonl:430 (id H0383, kind mask)
-/
namespace Cert_H0383

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 1), (.node (.var 0) (.var 0)), (.var 5))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 4)) (.var 5)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.var 2) (.var 1))) (.node (.var 1) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.opq (.var 2) (.var 1))) (.opq (.var 1) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0)))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clash, .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 9, 10], .split 1 [false], .clashSub [0, 1, 2, 4, 7, 8, 9, 10, 11, 12, 13], .clashSub [0, 1, 3, 4], .split 0 [false], .split 1 [true], .clashSub [0, 1, 2, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 5, 10, 11], .clashSub [0, 1, 4, 5, 6, 7, 12, 13], .split 1 [false], .clashSub [0, 1, 2, 4, 9, 10], .clashSub [0, 1, 3, 4], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3, 4, 8, 9], .split 0 [true], .clashSub [0, 1, 4, 5, 6, 7, 11, 12], .split 0 [false], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 14, 15], .clashSub [0, 1, 3, 5, 6, 9, 10, 11, 12, 16, 17], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .br [false, false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1], .br [false, true], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 7, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 9, 10, 11], .clashSub [1, 2, 3, 8, 9], .split 0 [false], .split 1 [true], .split 4 [false], .clashSub [0, 1, 3, 8, 9, 10], .clashSub [0, 1, 3, 5, 10, 11, 12], .split 0 [false], .split 6 [false], .clashSub [0, 1, 2, 4, 6, 11, 12, 13], .clashSub [0, 1, 3, 4, 6, 8, 13, 14, 15], .split 6 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 13, 14, 15], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 15, 16, 17], .split 1 [false], .split 4 [false], .clashSub [0, 1, 5, 10, 11, 12], .clashSub [0, 1, 3, 7, 12, 13, 14], .clashSub [0, 1, 3, 4], .clashSub [0, 1], .br [false, true], .split 6 [false], .clashSub [0, 1, 2, 3, 5, 9, 10, 11], .clashSub [0, 1, 3, 4, 5, 7, 11, 12, 13], .clashSub [1, 2, 3, 10, 11]]
def IF : List EIns := [.split 0 [true], .split 2 [true], .same, .split 0 [false], .clash, .clash, .split 5 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y x) y) (f z y)) (f y (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0383

/-!
## H0397
Law as stored: x = y*(y*(y*((((x*x)*x)*y)*(z*y))))
Program (stored text, orientation law): S(<<x,x>,x>,y,h1) & S(z,y,h2) => C(y,<y,<y,<h1,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:442 (id H0397, kind mask)
-/
namespace Cert_H0397

def P : Program := [{ prem := [((.node (.node (.var 0) (.var 0)) (.var 0)), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 1) (.node (.var 3) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 0)) (.var 0)) (.var 1)) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 1) (.free (.opq (.free (.free (.var 0) (.var 0)) (.var 0)) (.var 1)) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.node (.var 0) (.var 0)) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 6], .clashSub [1, 2, 3, 7], .br [false, false], .split 0 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 4, 5, 7, 8, 9, 10], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [1, 8, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4, 6, 8], .clashSub [1, 9, 11, 12], .split 2 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [1, 10, 12, 13], .clashSub [1, 7, 9, 10, 11, 12], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 8, 10, 11, 12, 13], .split 4 [false], .clashSub [0, 2, 3, 4, 8, 10], .clashSub [1, 11, 13, 14]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 0 [false], .split 2 [false], .clash, .same, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f y (f (f (f (f x x) x) y) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0397

/-!
## H0453
Law as stored: x = y*((x*y)*((z*y)*((y*y)*y)))
Program (stored text, orientation law): S(x,y,h1) & S(z,y,h2) => C(y,<h1,<h2,<<y,y>,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:496 (id H0453, kind mask)
-/
namespace Cert_H0453

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.var 4) (.node (.node (.var 1) (.var 1)) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 2) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.opq (.var 2) (.var 1)) (.free (.free (.var 1) (.var 1)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.nobr, .nobr, .clash, .clash, .split 0 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 7, 8, 9], .split 1 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 7, 8, 9, 10]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f (f z y) (f (f y y) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0453

/-!
## H0481
Law as stored: x = ((((y*x)*(y*z))*y)*(y*(x*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) & S(y,<x,x>,h3) => C(<<<h1,h2>,y>,h3>,y,x)
Provenance: runs8/sweep/clause.jsonl:524 (id H0481, kind mask)
-/
namespace Cert_H0481

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 1), (.node (.var 0) (.var 0)), (.var 5))], head := ((.node (.node (.node (.var 3) (.var 4)) (.var 1)) (.var 5)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.var 2))) (.var 1)) (.node (.var 1) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 0)) (.opq (.var 1) (.var 2))) (.var 1)) (.opq (.var 1) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .split 0 [true], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [0, 1, 3, 5, 6, 7, 8, 10], .clashSub [0, 1], .br [false, false], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 4, 8, 9, 10], .clashSub [0, 1, 3, 4], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 7, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 9, 10, 11], .split 5 [false], .clashSub [0, 1, 2, 3, 4, 6], .split 1 [true], .clashSub [0, 1, 2, 4, 5, 6, 7, 9], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10, 12], .clashSub [0, 1, 3, 5, 6, 7, 9, 10, 11, 12, 14], .split 0 [true], .clashSub [0, 1, 2, 3, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 10], .clashSub [0, 1, 3, 5, 6, 7, 8, 12], .clashSub [0, 1], .br [false, false], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9, 13], .clashSub [0, 1, 3, 4, 5, 6, 7, 10, 11, 15], .split 1 [false], .split 1 [false], .clashSub [0, 1, 5, 6, 7, 8, 11], .clashSub [0, 1, 3, 7, 8, 9, 10, 13], .clashSub [0, 1, 3, 4], .br [false, false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1], .br [false, true], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 6, 7, 8, 9, 10], .clashSub [0, 1, 3, 4, 8, 9, 10, 11, 12], .split 1 [false], .clashSub [0, 4, 8, 9, 10], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 8, 9], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 5, 6, 7, 8, 10, 11], .split 1 [false], .split 2 [false], .clashSub [0, 1, 9, 10, 11, 12, 14, 15], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 3, 4, 10, 11, 12, 13, 15, 16], .split 1 [false], .split 3 [false], .clashSub [0, 1, 8, 9, 10, 11, 13, 14], .clashSub [0, 1, 4, 5, 10, 11, 12, 13, 15, 16], .clashSub [0, 1, 3, 4], .split 0 [false], .split 2 [false], .clashSub [0, 1, 7, 8, 9, 10, 12, 13], .split 1 [false], .split 2 [false], .clashSub [0, 1, 11, 12, 13, 14, 16, 17], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 3, 4, 12, 13, 14, 15, 17, 18], .split 1 [false], .split 3 [false], .clashSub [0, 1, 10, 11, 12, 13, 15, 16], .clashSub [0, 1, 4, 5, 12, 13, 14, 15, 17, 18], .clashSub [0, 1, 3, 4], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 7, 8, 9, 10, 12, 13], .split 1 [false], .split 2 [false], .clashSub [0, 1, 11, 12, 13, 14, 16, 17], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 3, 4, 12, 13, 14, 15, 17, 18], .split 1 [false], .split 3 [false], .clashSub [0, 1, 10, 11, 12, 13, 15, 16], .clashSub [0, 1, 4, 5, 12, 13, 14, 15, 17, 18], .clashSub [0, 1, 3, 4], .split 0 [false], .split 2 [false], .clashSub [0, 1, 9, 10, 11, 12, 14, 15], .split 1 [false], .split 2 [false], .clashSub [0, 1, 13, 14, 15, 16, 18, 19], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 3, 4, 14, 15, 16, 17, 19, 20], .split 1 [false], .split 3 [false], .clashSub [0, 1, 12, 13, 14, 15, 17, 18], .clashSub [0, 1, 4, 5, 14, 15, 16, 17, 19, 20], .clashSub [0, 1, 3, 4], .split 1 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 7, 8, 9, 10, 12, 13], .split 1 [false], .split 2 [false], .clashSub [0, 1, 11, 12, 13, 14, 16, 17], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 3, 4, 12, 13, 14, 15, 17, 18], .split 1 [false], .split 3 [false], .clashSub [0, 1, 10, 11, 12, 13, 15, 16], .clashSub [0, 1, 4, 5, 12, 13, 14, 15, 17, 18], .clashSub [0, 1, 3, 4], .split 0 [false], .split 2 [false], .clashSub [0, 1, 9, 10, 11, 12, 14, 15], .split 1 [false], .split 2 [false], .clashSub [0, 1, 13, 14, 15, 16, 18, 19], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 3, 4, 14, 15, 16, 17, 19, 20], .split 1 [false], .split 3 [false], .clashSub [0, 1, 12, 13, 14, 15, 17, 18], .clashSub [0, 1, 4, 5, 14, 15, 16, 17, 19, 20], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 4], .split 6 [false], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 3, 4, 5, 9, 10], .clashSub [0, 1], .br [false, true], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10], .clashSub [1, 2, 3, 10, 11]]
def IF : List EIns := [.split 0 [true], .split 2 [true], .same, .split 0 [false], .clash, .clash, .split 5 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y x) (f y z)) y) (f y (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0481

/-!
## H0490
Law as stored: x = y*(y*(z*(y*((x*y)*y))))
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) => C(y,<y,<z,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:533 (id H0490, kind mask)
-/
namespace Cert_H0490

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 2) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 2) (.free (.var 1) (.opq (.opq (.var 0) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [1, 2, 3], .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 7], .split 2 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 6, 8], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 7, 9]]
def IF : List EIns := [.split 0 [true], .split 0 [false], .split 0 [true], .split 0 [false], .same, .clash, .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .split 3 [false], .split 3 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f z (f y (f (f x y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0490

/-!
## H0493
Law as stored: x = (((y*y)*z)*(y*(y*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,h1,h2) => C(<<<y,y>,z>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:536 (id H0493, kind mask)
-/
namespace Cert_H0493

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.node (.var 1) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.opq (.var 1) (.opq (.var 1) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.clash, .split 1 [true], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6, 8], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6, 7], .split 2 [false], .split 2 [false], .clashSub [0, 2, 5, 10, 11], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 11, 12]]
def IF : List EIns := [.split 0 [true], .split 0 [false], .split 0 [true], .split 0 [false], .same, .clash, .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .split 3 [false], .split 3 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) z) (f y (f y x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0493

/-!
## H0500
Law as stored: x = ((((y*y)*z)*(y*y))*(y*x))*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<<y,y>,z>,<y,y>>,h1>,y,x)
Provenance: runs8/sweep/clause.jsonl:543 (id H0500, kind mask)
-/
namespace Cert_H0500

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 1))) (.var 3)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 1))) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.free (.var 1) (.var 1))) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .split 0 [true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .clashSub [0, 1], .clashSub [0, 3, 4], .nobr, .split 0 [true], .clashSub [0, 1, 3, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 8], .clashSub [0, 1, 3, 5, 6, 8, 10]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) z) (f y y)) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0500

#print axioms Cert_H0004.model
#print axioms Cert_H0014.model
#print axioms Cert_H0036.model
#print axioms Cert_H0095.model
#print axioms Cert_H0107.model
#print axioms Cert_H0135.model
#print axioms Cert_H0140.model
#print axioms Cert_H0167.model
#print axioms Cert_H0204.model
#print axioms Cert_H0212.model
#print axioms Cert_H0229.model
#print axioms Cert_H0317.model
#print axioms Cert_H0342.model
#print axioms Cert_H0383.model
#print axioms Cert_H0397.model
#print axioms Cert_H0453.model
#print axioms Cert_H0481.model
#print axioms Cert_H0490.model
#print axioms Cert_H0493.model
#print axioms Cert_H0500.model

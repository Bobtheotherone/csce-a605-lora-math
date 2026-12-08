import ClauseReflectF
open ClauseReflect

/-!
# clauseF batch Batch_clauseF_20261120_160113_001
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0558
Law as stored: x = (y*y)*(y*(((x*y)*(z*x))*y))
Program (stored text, orientation law): S(x,y,h1) & S(z,x,h2) => C(<y,y>,<y,<<h1,h2>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:604 (id H0558, kind mask)
-/
namespace Cert_H0558

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 1) (.node (.node (.var 3) (.var 4)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.var 0))) (.var 1))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.var 0) (.var 1)) (.opq (.var 2) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 6], .clashSub [1, 2, 3, 7], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 8], .clashSub [1, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [2, 4]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f y (f (f (f x y) (f z x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0558

/-!
## H0633
Law as stored: x = ((((y*y)*z)*(y*x))*y)*(y*y)
Program (stored text, orientation law): S(y,x,h1) => C(<<<<y,y>,z>,h1>,y>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:679 (id H0633, kind mask)
-/
namespace Cert_H0633

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 3)) (.var 1)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 0))) (.var 1)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.opq (.var 1) (.var 0))) (.var 1))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 2], .br [false, false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [1, 4], .clashSub [1, 5]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) z) (f y x)) y) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0633

/-!
## H0658
Law as stored: x = ((((y*y)*z)*(y*w))*(y*(x*x)))*y
Program (stored text, orientation law): S(y,w,h1) & S(y,<x,x>,h2) => C(<<<<y,y>,z>,h1>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:704 (id H0658, kind mask)
-/
namespace Cert_H0658

def P : Program := [{ prem := [((.var 1), (.var 3), (.var 4)), ((.var 1), (.node (.var 0) (.var 0)), (.var 5))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 4)) (.var 5)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 3))) (.node (.var 1) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.opq (.var 1) (.var 3))) (.opq (.var 1) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0)))))]
def I : List Ins := [.clash, .split 1 [true], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .br [false, false], .clash, .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 4, 6, 7], .split 3 [false], .clashSub [0, 1, 4, 7, 9, 10], .clashSub [0, 1, 3, 4, 5, 6, 9, 11, 12], .split 0 [true], .clashSub [0, 1, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 9, 10], .clashSub [0, 1, 3, 5, 6, 11, 12], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 4, 8, 9], .split 3 [false], .clashSub [0, 1, 4, 7, 11, 12], .clashSub [0, 1, 3, 4, 5, 6, 9, 13, 14]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y y) z) (f y w)) (f y (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holdsF cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0658

/-!
## H0723
Law as stored: x = y*((y*(x*y))*((z*(y*y))*y))
Program (stored text, orientation law): S(x,y,h1) => C(y,<<y,h1>,<<z,<y,y>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:767 (id H0723, kind mask)
-/
namespace Cert_H0723

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.node (.var 1) (.var 3)) (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 1) (.node (.var 0) (.var 1))) (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 1) (.opq (.var 0) (.var 1))) (.free (.free (.var 2) (.free (.var 1) (.var 1))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 5]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f y (f x y)) (f (f z (f y y)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0723

/-!
## H0730
Law as stored: x = y*((x*y)*(y*((z*(x*x))*y)))
Program (stored text, orientation law): S(x,y,h1) & S(<z,<x,x>>,y,h2) => C(y,<h1,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:774 (id H0730, kind mask)
-/
namespace Cert_H0730

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.node (.var 2) (.node (.var 0) (.var 0))), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 1) (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.var 1) (.opq (.free (.var 2) (.free (.var 0) (.var 0))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [true], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 7], .split 0 [false], .clashSub [0, 4, 5, 6, 7, 10], .clashSub [0, 1, 3, 4], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 9], .clashSub [0, 1, 3, 4, 5, 6, 8, 11], .clashSub [0, 1], .split 0 [true], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 12, 13], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [1, 2, 3, 4, 6, 7]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f y (f (f z (f x x)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0730

/-!
## H0899
Law as stored: x = ((((y*y)*z)*(y*x))*y)*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<<y,y>,z>,h1>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:942 (id H0899, kind mask)
-/
namespace Cert_H0899

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 3)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.opq (.var 1) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 2], .nobr, .split 0 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3, 5, 6, 8, 9], .clash]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) z) (f y x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0899

/-!
## H0902
Law as stored: x = ((((y*x)*(y*y))*y)*z)*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<h1,<y,y>>,y>,z>,y,x)
Provenance: runs8/sweep/clause.jsonl:945 (id H0902, kind mask)
-/
namespace Cert_H0902

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.var 3) (.node (.var 1) (.var 1))) (.var 1)) (.var 2)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.var 1))) (.var 1)) (.var 2)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 0)) (.free (.var 1) (.var 1))) (.var 1)) (.var 2))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clash, .clashSub [0, 1, 2, 4], .split 0 [true], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 11], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 3, 5, 6, 7, 8, 9]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y x) (f y y)) y) z) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0902

/-!
## H0921
Law as stored: x = y*((x*y)*((x*z)*((y*y)*y)))
Program (stored text, orientation law): S(x,y,h1) & S(x,z,h2) => C(y,<h1,<h2,<<y,y>,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:964 (id H0921, kind mask)
-/
namespace Cert_H0921

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.var 4) (.node (.node (.var 1) (.var 1)) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 0) (.var 2)) (.node (.node (.var 1) (.var 1)) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.free (.free (.var 1) (.var 1)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 8], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 6, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 3, 4, 5, 6, 9, 11], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 5, 6, 13], .clashSub [0, 1, 4, 5, 7, 8, 9], .split 4 [false], .clashSub [0, 2, 3, 4, 11], .clashSub [0, 1, 3, 4, 5, 6, 11, 13]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f (f x z) (f (f y y) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0921

/-!
## H0936
Law as stored: x = ((y*((x*(x*x))*z))*y)*y
Program (stored text, orientation law): S(y,<<x,<x,x>>,z>,h1) => C(<h1,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:978 (id H0936, kind mask)
-/
namespace Cert_H0936

def P : Program := [{ prem := [((.var 1), (.node (.node (.var 0) (.node (.var 0) (.var 0))) (.var 2)), (.var 3))], head := ((.node (.var 3) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.node (.var 0) (.var 0))) (.var 2))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.free (.free (.var 0) (.free (.var 0) (.var 0))) (.var 2))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.node (.var 0) (.var 0))) (.var 2)))))]
def I : List Ins := [.clash, .clash, .split 0 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 4, 6, 7], .clashSub [0, 1, 3, 5, 6, 8, 9], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f x (f x x)) z)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0936

/-!
## H0942
Law as stored: x = y*((x*y)*((z*(y*y))*y))
Program (stored text, orientation law): S(x,y,h1) & S(z,<y,y>,h2) => C(y,<h1,<h2,y>>,x)
Provenance: runs8/sweep/clause.jsonl:984 (id H0942, kind mask)
-/
namespace Cert_H0942

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.node (.var 1) (.var 1)), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.var 4) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.opq (.var 2) (.free (.var 1) (.var 1))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 1)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 5], .split 2 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 11, 12], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 7], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 7, 8, 9, 10], .split 2 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 11, 12], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 4 [false], .split 1 [true], .clashSub [0, 1, 3, 4, 11], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 12, 14], .clashSub [0, 1, 4, 5, 6, 8, 9, 16], .clashSub [0, 1, 3, 4, 5, 10, 12]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f (f z (f y y)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0942

/-!
## H0987
Law as stored: x = y*((x*y)*(z*(y*y)))
Program (stored text, orientation law): S(x,y,h1) => C(y,<h1,<z,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:1028 (id H0987, kind mask)
-/
namespace Cert_H0987

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 3) (.node (.var 2) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.var 2) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .clash, .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 5, 6, 9], .clashSub [0, 1, 4, 5, 7, 8], .split 1 [false], .clashSub [0, 2, 3, 4, 7], .clashSub [0, 1, 3, 4, 5, 6, 7, 9]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f z (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0987

/-!
## H1010
Law as stored: x = y*(((x*y)*y)*((y*y)*(z*(y*y))))
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) => C(y,<h2,<<y,y>,<z,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1051 (id H1010, kind mask)
-/
namespace Cert_H1010

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 4) (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.opq (.var 0) (.var 1)) (.var 1)) (.free (.free (.var 1) (.var 1)) (.free (.var 2) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1))))]
def I : List Ins := [.nobr, .nobr, .clash, .clashSub [0, 1], .split 1 [true], .clashSub [0, 2, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 7, 9], .clashSub [1, 2, 4], .split 1 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 7, 8, 9]]
def IF : List EIns := [.split 0 [true], .split 0 [false], .split 0 [true], .split 0 [false], .same, .clash, .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .split 3 [false], .split 3 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x y) y) (f (f y y) (f z (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1010

/-!
## H1038
Law as stored: x = y*((x*y)*((x*(z*(w*w)))*(y*y)))
Program (stored text, orientation law): S(x,y,h1) & S(x,<z,<w,w>>,h2) => C(y,<h1,<h2,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:1079 (id H1038, kind mask)
-/
namespace Cert_H1038

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 4)), ((.var 0), (.node (.var 2) (.node (.var 3) (.var 3))), (.var 5))], head := ((.var 1), (.node (.var 4) (.node (.var 5) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.node (.var 3) (.var 3)))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.opq (.var 0) (.free (.var 2) (.free (.var 3) (.var 3)))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.node (.var 3) (.var 3))))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 5, 6, 12], .clashSub [0, 1, 4, 5, 7, 8], .split 2 [false], .clashSub [0, 2, 3, 4, 10], .clashSub [0, 1, 3, 4, 5, 6, 10, 12], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 5, 6, 14], .clashSub [0, 1, 4, 5, 7, 8], .split 4 [false], .clashSub [0, 2, 3, 4, 12], .clashSub [0, 1, 3, 4, 5, 6, 12, 14]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x y) (f (f x (f z (f w w))) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holdsF cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1038

/-!
## H1052
Law as stored: x = (y*y)*((x*y)*((z*(y*z))*y))
Program (stored text, orientation law): S(x,y,h1) & S(y,z,h2) => C(<y,y>,<h1,<<z,h2>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1093 (id H1052, kind mask)
-/
namespace Cert_H1052

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 3) (.node (.node (.var 2) (.var 4)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 2) (.node (.var 1) (.var 2))) (.var 1))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.free (.var 2) (.opq (.var 1) (.var 2))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 7], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3], .split 0 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 5, 7, 8, 9, 10], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 2, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 4, 5, 8]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x y) (f (f z (f y z)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1052

/-!
## H1056
Law as stored: x = (((y*y)*z)*((y*(y*x))*y))*y
Program (stored text, orientation law): S(<y,y>,z,h1) & S(y,x,h2) & S(y,h2,h3) => C(<h1,<h3,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1097 (id H1056, kind mask)
-/
namespace Cert_H1056

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 3) (.node (.var 5) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.var 1) (.node (.var 1) (.var 0))) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.free (.var 1) (.var 1)) (.var 2)) (.free (.opq (.var 1) (.opq (.var 1) (.var 0))) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.clash, .br [false, true], .br [false, false], .br [false, true], .split 0 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 0 [true], .clashSub [0, 1, 2, 3, 6, 7], .split 0 [true], .clashSub [0, 1, 5, 6, 7, 8], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6], .clashSub [1, 2, 3], .br [false, false], .split 4 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 0 [true], .clashSub [0, 1, 2, 3, 8, 9], .split 0 [true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 6, 7, 8, 9, 14, 15], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6], .split 4 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [true], .clashSub [0, 1, 2, 3, 10, 11], .split 1 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .split 3 [false], .split 3 [false], .clashSub [0, 1, 5, 7, 11, 12, 13, 14], .clashSub [0, 1, 3], .clashSub [0, 1, 6, 8, 12, 13, 14, 15], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6, 7, 8, 15, 16], .split 0 [true], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 4, 6, 7, 9, 11], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 11, 13, 15], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 6, 7, 9, 11, 12, 14, 16], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 5, 7, 8, 10, 12], .clashSub [0, 1, 3, 4, 7, 9], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 6, 8, 9, 11, 13], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 13, 15, 17], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 6, 7, 11, 13, 14, 16, 18], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 7, 9, 10, 12, 14], .clashSub [0, 1, 3, 4, 9, 11], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 7, 9]]
def IF : List EIns := [.split 0 [false], .split 1 [true], .split 0 [true], .split 0 [false], .split 1 [true], .split 0 [true], .same, .split 1 [false], .split 1 [false], .clash, .clash, .clash, .split 1 [false], .split 1 [false], .clash, .clash, .clash, .split 1 [true], .split 0 [true], .same, .split 1 [false], .split 1 [false], .clash, .clash, .clash, .split 1 [false], .split 1 [false], .clash, .clash, .clash, .split 4 [false], .split 4 [false], .split 1 [false], .split 1 [false], .clash, .clash, .clash, .clash, .same, .split 3 [false], .clash, .split 4 [false], .split 4 [false], .split 1 [false], .split 1 [false], .clash, .clash, .clash, .clash, .same, .split 1 [true], .split 0 [true], .split 0 [false], .split 1 [true], .split 0 [true], .same, .split 1 [false], .split 1 [false], .clash, .clash, .clash, .split 1 [false], .split 1 [false], .clash, .clash, .clash, .split 1 [true], .split 0 [true], .same, .split 1 [false], .split 1 [false], .clash, .clash, .clash, .split 1 [false], .split 1 [false], .clash, .clash, .clash, .split 4 [false], .split 4 [false], .split 1 [false], .split 1 [false], .clash, .clash, .clash, .clash, .same, .split 3 [false], .clash, .split 4 [false], .split 4 [false], .split 1 [false], .split 1 [false], .clash, .clash, .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) z) (f (f y (f y x)) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1056

/-!
## H1080
Law as stored: x = (((y*z)*y)*(y*((x*x)*x)))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,<<x,x>,x>,h2) => C(<<h1,y>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:1121 (id H1080, kind mask)
-/
namespace Cert_H1080

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.node (.node (.var 0) (.var 0)) (.var 0)), (.var 4))], head := ((.node (.node (.var 3) (.var 1)) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.opq (.var 1) (.free (.free (.var 0) (.var 0)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 0)))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 1, 2], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 3, 5, 6, 7, 8, 11, 12], .split 0 [true], .split 0 [true], .split 1 [false], .clashSub [0, 1, 3, 6, 7, 8, 9, 10], .clashSub [0, 1, 4, 5, 6, 7, 8, 12, 13], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 12, 13], .clashSub [0, 1, 3, 5, 6, 7, 14, 15], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 12, 13], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 14, 15], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 14, 15], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 16, 17], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1], .clashSub [0, 1, 2], .br [false, false], .split 3 [false], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 8, 9, 10], .split 1 [true], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 7, 11], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 12], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 14], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 14], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 16]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) y) (f y (f (f x x) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1080

/-!
## H1090
Law as stored: x = (((y*((y*y)*z))*(y*x))*y)*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<y,<<y,y>,z>>,h1>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1131 (id H1090, kind mask)
-/
namespace Cert_H1090

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 2))) (.var 3)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 2))) (.node (.var 1) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.free (.free (.var 1) (.var 1)) (.var 2))) (.opq (.var 1) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 2], .clash, .nobr, .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f y y) z)) (f y x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1090

/-!
## H1092
Law as stored: x = (((y*z)*y)*((y*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(<y,y>,x,h2) => C(<<h1,y>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:1133 (id H1092, kind mask)
-/
namespace Cert_H1092

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.node (.var 1) (.var 1)), (.var 0), (.var 4))], head := ((.node (.node (.var 3) (.var 1)) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.opq (.free (.var 1) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .br [false, false], .split 0 [true], .clash, .split 0 [true], .clashSub [0, 1, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 8, 9, 10], .clashSub [0, 1, 3, 5, 6, 10, 11, 12], .split 0 [true], .split 0 [true], .clashSub [0, 1, 2, 8, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 11, 12], .clashSub [0, 1, 3, 5, 6, 7, 13, 14], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 12, 13, 14], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 16], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1], .br [false, true], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9], .split 1 [true], .split 1 [true], .clashSub [0, 1, 3, 5, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 8, 11], .clashSub [0, 1, 3, 5, 6, 8, 10, 13], .split 1 [false], .clashSub [0, 1, 3, 5, 7], .clashSub [0, 1, 3, 5, 7, 9]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) y) (f (f y y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1092

/-!
## H1095
Law as stored: x = (y*((y*((y*y)*z))*((y*x)*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,x,h2) => C(<y,<<y,<<y,y>,z>>,h2>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1136 (id H1095, kind mask)
-/
namespace Cert_H1095

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 2))) (.var 4))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 2))) (.node (.node (.var 1) (.var 0)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 1) (.free (.free (.var 1) (.var 1)) (.var 2))) (.opq (.opq (.var 1) (.var 0)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 2], .clash, .nobr, .nobr, .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3]]
def IF : List EIns := [.split 0 [true], .split 0 [false], .split 1 [true], .same, .split 2 [true], .clash, .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .clash, .clash, .split 3 [false], .split 3 [false], .split 2 [true], .same, .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f (f y y) z)) (f (f y x) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1095

/-!
## H1111
Law as stored: x = (((y*x)*y)*(y*z))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) => C(<<h1,y>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:1151 (id H1111, kind mask)
-/
namespace Cert_H1111

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.var 3) (.var 1)) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.var 1) (.var 2))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.opq (.var 1) (.var 2)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .split 0 [true], .clash, .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 10], .split 0 [true], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 12, 13], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 12, 13], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .split 1 [true], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 3, 4, 5, 6, 7, 9], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 12], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 12], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 14]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y x) y) (f y z)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1111

#print axioms Cert_H0558.model
#print axioms Cert_H0633.model
#print axioms Cert_H0658.model
#print axioms Cert_H0723.model
#print axioms Cert_H0730.model
#print axioms Cert_H0899.model
#print axioms Cert_H0902.model
#print axioms Cert_H0921.model
#print axioms Cert_H0936.model
#print axioms Cert_H0942.model
#print axioms Cert_H0987.model
#print axioms Cert_H1010.model
#print axioms Cert_H1038.model
#print axioms Cert_H1052.model
#print axioms Cert_H1056.model
#print axioms Cert_H1080.model
#print axioms Cert_H1090.model
#print axioms Cert_H1092.model
#print axioms Cert_H1095.model
#print axioms Cert_H1111.model

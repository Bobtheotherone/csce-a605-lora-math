import ClauseReflectF
open ClauseReflect

/-!
# clauseF batch Batch_clauseF_20261120_160211_005
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H3533
Law as stored: x = (y*y)*((x*y)*(z*(y*y)))
Program (stored text, orientation law): S(x,y,h1) => C(<y,y>,<h1,<z,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:3529 (id H3533, kind mask)
-/
namespace Cert_H3533

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.node (.var 1) (.var 1)), (.node (.var 3) (.node (.var 2) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.var 2) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 5], .split 0 [false], .clashSub [0, 2, 3, 5, 8], .clashSub [0, 1, 4, 5, 7, 10], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 7], .split 0 [false], .clashSub [0, 2, 5, 9, 10], .clashSub [0, 1, 4, 5, 7, 12], .split 1 [false], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1, 3, 4, 5, 7, 9, 10]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x y) (f z (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3533

/-!
## H3539
Law as stored: x = (((y*z)*y)*(y*(x*x)))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,<x,x>,h2) => C(<<h1,y>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:3535 (id H3539, kind mask)
-/
namespace Cert_H3539

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.node (.var 0) (.var 0)), (.var 4))], head := ((.node (.node (.var 3) (.var 1)) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 1) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.opq (.var 1) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0)))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3, 5, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 3, 5, 6, 7, 8, 10, 11], .split 0 [true], .split 0 [true], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 9], .clashSub [0, 1, 4, 5, 6, 7, 8, 11, 12], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 11, 12], .clashSub [0, 1, 3, 5, 6, 7, 13, 14], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 11, 12], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 13, 14], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 13, 14], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 15, 16], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1], .br [false, false], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .split 1 [true], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 8], .clashSub [0, 1, 3, 4, 5, 6, 7, 10], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 11], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 13], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 13], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 15]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) y) (f y (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3539

/-!
## H3582
Law as stored: x = (((y*y)*((y*z)*y))*(y*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<<<y,y>,<h1,y>>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:3577 (id H3582, kind mask)
-/
namespace Cert_H3582

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.node (.var 3) (.var 1))) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 1) (.var 2)) (.var 1))) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 1) (.var 2)) (.var 1))) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2, 3, 6], .split 3 [false], .clashSub [0, 1, 4, 6, 9], .clashSub [0, 1, 3, 4, 5, 6, 8, 11], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 2, 6], .br [false, false], .clashSub [0, 1, 2, 3, 8], .split 3 [false], .clashSub [0, 1, 4, 6, 11], .clashSub [0, 1, 3, 4, 5, 6, 8, 13]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f (f y z) y)) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3582

/-!
## H3591
Law as stored: x = ((y*z)*((y*((x*x)*x))*(y*y)))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,<<x,x>,x>,h2) => C(<h1,<h2,<y,y>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3586 (id H3591, kind mask)
-/
namespace Cert_H3591

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.node (.node (.var 0) (.var 0)) (.var 0)), (.var 4))], head := ((.node (.var 3) (.node (.var 4) (.node (.var 1) (.var 1)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 0))) (.node (.var 1) (.var 1)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 1) (.free (.free (.var 0) (.var 0)) (.var 0))) (.free (.var 1) (.var 1))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 0)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 3, 5, 6, 7, 8, 9], .split 0 [true], .clashSub [0, 1, 2, 3, 5, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 11], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 13], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 10], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 13], .clashSub [0, 3, 7, 8, 9, 11, 12, 13, 14], .clashSub [0, 1], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 1, 4, 5, 10], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 10, 11], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 5 [false], .clashSub [0, 1, 2, 3, 4, 10, 11], .clashSub [0, 1, 3, 4, 5, 6, 12, 13]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f y (f (f x x) x)) (f y y))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3591

/-!
## H3619
Law as stored: x = y*(z*(y*(y*(x*y))))
Program (stored text, orientation law): S(x,y,h1) => C(y,<z,<y,<y,h1>>>,x)
Provenance: runs8/sweep/clause.jsonl:3613 (id H3619, kind mask)
-/
namespace Cert_H3619

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 2) (.node (.var 1) (.node (.var 1) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 2) (.node (.var 1) (.node (.var 1) (.node (.var 0) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 2) (.free (.var 1) (.free (.var 1) (.opq (.var 0) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clash, .split 0 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 7, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 1, 4, 5, 6, 7, 9]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f z (f y (f y (f x y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3619

/-!
## H3668
Law as stored: x = (y*((y*((y*y)*z))*((x*y)*x)))*y
Program (stored text, orientation law): S(x,y,h1) & S(h1,x,h2) => C(<y,<<y,<<y,y>,z>>,h2>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3662 (id H3668, kind mask)
-/
namespace Cert_H3668

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 2))) (.var 4))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 2))) (.node (.node (.var 0) (.var 1)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 1) (.free (.free (.var 1) (.var 1)) (.var 2))) (.opq (.opq (.var 0) (.var 1)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 2], .clash, .nobr, .nobr, .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .split 1 [true], .same, .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .split 0 [false], .clash, .clash, .clash, .split 0 [false], .split 0 [false], .split 0 [true], .split 0 [false], .clash, .same, .split 2 [false], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .split 0 [true], .split 0 [false], .clash, .same, .split 2 [false], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .split 0 [false], .split 0 [true], .split 0 [false], .clash, .same, .split 2 [false], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .split 0 [true], .split 0 [false], .clash, .same, .split 2 [false], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [true], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .split 2 [false], .same, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 0 [false], .split 0 [true], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .split 2 [false], .same, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .split 0 [false], .split 0 [true], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .split 2 [false], .same, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .split 0 [true], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .split 2 [false], .same, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f (f y y) z)) (f (f x y) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3668

/-!
## H3741
Law as stored: x = y*((x*y)*((y*y)*(z*(y*y))))
Program (stored text, orientation law): S(x,y,h1) => C(y,<h1,<<y,y>,<z,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3735 (id H3741, kind mask)
-/
namespace Cert_H3741

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 3) (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.free (.var 1) (.var 1)) (.free (.var 2) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.nobr, .clash, .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 7], .clashSub [0, 1, 4, 5, 7, 9], .clashSub [1, 2, 4], .split 0 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 7, 8, 9]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f (f y y) (f z (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3741

/-!
## H3749
Law as stored: x = (((y*x)*((y*y)*y))*(x*z))*y
Program (stored text, orientation law): S(y,x,h1) & S(x,z,h2) => C(<<h1,<<y,y>,y>>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:3743 (id H3749, kind mask)
-/
namespace Cert_H3749

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.node (.var 3) (.node (.node (.var 1) (.var 1)) (.var 1))) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 0)) (.node (.node (.var 1) (.var 1)) (.var 1))) (.node (.var 0) (.var 2))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 0)) (.free (.free (.var 1) (.var 1)) (.var 1))) (.opq (.var 0) (.var 2)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2, 3, 6], .split 2 [false], .clashSub [0, 1, 4, 6, 9], .clashSub [0, 1, 3, 4, 5, 6, 8, 11], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .br [false, false], .split 2 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 9, 10, 12, 13], .clashSub [0, 1, 3, 5, 6, 7, 8, 11, 12, 14, 15], .split 0 [true], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 10, 12, 13], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 15, 16], .clashSub [0, 1, 3, 5, 6, 7, 10, 11, 12, 13, 14, 17, 18], .clashSub [0, 1, 3, 4, 5, 6, 9, 11], .split 0 [false], .split 0 [true], .split 2 [false], .clashSub [0, 1, 2, 3, 8, 9, 10, 11, 12], .clashSub [0, 1, 3, 4, 5, 10, 11, 12, 13, 14], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 11, 12, 14, 15], .clashSub [0, 1, 3, 4, 6, 7, 8, 13, 14, 16, 17], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 13, 14, 16, 17], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 15, 16, 18, 19], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16, 17], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 13, 14, 17, 18], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 16, 19, 20], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 10, 11, 12, 13, 15, 16, 19, 20], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 12, 13, 14, 15, 17, 18, 21, 22]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y x) (f (f y y) y)) (f x z)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3749

/-!
## H3792
Law as stored: x = y*(((x*y)*(((z*(y*y))*y)*y))*y)
Program (stored text, orientation law): S(x,y,h1) => C(y,<<h1,<<<z,<y,y>>,y>,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3786 (id H3792, kind mask)
-/
namespace Cert_H3792

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.node (.var 3) (.node (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.var 1)) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.var 1)) (.var 1))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.opq (.var 0) (.var 1)) (.free (.free (.free (.var 2) (.free (.var 1) (.var 1))) (.var 1)) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.nobr, .clash, .clashSub [1, 2], .clash, .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x y) (f (f (f z (f y y)) y) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3792

/-!
## H3817
Law as stored: x = (((y*x)*(y*y))*((x*x)*z))*y
Program (stored text, orientation law): S(y,x,h1) & S(<x,x>,z,h2) => C(<<h1,<y,y>>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:3810 (id H3817, kind mask)
-/
namespace Cert_H3817

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.node (.var 0) (.var 0)), (.var 2), (.var 4))], head := ((.node (.node (.var 3) (.node (.var 1) (.var 1))) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 2))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 0)) (.free (.var 1) (.var 1))) (.opq (.free (.var 0) (.var 0)) (.var 2)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clash, .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 11], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1], .br [false, false], .split 2 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 10, 11, 12, 13], .clashSub [0, 1, 3, 5, 6, 7, 8, 12, 13, 14, 15], .split 0 [true], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 10, 12, 13], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 13, 15, 16], .clashSub [0, 1, 3, 5, 6, 7, 10, 11, 12, 13, 14, 15, 17, 18], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 11], .split 0 [false], .split 0 [true], .split 2 [false], .clashSub [0, 1, 2, 3, 9, 10, 11, 12], .clashSub [0, 1, 3, 4, 5, 11, 12, 13, 14], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 12, 13, 14, 15], .clashSub [0, 1, 3, 4, 6, 7, 8, 14, 15, 16, 17], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 14, 15, 16, 17], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 16, 17, 18, 19], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16, 17], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 19, 20], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 19, 20], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21, 22]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y x) (f y y)) (f (f x x) z)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3817

/-!
## H3824
Law as stored: x = (((y*((y*y)*z))*y)*(z*x))*y
Program (stored text, orientation law): S(z,x,h1) => C(<<<y,<<y,y>,z>>,y>,h1>,y,x)
Provenance: runs8/sweep/clause.jsonl:3817 (id H3824, kind mask)
-/
namespace Cert_H3824

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 2))) (.var 1)) (.var 3)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 2))) (.var 1)) (.node (.var 2) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.free (.free (.var 1) (.var 1)) (.var 2))) (.var 1)) (.opq (.var 2) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.clash, .split 0 [true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .clash, .clashSub [0, 1, 2], .nobr, .clashSub [0, 2, 3, 4, 5]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f y y) z)) y) (f z x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3824

/-!
## H3826
Law as stored: x = y*(y*((x*y)*(z*(y*(w*y)))))
Program (stored text, orientation law): S(x,y,h1) & S(w,y,h2) => C(y,<y,<h1,<z,<y,h2>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3819 (id H3826, kind mask)
-/
namespace Cert_H3826

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 4)), ((.var 3), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.var 4) (.node (.var 2) (.node (.var 1) (.var 5))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.var 1) (.node (.var 3) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.free (.var 2) (.free (.var 1) (.opq (.var 3) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clash, .clashSub [0, 1, 2, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 2, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .split 0 [true], .clashSub [0, 2, 3, 4, 5, 8], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 7, 8, 9, 10], .split 2 [false], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [0, 1, 3, 4, 5, 9, 11], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .split 0 [true], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [0, 1, 3, 5, 6, 7, 8, 10], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 11], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 11, 13], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 8, 9, 10, 11, 13], .clashSub [0, 1, 3, 4, 7, 8, 10, 11, 12, 13, 15], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f y (f (f x y) (f z (f y (f w y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holdsF cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3826

/-!
## H3844
Law as stored: x = ((((y*z)*y)*(y*x))*y)*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<<<h1,y>,h2>,y>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:3836 (id H3844, kind mask)
-/
namespace Cert_H3844

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 4)) (.var 1)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 1) (.var 0))) (.var 1)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.opq (.var 1) (.var 0))) (.var 1))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 5, 6], .clashSub [1, 4], .clashSub [1, 5], .clashSub [1, 3], .br [false, false], .split 3 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 1, 3, 6, 7, 8], .clashSub [1, 6], .clashSub [1, 7], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [1, 8], .clashSub [1, 9]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f y x)) y) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3844

/-!
## H3886
Law as stored: x = ((y*((x*x)*((z*(w*w))*z)))*y)*y
Program (stored text, orientation law): S(z,<w,w>,h1) & S(y,<<x,x>,<h1,z>>,h2) => C(<h2,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3877 (id H3886, kind mask)
-/
namespace Cert_H3886

def P : Program := [{ prem := [((.var 2), (.node (.var 3) (.var 3)), (.var 4)), ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 4) (.var 2))), (.var 5))], head := ((.node (.var 5) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.node (.var 2) (.node (.var 3) (.var 3))) (.var 2)))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.free (.free (.var 0) (.var 0)) (.free (.opq (.var 2) (.free (.var 3) (.var 3))) (.var 2)))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 3))))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.node (.var 2) (.node (.var 3) (.var 3))) (.var 2))))))]
def I : List Ins := [.clash, .clashSub [0, 1], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 4, 6, 7], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 1 [true], .clashSub [0, 1, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 9], .clashSub [0, 1, 3, 5, 6, 11], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 1 [true], .clashSub [0, 1, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 11], .clashSub [0, 1, 3, 5, 6, 13], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f (f x x) (f (f z (f w w)) z))) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holdsF cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3886

/-!
## H3929
Law as stored: x = ((y*((x*x)*z))*y)*y
Program (stored text, orientation law): S(y,<<x,x>,z>,h1) => C(<h1,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3920 (id H3929, kind mask)
-/
namespace Cert_H3929

def P : Program := [{ prem := [((.var 1), (.node (.node (.var 0) (.var 0)) (.var 2)), (.var 3))], head := ((.node (.var 3) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 2))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.free (.free (.var 0) (.var 0)) (.var 2))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 2)))))]
def I : List Ins := [.clash, .split 0 [true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f x x) z)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3929

/-!
## H3957
Law as stored: x = ((((y*y)*z)*y)*(y*x))*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<<y,y>,z>,y>,h1>,y,x)
Provenance: runs8/sweep/clause.jsonl:3947 (id H3957, kind mask)
-/
namespace Cert_H3957

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 1)) (.var 3)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 1)) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.var 1)) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .split 0 [true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .clashSub [0, 2, 3], .br [false, false], .clash, .split 1 [false], .clashSub [0, 1, 4, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) z) y) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3957

/-!
## H3960
Law as stored: x = y*(y*(((x*y)*y)*(z*(y*y))))
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) => C(y,<y,<h2,<z,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3950 (id H3960, kind mask)
-/
namespace Cert_H3960

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 4) (.node (.var 2) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.node (.var 2) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.opq (.opq (.var 0) (.var 1)) (.var 1)) (.free (.var 2) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1))))]
def I : List Ins := [.nobr, .nobr, .clash, .clashSub [1, 2], .split 1 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 7, 8, 9], .clash]
def IF : List EIns := [.split 0 [true], .split 0 [false], .split 0 [true], .split 0 [false], .same, .clash, .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .split 3 [false], .split 3 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f x y) y) (f z (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3960

/-!
## H3967
Law as stored: x = y*((x*y)*((x*z)*(y*y)))
Program (stored text, orientation law): S(x,y,h1) & S(x,z,h2) => C(y,<h1,<h2,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:3957 (id H3967, kind mask)
-/
namespace Cert_H3967

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.var 4) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 7], .br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 5, 6, 10], .clashSub [0, 1, 4, 5, 7, 8], .split 2 [false], .clashSub [0, 2, 3, 4, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 10], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 5, 6, 12], .clashSub [0, 1, 4, 5, 7, 8], .split 4 [false], .clashSub [0, 2, 3, 4, 10], .clashSub [0, 1, 3, 4, 5, 6, 10, 12]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f (f x z) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3967

/-!
## H3968
Law as stored: x = y*(y*(y*((x*y)*(z*(w*(y*w))))))
Program (stored text, orientation law): S(x,y,h1) & S(y,w,h2) => C(y,<y,<y,<h1,<z,<w,h2>>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3958 (id H3968, kind mask)
-/
namespace Cert_H3968

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 4)), ((.var 1), (.var 3), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.var 1) (.node (.var 4) (.node (.var 2) (.node (.var 3) (.var 5)))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.var 3) (.node (.var 1) (.var 3))))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.free (.var 2) (.free (.var 3) (.opq (.var 1) (.var 3)))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 1, 2, 6], .clashSub [1, 2, 3, 7], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 8], .clashSub [1, 2, 3, 9], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 4, 5, 6, 7], .split 2 [false], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [0, 1, 3, 4, 5, 9, 11], .split 2 [false], .clashSub [0, 2, 3, 4, 8, 10], .clashSub [0, 1, 4, 5, 6, 10, 12], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 10], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 12], .split 4 [false], .clashSub [0, 1, 2, 3, 9, 11], .clashSub [0, 1, 3, 4, 5, 11, 13], .split 4 [false], .clashSub [0, 2, 3, 4, 10, 12], .clashSub [0, 1, 4, 5, 6, 12, 14]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f y (f y (f (f x y) (f z (f w (f y w)))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holdsF cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3968

#print axioms Cert_H3533.model
#print axioms Cert_H3539.model
#print axioms Cert_H3582.model
#print axioms Cert_H3591.model
#print axioms Cert_H3619.model
#print axioms Cert_H3668.model
#print axioms Cert_H3741.model
#print axioms Cert_H3749.model
#print axioms Cert_H3792.model
#print axioms Cert_H3817.model
#print axioms Cert_H3824.model
#print axioms Cert_H3826.model
#print axioms Cert_H3844.model
#print axioms Cert_H3886.model
#print axioms Cert_H3929.model
#print axioms Cert_H3957.model
#print axioms Cert_H3960.model
#print axioms Cert_H3967.model
#print axioms Cert_H3968.model

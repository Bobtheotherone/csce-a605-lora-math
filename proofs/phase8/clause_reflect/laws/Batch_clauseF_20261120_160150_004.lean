import ClauseReflectF
open ClauseReflect

/-!
# clauseF batch Batch_clauseF_20261120_160150_004
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H2722
Law as stored: x = ((((y*z)*y)*y)*(z*x))*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(z,x,h2) => C(<<<h1,y>,y>,h2>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2732 (id H2722, kind mask)
-/
namespace Cert_H2722

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 1)) (.var 4)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.node (.var 2) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.opq (.var 2) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .split 0 [true], .clash, .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12], .br [false, false], .split 0 [true], .clashSub [0, 1, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 10, 11, 12], .clashSub [0, 1, 3, 4, 6, 8, 9, 12, 13, 14], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10, 11], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 11, 12, 13], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 3, 4, 6, 7, 8, 9], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 3, 5, 6], .br [false, true], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1], .split 0 [false], .split 0 [true], .clashSub [0, 1, 3, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 12], .clashSub [1, 5, 8, 14], .split 0 [true], .clashSub [0, 1, 2, 5, 11], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 8, 14], .clashSub [1, 5, 10, 16]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .split 1 [true], .same, .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clash, .split 0 [true], .clash, .split 1 [false], .clash, .clash, .split 0 [false], .split 0 [false], .clash, .clash, .split 0 [true], .clash, .split 1 [false], .clash, .clash, .split 0 [false], .split 0 [false], .split 0 [true], .split 0 [false], .clash, .same, .split 1 [false], .clash, .split 0 [false], .clash, .clash, .split 0 [true], .split 0 [false], .clash, .same, .split 1 [false], .clash, .split 0 [false], .clash, .clash, .split 0 [false], .split 0 [true], .split 0 [false], .clash, .same, .split 1 [false], .clash, .split 0 [false], .clash, .clash, .split 0 [true], .split 0 [false], .clash, .same, .split 1 [false], .clash, .split 0 [false], .clash, .clash, .split 0 [false], .split 0 [false], .split 1 [false], .clash, .split 0 [true], .split 0 [true], .same, .split 1 [false], .clash, .split 0 [false], .clash, .clash, .split 2 [false], .split 1 [false], .clash, .split 0 [false], .clash, .clash, .same, .split 1 [false], .clash, .split 0 [true], .split 0 [true], .same, .split 1 [false], .clash, .split 0 [false], .clash, .clash, .split 2 [false], .split 1 [false], .clash, .split 0 [false], .clash, .clash, .same, .split 0 [false], .split 1 [false], .clash, .split 0 [true], .split 0 [true], .same, .split 1 [false], .clash, .split 0 [false], .clash, .clash, .split 2 [false], .split 1 [false], .clash, .split 0 [false], .clash, .clash, .same, .split 1 [false], .clash, .split 0 [true], .split 0 [true], .same, .split 1 [false], .clash, .split 0 [false], .clash, .clash, .split 2 [false], .split 1 [false], .clash, .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) y) (f z x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2722

/-!
## H2748
Law as stored: x = (((((y*y)*z)*(y*y))*y)*(y*x))*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<<<y,y>,z>,<y,y>>,y>,h1>,y,x)
Provenance: runs8/sweep/clause.jsonl:2758 (id H2748, kind mask)
-/
namespace Cert_H2748

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 1))) (.var 1)) (.var 3)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 1))) (.var 1)) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.free (.var 1) (.var 1))) (.var 1)) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .split 0 [true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .clashSub [0, 1], .clashSub [0, 3, 4], .clashSub [0, 2, 4, 5], .nobr, .clashSub [0, 2, 3, 5]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) z) (f y y)) y) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2748

/-!
## H2750
Law as stored: x = y*((x*(y*y))*(y*(z*y)))
Program (stored text, orientation law): S(x,<y,y>,h1) & S(z,y,h2) => C(y,<h1,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:2760 (id H2750, kind mask)
-/
namespace Cert_H2750

def P : Program := [{ prem := [((.var 0), (.node (.var 1) (.var 1)), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 1) (.node (.var 2) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.free (.var 1) (.var 1))) (.free (.var 1) (.opq (.var 2) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 1))))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [true], .clashSub [0, 4, 5, 6, 7, 8, 9], .split 1 [true], .clashSub [0, 2, 7, 11, 12], .split 0 [false], .clashSub [0, 2, 3, 5, 10, 14, 15], .clashSub [0, 1, 4, 5, 7, 12, 16, 17], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10], .br [false, true], .clashSub [0, 1, 2], .split 0 [true], .split 0 [true], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 8, 9, 10], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 11, 12], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 11, 13, 14], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 11, 13, 14], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 11, 13, 15, 16], .split 0 [false], .split 1 [true], .clashSub [0, 1, 4, 7, 8], .split 0 [false], .clashSub [0, 2, 3, 10, 11], .clashSub [0, 1, 4, 5, 12, 13], .split 1 [true], .split 0 [true], .clashSub [0, 1, 7, 10, 11], .split 0 [false], .clashSub [0, 2, 3, 4, 10, 13, 14], .clashSub [0, 1, 4, 5, 6, 12, 15, 16], .split 0 [false], .clashSub [0, 2, 3, 12, 13], .clashSub [0, 1, 4, 5, 14, 15]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y y)) (f y (f z y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2750

/-!
## H2755
Law as stored: x = ((y*z)*((y*x)*(y*y)))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<h1,<h2,<y,y>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2765 (id H2755, kind mask)
-/
namespace Cert_H2755

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.var 3) (.node (.var 4) (.node (.var 1) (.var 1)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.var 1)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 1) (.var 0)) (.free (.var 1) (.var 1))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 3, 5, 6, 7, 8, 9], .split 0 [true], .clashSub [0, 1, 2, 3, 5, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 11], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 11], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 13], .br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 3, 5, 6, 7, 8, 9], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 5 [false], .clashSub [0, 1, 2, 3, 4, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 10, 11]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f y x) (f y y))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2755

/-!
## H2822
Law as stored: x = ((((y*x)*((y*y)*z))*(y*x))*y)*y
Program (stored text, orientation law): S(y,x,h1) & S(y,x,h2) => C(<<<h1,<<y,y>,z>>,h2>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2832 (id H2822, kind mask)
-/
namespace Cert_H2822

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 3) (.node (.node (.var 1) (.var 1)) (.var 2))) (.var 4)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.node (.node (.var 1) (.var 1)) (.var 2))) (.node (.var 1) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 0)) (.free (.free (.var 1) (.var 1)) (.var 2))) (.opq (.var 1) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clash, .br [false, true], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 2, 4], .split 0 [false], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 3, 5, 9], .clashSub [0, 1], .clashSub [0, 2], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .br [true, false], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 1, 3, 7, 9], .clashSub [0, 1, 5], .clashSub [0, 2, 6]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y x) (f (f y y) z)) (f y x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2822

/-!
## H2910
Law as stored: x = y*((y*(z*y))*(x*(y*y)))
Program (stored text, orientation law): S(z,y,h1) & S(x,<y,y>,h2) => C(y,<<y,h1>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:2916 (id H2910, kind mask)
-/
namespace Cert_H2910

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.node (.var 1) (.var 1)), (.var 4))], head := ((.var 1), (.node (.node (.var 1) (.var 3)) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.var 0) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 1) (.opq (.var 2) (.var 1))) (.opq (.var 0) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 1)))))]
def I : List Ins := [.br [false, false], .split 1 [true], .clash, .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [0, 1], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 10], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .split 3 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1], .br [false, true], .split 1 [true], .clashSub [0, 1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 10], .split 0 [false], .split 0 [false], .split 0 [true], .split 0 [true], .clashSub [0, 1, 3, 6, 7, 11], .split 1 [false], .clashSub [0, 2, 3, 6, 9, 10, 14], .clashSub [0, 1, 4, 5, 8, 11, 12, 16], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 4, 5, 7, 10, 11, 15], .split 1 [false], .clashSub [0, 2, 4, 5, 7], .clashSub [0, 1, 4, 5, 12, 15, 16, 20], .split 0 [true], .clashSub [0, 1, 2, 6, 7, 9, 12, 13, 17], .split 1 [false], .clashSub [0, 2, 3, 12, 15, 16, 20], .clashSub [0, 1, 4, 5, 14, 17, 18, 22], .split 0 [false], .split 0 [true], .clashSub [0, 1, 6, 7, 9, 12, 13, 17], .split 1 [false], .clashSub [0, 2, 3, 12, 15, 16, 20], .clashSub [0, 1, 4, 5, 14, 17, 18, 22], .split 0 [true], .clashSub [0, 1, 2, 8, 9, 11, 14, 15, 19], .split 1 [false], .clashSub [0, 2, 3, 14, 17, 18, 22], .clashSub [0, 1, 4, 5, 16, 19, 20, 24], .split 0 [true], .split 0 [true], .clashSub [0, 1, 5, 8, 9, 13], .split 1 [false], .clashSub [0, 2, 3, 8, 11, 12, 16], .clashSub [0, 1, 4, 5, 10, 13, 14, 18], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 4, 5, 9, 12, 13, 17], .split 1 [false], .clashSub [0, 2, 4, 5, 7], .clashSub [0, 1, 4, 5, 14, 17, 18, 22], .split 0 [true], .clashSub [0, 1, 2, 6, 7, 11, 14, 15, 19], .split 1 [false], .clashSub [0, 2, 3, 14, 17, 18, 22], .clashSub [0, 1, 4, 5, 16, 19, 20, 24], .split 0 [false], .split 0 [true], .clashSub [0, 1, 6, 7, 11, 14, 15, 19], .split 1 [false], .clashSub [0, 2, 3, 14, 17, 18, 22], .clashSub [0, 1, 4, 5, 16, 19, 20, 24], .split 0 [true], .clashSub [0, 1, 2, 8, 9, 13, 16, 17, 21], .split 1 [false], .clashSub [0, 2, 3, 16, 19, 20, 24], .clashSub [0, 1, 4, 5, 18, 21, 22, 26], .split 0 [true], .split 0 [true], .split 0 [true], .clashSub [0, 1, 2, 8, 9, 13], .split 1 [false], .clashSub [0, 2, 3, 5, 11, 12, 16], .clashSub [0, 1, 4, 5, 7, 13, 14, 18], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 4, 5, 6, 12, 13, 17], .split 1 [false], .clashSub [0, 2, 4, 5, 7], .clashSub [0, 1, 4, 5, 11, 17, 18, 22], .split 0 [true], .clashSub [0, 1, 2, 6, 7, 8, 14, 15, 19], .split 1 [false], .clashSub [0, 2, 3, 11, 17, 18, 22], .clashSub [0, 1, 4, 5, 13, 19, 20, 24], .split 0 [false], .split 0 [true], .clashSub [0, 1, 6, 7, 8, 14, 15, 19], .split 1 [false], .clashSub [0, 2, 3, 11, 17, 18, 22], .clashSub [0, 1, 4, 5, 13, 19, 20, 24], .split 0 [true], .clashSub [0, 1, 2, 8, 9, 10, 16, 17, 21], .split 1 [false], .clashSub [0, 2, 3, 13, 19, 20, 24], .clashSub [0, 1, 4, 5, 15, 21, 22, 26], .split 1 [false], .clashSub [0, 2, 3, 9, 10], .clashSub [0, 1, 4, 5, 11, 12]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f y (f z y)) (f x (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2910

/-!
## H2997
Law as stored: x = y*((y*y)*((x*y)*(z*(y*y))))
Program (stored text, orientation law): S(x,y,h1) => C(y,<<y,y>,<h1,<z,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3002 (id H2997, kind mask)
-/
namespace Cert_H2997

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.node (.var 1) (.var 1)) (.node (.var 3) (.node (.var 2) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.var 1)) (.free (.var 2) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .nobr, .clashSub [0, 1], .clashSub [1, 3], .split 0 [true], .clashSub [0, 2, 3, 5], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8], .clashSub [0, 1, 4, 5, 7, 8, 10], .clashSub [0, 1, 2, 3]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f y y) (f (f x y) (f z (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2997

/-!
## H3039
Law as stored: x = y*(y*(((y*z)*(x*x))*y))
Program (stored text, orientation law): S(y,z,h1) & S(<h1,<x,x>>,y,h2) => C(y,<y,h2>,x)
Provenance: runs8/sweep/clause.jsonl:3043 (id H3039, kind mask)
-/
namespace Cert_H3039

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.node (.var 3) (.node (.var 0) (.var 0))), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.opq (.free (.opq (.var 1) (.var 2)) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 1 [true], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 5], .clashSub [0, 1], .split 1 [true], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 4, 5, 6, 7, 8], .split 3 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f y z) (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3039

/-!
## H3090
Law as stored: x = ((((y*x)*y)*y)*(y*z))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) => C(<<<h1,y>,y>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:3094 (id H3090, kind mask)
-/
namespace Cert_H3090

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 1)) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 1)) (.node (.var 1) (.var 2))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.var 1)) (.opq (.var 1) (.var 2)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clash, .br [false, false], .clashSub [0, 1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 8, 9]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y x) y) y) (f y z)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3090

/-!
## H3091
Law as stored: x = ((y*(((z*z)*w)*y))*((y*x)*y))*y
Program (stored text, orientation law): S(y,x,h1) => C(<<y,<<<z,z>,w>,y>>,<h1,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3095 (id H3091, kind mask)
-/
namespace Cert_H3091

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 2)) (.var 3)) (.var 1))) (.node (.var 4) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 2)) (.var 3)) (.var 1))) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.free (.var 2) (.var 2)) (.var 3)) (.var 1))) (.free (.opq (.var 1) (.var 0)) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 2], .clashSub [0, 2, 3], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 6, 7]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f (f (f z z) w) y)) (f (f y x) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holdsF cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3091

/-!
## H3105
Law as stored: x = ((y*z)*((((x*x)*y)*x)*y))*y
Program (stored text, orientation law): S(y,z,h1) & S(<<x,x>,y>,x,h2) => C(<h1,<h2,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3109 (id H3105, kind mask)
-/
namespace Cert_H3105

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0), (.var 4))], head := ((.node (.var 3) (.node (.var 4) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.node (.node (.var 0) (.var 0)) (.var 1)) (.var 0)) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.opq (.free (.free (.var 0) (.var 0)) (.var 1)) (.var 0)) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.node (.var 0) (.var 0)) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [true], .split 0 [true], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .br [false, false], .split 0 [true], .clashSub [0, 1, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 8, 9, 10], .split 0 [true], .clashSub [0, 1, 2, 3, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 10], .clashSub [0, 1, 3, 5, 6, 7, 8, 12], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 5, 6, 8], .split 0 [true], .clashSub [0, 1, 2, 3, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 12], .clashSub [0, 1, 3, 5, 6, 7, 8, 14], .clashSub [0, 1], .split 0 [true], .split 0 [true], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .br [false, false], .split 0 [true], .clashSub [0, 1, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 8, 9, 10], .split 3 [false], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 3, 4, 5, 9, 10], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 5, 6, 8], .split 5 [false], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [0, 1, 3, 4, 5, 11, 12]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f (f (f x x) y) x) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3105

/-!
## H3143
Law as stored: x = (((y*z)*y)*(y*(x*(x*x))))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,<x,<x,x>>,h2) => C(<<h1,y>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:3145 (id H3143, kind mask)
-/
namespace Cert_H3143

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.node (.var 0) (.node (.var 0) (.var 0))), (.var 4))], head := ((.node (.node (.var 3) (.var 1)) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 1) (.node (.var 0) (.node (.var 0) (.var 0))))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.opq (.var 1) (.free (.var 0) (.free (.var 0) (.var 0)))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 0) (.var 0))))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 1, 2], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3, 6, 7], .split 1 [false], .clashSub [0, 1, 5, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 7, 8, 11, 12], .split 0 [true], .split 0 [true], .split 1 [false], .clashSub [0, 1, 3, 6, 10], .clashSub [0, 1, 4, 5, 6, 7, 8, 12, 13], .split 1 [false], .clashSub [0, 1, 4, 5, 8, 9, 10, 11, 12, 13], .clashSub [0, 1, 3, 5, 6, 7, 14, 15], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 12, 13], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 14, 15], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 14, 15], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 16, 17], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1], .clashSub [0, 1, 2], .br [false, false], .split 3 [false], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 8, 9, 10], .split 1 [true], .split 2 [false], .clashSub [0, 1, 2, 5, 9], .clashSub [0, 1, 3, 4, 5, 6, 7, 11], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 12], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 14], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 14], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 16]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) y) (f y (f x (f x x)))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3143

/-!
## H3182
Law as stored: x = (((y*z)*((y*y)*(y*x)))*y)*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<<h1,<<y,y>,h2>>,y>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:3184 (id H3182, kind mask)
-/
namespace Cert_H3182

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.var 3) (.node (.node (.var 1) (.var 1)) (.var 4))) (.var 1)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 0)))) (.var 1)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 0)))) (.var 1))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 5], .clashSub [0, 1, 2, 6, 7], .clashSub [1, 5], .clashSub [1, 6], .clashSub [1, 3], .br [false, false], .clashSub [0, 3], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [1, 3, 8], .clashSub [1, 7], .clashSub [1, 8], .clashSub [0, 5], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 1, 4, 5, 6, 7, 9], .clashSub [1, 9], .clashSub [1, 10]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) (f (f y y) (f y x))) y) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3182

/-!
## H3266
Law as stored: x = (y*y)*((x*(y*y))*(y*(z*y)))
Program (stored text, orientation law): S(x,<y,y>,h1) & S(z,y,h2) => C(<y,y>,<h1,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:3267 (id H3266, kind mask)
-/
namespace Cert_H3266

def P : Program := [{ prem := [((.var 0), (.node (.var 1) (.var 1)), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 3) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 1) (.node (.var 2) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.opq (.var 0) (.free (.var 1) (.var 1))) (.free (.var 1) (.opq (.var 2) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 1))))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .clashSub [0, 1], .br [false, false], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 4, 5, 6, 7, 8], .split 1 [true], .clashSub [0, 1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 10, 12], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 11], .br [false, true], .split 1 [true], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 4, 5, 6, 7, 8], .split 0 [true], .split 0 [true], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 8, 9, 10], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 11, 13], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 11, 13, 15], .split 2 [false], .clashSub [0, 1, 6, 8, 9, 13, 15], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 11, 13, 15, 17], .split 0 [false], .split 1 [true], .clashSub [0, 1, 4, 7, 9], .split 0 [false], .clashSub [0, 2, 3, 10, 12], .clashSub [0, 1, 4, 5, 12, 14], .split 1 [true], .split 0 [true], .clashSub [0, 1, 7, 10, 12], .split 0 [false], .clashSub [0, 2, 3, 4, 10, 13, 15], .clashSub [0, 1, 4, 5, 6, 12, 15, 17], .split 0 [false], .clashSub [0, 2, 3, 12, 14], .clashSub [0, 1, 4, 5, 14, 16]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f y y)) (f y (f z y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3266

/-!
## H3287
Law as stored: x = y*(y*((x*y)*(z*(y*y))))
Program (stored text, orientation law): S(x,y,h1) => C(y,<y,<h1,<z,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3288 (id H3287, kind mask)
-/
namespace Cert_H3287

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.var 3) (.node (.var 2) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.free (.var 2) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.nobr, .clash, .clashSub [1, 2], .split 0 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 7, 8, 9], .clash]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x y) (f z (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3287

/-!
## H3291
Law as stored: x = (y*(y*y))*((x*y)*(((y*z)*y)*y))
Program (stored text, orientation law): S(x,y,h1) & S(y,z,h2) => C(<y,<y,y>>,<h1,<<h2,y>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3292 (id H3291, kind mask)
-/
namespace Cert_H3291

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.var 1) (.var 1))), (.node (.var 3) (.node (.node (.var 4) (.var 1)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.var 1)) (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1))))
def m0 : MTm := (.free (.var 1) (.free (.var 1) (.var 1)))
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 5], .clashSub [1, 3], .clashSub [1, 4], .clashSub [1, 2, 5], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 2, 3, 8], .clashSub [0, 1, 3, 4, 5, 8, 10], .clashSub [1, 5]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f y y)) (f (f x y) (f (f (f y z) y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3291

/-!
## H3371
Law as stored: x = (((y*y)*y)*((x*z)*(y*x)))*(y*y)
Program (stored text, orientation law): S(x,z,h1) & S(y,x,h2) => C(<<<y,y>,y>,<h1,h2>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:3370 (id H3371, kind mask)
-/
namespace Cert_H3371

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.var 3) (.var 4))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 0)))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.opq (.var 1) (.var 0))))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 5, 6], .clashSub [0, 1], .clashSub [0, 4, 5], .clashSub [0, 7, 8], .clashSub [0, 1], .br [false, true], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 7, 8], .clashSub [0, 1], .split 3 [true], .clashSub [0, 3, 5], .split 1 [false], .clashSub [0, 1, 3, 6, 8], .clashSub [0, 1, 3, 5, 8, 10]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 0 [false], .clash, .clash, .split 4 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) (f (f x z) (f y x))) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3371

/-!
## H3388
Law as stored: x = (((y*y)*(z*(y*y)))*(y*x))*y
Program (stored text, orientation law): S(z,<y,y>,h1) & S(y,x,h2) => C(<<<y,y>,h1>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:3386 (id H3388, kind mask)
-/
namespace Cert_H3388

def P : Program := [{ prem := [((.var 2), (.node (.var 1) (.var 1)), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.node (.var 1) (.var 1)))) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 2) (.free (.var 1) (.var 1)))) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 1))))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2, 3, 6], .split 3 [false], .clashSub [0, 1, 4, 6, 9], .clashSub [0, 1, 3, 4, 5, 6, 8, 11], .split 1 [true], .clashSub [0, 1, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 10], .clashSub [0, 1, 3, 5, 6, 12], .br [false, false], .clashSub [0, 1, 2, 3, 8], .split 3 [false], .clashSub [0, 1, 4, 6, 11], .clashSub [0, 1, 3, 4, 5, 6, 8, 13]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f z (f y y))) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3388

/-!
## H3417
Law as stored: x = (((y*x)*(y*y))*(x*z))*y
Program (stored text, orientation law): S(y,x,h1) & S(x,z,h2) => C(<<h1,<y,y>>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:3415 (id H3417, kind mask)
-/
namespace Cert_H3417

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.node (.var 3) (.node (.var 1) (.var 1))) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.var 1))) (.node (.var 0) (.var 2))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 0)) (.free (.var 1) (.var 1))) (.opq (.var 0) (.var 2)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clash, .br [false, false], .clashSub [0, 1, 2, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 10], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .br [false, false], .split 2 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 9, 10, 11, 12], .clashSub [0, 1, 3, 5, 6, 7, 8, 11, 12, 13, 14], .split 0 [true], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17], .clashSub [0, 1, 3, 4, 5, 6, 8, 10], .split 0 [false], .split 0 [true], .split 2 [false], .clashSub [0, 1, 2, 3, 8, 9, 10, 11], .clashSub [0, 1, 3, 4, 5, 10, 11, 12, 13], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 11, 12, 13, 14], .clashSub [0, 1, 3, 4, 6, 7, 8, 13, 14, 15, 16], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 13, 14, 15, 16], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 15, 16, 17, 18], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 13, 14], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 19], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 19], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 12, 13, 14, 15, 17, 18, 20, 21]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y x) (f y y)) (f x z)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3417

/-!
## H3502
Law as stored: x = (((y*(z*y))*(y*(y*x)))*y)*(y*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) & S(y,h2,h3) => C(<<<y,h1>,h3>,y>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:3498 (id H3502, kind mask)
-/
namespace Cert_H3502

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 3)) (.var 5)) (.var 1)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.var 1) (.node (.var 1) (.var 0)))) (.var 1)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.var 1) (.opq (.var 2) (.var 1))) (.opq (.var 1) (.opq (.var 1) (.var 0)))) (.var 1))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 6, 7], .clashSub [1, 5], .clashSub [1, 6], .clashSub [0, 8, 9], .clashSub [1, 7], .clashSub [1, 8], .clashSub [0, 4], .br [false, true], .br [false, true], .clashSub [1, 2, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 9], .clashSub [1, 7], .clashSub [1, 6]]
def IF : List EIns := [.split 0 [false], .split 1 [true], .split 0 [true], .split 0 [false], .split 1 [true], .split 0 [true], .same, .split 1 [false], .split 1 [false], .clash, .clash, .clash, .split 1 [false], .split 1 [false], .clash, .clash, .clash, .split 0 [false], .split 0 [false], .same, .clash, .clash, .split 3 [false], .split 3 [false], .split 3 [false], .split 1 [false], .split 1 [false], .clash, .clash, .clash, .clash, .same, .clash, .split 3 [false], .clash, .split 3 [false], .split 3 [false], .split 3 [false], .split 1 [false], .split 1 [false], .clash, .clash, .clash, .clash, .same, .clash, .split 0 [false], .split 0 [false], .split 1 [false], .split 1 [false], .same, .clash, .clash, .clash, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f z y)) (f y (f y x))) y) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3502

#print axioms Cert_H2722.model
#print axioms Cert_H2748.model
#print axioms Cert_H2750.model
#print axioms Cert_H2755.model
#print axioms Cert_H2822.model
#print axioms Cert_H2910.model
#print axioms Cert_H2997.model
#print axioms Cert_H3039.model
#print axioms Cert_H3090.model
#print axioms Cert_H3091.model
#print axioms Cert_H3105.model
#print axioms Cert_H3143.model
#print axioms Cert_H3182.model
#print axioms Cert_H3266.model
#print axioms Cert_H3287.model
#print axioms Cert_H3291.model
#print axioms Cert_H3371.model
#print axioms Cert_H3388.model
#print axioms Cert_H3417.model
#print axioms Cert_H3502.model

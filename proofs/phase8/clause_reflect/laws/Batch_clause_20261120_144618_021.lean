import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144618_021
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H1624
Law as stored: x = y*((x*((z*y)*x))*(w*(y*(y*y))))
Program (stored text, orientation law): S(z,y,h1) & S(h1,x,h2) => C(y,<<x,h2>,<w,<y,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1654 (id H1624, kind mask)
-/
namespace Cert_H1624

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.node (.var 3) (.node (.var 1) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.var 0))) (.node (.var 3) (.node (.var 1) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 1)) (.var 0))) (.free (.var 3) (.free (.var 1) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [1, 2, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [1, 2, 9], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f z y) x)) (f w (f y (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1624

/-!
## H1631
Law as stored: x = ((((y*y)*y)*(y*z))*x)*(y*z)
Program (stored text, orientation law): S(y,z,h1) & S(y,z,h2) => C(<<<<y,y>,y>,h1>,x>,h2,x)
Provenance: runs8/sweep/clause.jsonl:1661 (id H1631, kind mask)
-/
namespace Cert_H1631

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 3)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.var 1) (.var 2))) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.opq (.var 1) (.var 2))) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .nobr, .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 2, 3, 4], .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) y) (f y z)) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1631

/-!
## H1634
Law as stored: x = ((((((y*y)*x)*z)*y)*(y*x))*y)*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<<<<y,y>,x>,z>,y>,h1>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1664 (id H1634, kind mask)
-/
namespace Cert_H1634

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.var 2)) (.var 1)) (.var 3)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.var 2)) (.var 1)) (.node (.var 1) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 0)) (.var 2)) (.var 1)) (.opq (.var 1) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 2, 3, 4], .nobr, .clashSub [0, 2, 3, 4, 5], .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f (f y y) x) z) y) (f y x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1634

/-!
## H1649
Law as stored: x = (y*y)*((x*((z*((y*x)*x))*y))*y)
Program (stored text, orientation law): S(y,x,h1) & S(h1,x,h2) => C(<y,y>,<<x,<<z,h2>,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1678 (id H1649, kind mask)
-/
namespace Cert_H1649

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.node (.node (.var 2) (.var 4)) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.node (.var 1) (.var 0)) (.var 0))) (.var 1))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.var 2) (.opq (.opq (.var 1) (.var 0)) (.var 0))) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [1, 2, 3, 5], .clashSub [1, 5], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [1, 7], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f (f z (f (f y x) x)) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1649

/-!
## H1653
Law as stored: x = (((y*y)*(x*y))*x)*((y*y)*(z*y))
Program (stored text, orientation law): S(x,y,h1) & S(z,y,h2) => C(<<<y,y>,h1>,x>,<<y,y>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:1681 (id H1653, kind mask)
-/
namespace Cert_H1653

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 0)), (.node (.node (.var 1) (.var 1)) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 1))) (.var 0)) (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 1))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 1))) (.var 0))
def m1 : MTm := (.free (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .split 0 [false], .clashSub [0, 1, 4], .clashSub [0, 1, 3, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1], .br [false, false], .split 0 [false], .clashSub [0, 1, 8], .clashSub [0, 1, 3, 10], .split 0 [false], .clashSub [0, 1, 10], .clashSub [0, 1, 3, 12], .split 0 [false], .clashSub [0, 1, 6], .clashSub [0, 1, 3, 8], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 12], .clashSub [0, 1], .br [false, false], .split 0 [false], .clashSub [0, 1, 10], .clashSub [0, 1, 3, 12], .split 0 [false], .clashSub [0, 1, 12], .clashSub [0, 1, 3, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f x y)) x) (f (f y y) (f z y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1653

/-!
## H1662
Law as stored: x = ((y*z)*(((x*y)*x)*(y*x)))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) & S(y,x,h3) => C(<h1,<<h2,x>,h3>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1689 (id H1662, kind mask)
-/
namespace Cert_H1662

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.var 3) (.node (.node (.var 4) (.var 0)) (.var 5))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.node (.var 1) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.opq (.var 1) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 9], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 4, 5, 6, 7], .clashSub [0, 2, 3, 5, 6, 9, 10, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 9], .clashSub [0, 2, 3, 4, 5, 6, 11], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 7, 8], .split 2 [false], .clashSub [0, 4, 6, 7, 10, 11], .split 2 [true], .clashSub [0, 7, 9, 10, 13, 14], .split 0 [false], .clashSub [0, 1, 2, 10, 12, 13, 16, 17], .clashSub [0, 2, 3, 4, 12, 14, 15, 18, 19], .split 0 [false], .split 1 [false], .clashSub [0, 1, 6, 7, 10, 11], .split 1 [false], .clashSub [0, 4, 9, 10, 13, 14], .split 1 [true], .clashSub [0, 7, 12, 13, 16, 17], .split 0 [false], .clashSub [0, 1, 2, 11, 13, 15, 16, 19, 20], .clashSub [0, 2, 3, 4, 13, 15, 17, 18, 21, 22], .split 0 [true], .split 0 [false], .clashSub [0, 1, 9, 10, 13, 14], .split 0 [false], .clashSub [0, 4, 12, 13, 16, 17], .split 0 [true], .clashSub [0, 7, 15, 16, 19, 20], .split 0 [false], .clashSub [0, 1, 2, 14, 16, 18, 19, 22, 23], .clashSub [0, 2, 3, 4, 16, 18, 20, 21, 24, 25], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 12, 13, 16, 17], .clashSub [0, 2, 3, 4, 5, 14, 15, 18, 19], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 14, 15, 18, 19], .clashSub [0, 2, 3, 5, 6, 7, 16, 17, 20, 21], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 9, 10], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 7, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 4, 5, 6, 7], .clashSub [0, 2, 3, 5, 6, 9, 10, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 11, 12], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 7, 8], .split 2 [false], .clashSub [0, 4, 6, 7, 10, 11], .split 2 [true], .clashSub [0, 7, 9, 10, 13, 14], .split 0 [false], .clashSub [0, 1, 2, 10, 12, 13, 16, 17], .clashSub [0, 2, 3, 4, 12, 14, 15, 18, 19], .split 0 [false], .split 1 [false], .clashSub [0, 1, 6, 7, 10, 11], .split 1 [false], .clashSub [0, 4, 9, 10, 13, 14], .split 1 [true], .clashSub [0, 7, 12, 13, 16, 17], .split 0 [false], .clashSub [0, 1, 2, 11, 13, 15, 16, 19, 20], .clashSub [0, 2, 3, 4, 13, 15, 17, 18, 21, 22], .split 5 [false], .clashSub [0, 1, 3, 8, 15], .split 0 [true], .split 0 [false], .clashSub [0, 1, 12, 13, 16, 17], .split 0 [false], .clashSub [0, 4, 15, 16, 19, 20], .split 0 [true], .clashSub [0, 7, 18, 19, 22, 23], .split 0 [false], .clashSub [0, 1, 2, 17, 19, 21, 22, 25, 26], .clashSub [0, 2, 3, 4, 19, 21, 23, 24, 27, 28], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 15, 16, 19, 20], .clashSub [0, 2, 3, 4, 5, 17, 18, 21, 22], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 17, 18, 21, 22], .clashSub [0, 2, 3, 5, 6, 7, 19, 20, 23, 24]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f (f x y) x) (f y x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1662

/-!
## H1665
Law as stored: x = (y*(((y*y)*((y*x)*z))*(x*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) => C(<y,<<<y,y>,h2>,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1692 (id H1665, kind mask)
-/
namespace Cert_H1665

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.var 4)) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 1) (.var 0)) (.var 2))) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.var 1) (.var 1)) (.opq (.opq (.var 1) (.var 0)) (.var 2))) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 4], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 1, 2, 4, 7], .clashSub [0, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [0, 1, 2, 4, 9], .br [false, false], .clashSub [0, 6], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 4, 9], .clashSub [0, 8], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 7, 8, 10], .clashSub [0, 1, 2, 4, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y y) (f (f y x) z)) (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1665

/-!
## H1666
Law as stored: x = y*(y*((x*x)*(((y*z)*y)*(y*y))))
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) => C(y,<y,<<x,x>,<h2,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1693 (id H1666, kind mask)
-/
namespace Cert_H1666

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 4) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.var 0)) (.free (.opq (.opq (.var 1) (.var 2)) (.var 1)) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 6], .clashSub [1, 2, 3, 4, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x x) (f (f (f y z) y) (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1666

/-!
## H1672
Law as stored: x = (y*y)*(((x*z)*(x*(z*z)))*z)
Program (stored text, orientation law): S(x,z,h1) => C(<y,y>,<<h1,<x,<z,z>>>,z>,x)
Provenance: runs8/sweep/clause.jsonl:1699 (id H1672, kind mask)
-/
namespace Cert_H1672

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 3) (.node (.var 0) (.node (.var 2) (.var 2)))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.node (.var 2) (.var 2)))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.opq (.var 0) (.var 2)) (.free (.var 0) (.free (.var 2) (.var 2)))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 4], .clashSub [1, 2], .split 0 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f (f x z) (f x (f z z))) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1672

/-!
## H1673
Law as stored: x = y*((x*((z*x)*((y*(y*y))*x)))*y)
Program (stored text, orientation law): S(z,x,h1) & S(<y,<y,y>>,x,h2) => C(y,<<x,<h1,h2>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1700 (id H1673, kind mask)
-/
namespace Cert_H1673

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.node (.var 1) (.node (.var 1) (.var 1))), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 3) (.var 4))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.var 0)) (.opq (.free (.var 1) (.free (.var 1) (.var 1))) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.var 0))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [0, 1, 4, 5], .br [false, false], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 7], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [0, 1, 4, 5], .br [false, false], .clashSub [0, 1, 2, 5, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 7, 9], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z x) (f (f y (f y y)) x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1673

/-!
## H1706
Law as stored: x = y*((x*x)*(y*(y*(z*(x*y)))))
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) => C(y,<<x,x>,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:1731 (id H1706, kind mask)
-/
namespace Cert_H1706

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.var 1) (.free (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [1, 3, 4, 5, 6], .clashSub [1, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 3, 5, 6, 7], .clashSub [1, 4, 5, 6], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [1, 2, 5, 6], .clashSub [1, 2, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 6], .clashSub [1, 2, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 8], .clashSub [1, 2, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x x) (f y (f y (f z (f x y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1706

/-!
## H1710
Law as stored: x = ((y*y)*((x*((x*z)*y))*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) & S(x,h2,h3) => C(<<y,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1735 (id H1710, kind mask)
-/
namespace Cert_H1710

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.opq (.opq (.var 0) (.var 2)) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 5, 6, 7, 8], .split 2 [false], .clashSub [0, 2, 5, 7], .clashSub [0, 2, 4, 7, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 10], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8, 9, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f x (f (f x z) y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1710

/-!
## H1715
Law as stored: x = y*(x*(((x*y)*((x*z)*x))*y))
Program (stored text, orientation law): S(x,y,h1) & S(x,z,h2) & S(h2,x,h3) & S(h1,h3,h4) => C(y,<x,<h4,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1740 (id H1715, kind mask)
-/
namespace Cert_H1715

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 4), (.var 0), (.var 5)), ((.var 3), (.var 5), (.var 6))], head := ((.var 1), (.node (.var 0) (.node (.var 6) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 0) (.var 1)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.opq (.var 0) (.var 1)) (.opq (.opq (.var 0) (.var 2)) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.node (.node (.var 0) (.var 2)) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 5], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 8], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 9], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 7], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 10], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 11], .clashSub [1, 2, 3, 7], .br [false, true], .clashSub [0, 1, 2, 9], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 12], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 13], .clashSub [1, 2, 3, 5, 9], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 7, 8], .split 0 [false], .split 2 [false], .clashSub [0, 1, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 9, 10], .split 4 [false], .split 6 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 12, 13], .split 5 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 7, 8, 9, 11, 12, 17, 18], .clashSub [0, 1, 3, 4, 5, 7, 8, 13, 14], .clashSub [0, 1, 2, 11, 12], .br [false, false], .split 4 [false], .split 6 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 12, 13], .split 5 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 12, 17, 18], .clashSub [0, 1, 3, 4, 5, 6, 8, 13, 14], .clashSub [0, 1, 2, 11, 12], .clashSub [0, 1, 2, 4, 5, 7, 12, 13], .clashSub [0, 1, 2, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f (f x y) (f (f x z) x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1715

/-!
## H1718
Law as stored: x = y*((x*(y*y))*((x*y)*(z*(y*y))))
Program (stored text, orientation law): S(x,y,h1) => C(y,<<x,<y,y>>,<h1,<z,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1743 (id H1718, kind mask)
-/
namespace Cert_H1718

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 3) (.node (.var 2) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 1) (.var 1))) (.free (.opq (.var 0) (.var 1)) (.free (.var 2) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .clashSub [1, 2], .nobr, .clashSub [0, 1], .clashSub [1, 4], .split 0 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 2, 4, 5, 8], .clashSub [0, 1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y y)) (f (f x y) (f z (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1718

/-!
## H1722
Law as stored: x = ((y*z)*y)*(y*((x*(w*x))*(y*y)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) & S(w,x,h3) => C(h2,<y,<<x,h3>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:1747 (id H1722, kind mask)
-/
namespace Cert_H1722

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 1), (.var 5)), ((.var 3), (.var 0), (.var 6))], head := ((.var 5), (.node (.var 1) (.node (.node (.var 0) (.var 6)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 1) (.node (.node (.var 0) (.node (.var 3) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.opq (.opq (.var 1) (.var 2)) (.var 1))
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.var 3) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1)))), (.var (.opq (.node (.var 3) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 4, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 4, 5, 6, 7, 8, 10], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .clashSub [1, 2, 3, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .clashSub [1, 2, 3, 10], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 4, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 4, 5, 6, 7, 8, 10], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .clashSub [1, 2, 3, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .clashSub [1, 2, 3, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y z) y) (f y (f (f x (f w x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1722

/-!
## H1723
Law as stored: x = ((((y*y)*y)*y)*((x*z)*x))*y
Program (stored text, orientation law): S(x,z,h1) => C(<<<<y,y>,y>,y>,<h1,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1748 (id H1723, kind mask)
-/
namespace Cert_H1723

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 1)) (.node (.var 3) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .clash, .clashSub [0, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) y) y) (f (f x z) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1723

/-!
## H1724
Law as stored: x = y*((x*((z*(y*x))*x))*((y*y)*y))
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) & S(h2,x,h3) => C(y,<<x,h3>,<<y,y>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1749 (id H1724, kind mask)
-/
namespace Cert_H1724

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.node (.node (.var 1) (.var 1)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.var 0))) (.node (.node (.var 1) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.opq (.var 1) (.var 0))) (.var 0))) (.free (.free (.var 1) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5, 6, 8, 9], .split 2 [false], .clashSub [0, 3, 6, 7], .clashSub [1, 2, 5, 8, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 8, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 10, 11], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 10, 11], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z (f y x)) x)) (f (f y y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1724

#print axioms Cert_H1624.model
#print axioms Cert_H1631.model
#print axioms Cert_H1634.model
#print axioms Cert_H1649.model
#print axioms Cert_H1653.model
#print axioms Cert_H1662.model
#print axioms Cert_H1665.model
#print axioms Cert_H1666.model
#print axioms Cert_H1672.model
#print axioms Cert_H1673.model
#print axioms Cert_H1706.model
#print axioms Cert_H1710.model
#print axioms Cert_H1715.model
#print axioms Cert_H1718.model
#print axioms Cert_H1722.model
#print axioms Cert_H1723.model
#print axioms Cert_H1724.model

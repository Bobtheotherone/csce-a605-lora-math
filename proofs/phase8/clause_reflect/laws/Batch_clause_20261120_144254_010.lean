import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144254_010
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0663
Law as stored: x = y*((x*(((z*y)*(x*y))*y))*(y*y))
Program (stored text, orientation law): S(z,y,h1) & S(x,y,h2) & S(<h1,h2>,y,h3) => C(y,<<x,h3>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:709 (id H0663, kind mask)
-/
namespace Cert_H0663

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.node (.var 3) (.var 4)), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 1))) (.var 1))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.free (.opq (.var 2) (.var 1)) (.opq (.var 0) (.var 1))) (.var 1))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 1))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .br [false, true], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5, 7], .br [false, false], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9, 11], .clashSub [0, 1], .clashSub [1, 2, 5, 6, 7, 11, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z y) (f x y)) y)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0663

/-!
## H0669
Law as stored: x = ((((y*(z*x))*y)*(x*x))*y)*y
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) => C(<<<h2,y>,<x,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:715 (id H0669, kind mask)
-/
namespace Cert_H0669

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.node (.var 0) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 1)) (.node (.var 0) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 0))) (.var 1)) (.free (.var 0) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 3, 4], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 3, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 3, 4, 5], .clashSub [0, 2, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 3, 4], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 3, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 3, 4, 5], .clashSub [0, 2, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z x)) y) (f x x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0669

/-!
## H0672
Law as stored: x = (y*(x*x))*((y*(y*z))*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<y,<x,x>>,<h2,y>,x)
Provenance: runs8/sweep/clause.jsonl:718 (id H0672, kind mask)
-/
namespace Cert_H0672

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 4) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f y z)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0672

/-!
## H0689
Law as stored: x = ((((y*z)*y)*((x*x)*(z*w)))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(z,w,h2) => C(<<<h1,y>,<<x,x>,h2>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:733 (id H0689, kind mask)
-/
namespace Cert_H0689

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 2), (.var 3), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 5))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.var 0) (.var 0)) (.node (.var 2) (.var 3)))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.free (.var 0) (.var 0)) (.opq (.var 2) (.var 3)))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 3))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .br [false, false], .clashSub [0, 3], .clashSub [0, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 5], .clashSub [0, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 6, 9, 10], .clashSub [0, 2, 3, 4, 5, 11, 12], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .br [false, false], .clashSub [0, 3], .clashSub [0, 5, 6, 7], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 5], .clashSub [0, 7, 8, 9], .clashSub [0, 1, 2, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) y) (f (f x x) (f z w))) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0689

/-!
## H0697
Law as stored: x = y*((x*x)*(y*((z*(x*z))*y)))
Program (stored text, orientation law): S(x,z,h1) & S(<z,h1>,y,h2) => C(y,<<x,x>,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:741 (id H0697, kind mask)
-/
namespace Cert_H0697

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.node (.var 2) (.var 3)), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.var 1) (.opq (.free (.var 2) (.opq (.var 0) (.var 2))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [1, 2, 3, 4], .clash, .clashSub [0, 1, 2, 4], .split 3 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 2, 4, 5, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x x) (f y (f (f z (f x z)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0697

/-!
## H0698
Law as stored: x = y*((x*((z*x)*((y*y)*x)))*y)
Program (stored text, orientation law): S(z,x,h1) & S(<y,y>,x,h2) => C(y,<<x,<h1,h2>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:742 (id H0698, kind mask)
-/
namespace Cert_H0698

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.node (.var 1) (.var 1)), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 3) (.var 4))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.node (.node (.var 1) (.var 1)) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.var 0)) (.opq (.free (.var 1) (.var 1)) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 6, 8], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z x) (f (f y y) x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0698

/-!
## H0701
Law as stored: x = (((y*y)*(((y*x)*(z*y))*y))*x)*y
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) & S(h1,h2,h3) => C(<<<y,y>,<h3,y>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:745 (id H0701, kind mask)
-/
namespace Cert_H0701

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.node (.var 5) (.var 1))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 1))) (.var 1))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.free (.opq (.opq (.var 1) (.var 0)) (.opq (.var 2) (.var 1))) (.var 1))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 9], .clashSub [0, 2, 3, 4, 6, 7, 11], .clashSub [0, 1, 3, 5, 6, 10], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 8], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 11], .clashSub [0, 2, 3, 4, 6, 7, 13], .clashSub [0, 1, 3, 5, 6, 12], .split 3 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 5, 10], .clashSub [0, 2, 3, 4, 5, 6, 7, 12], .clashSub [0, 1, 3, 4, 5, 6, 11], .clashSub [0, 1, 2, 10], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 13], .clashSub [0, 2, 3, 4, 6, 7, 15], .clashSub [0, 1, 3, 5, 6, 14], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 8], .clashSub [0, 1, 2, 7, 8, 9], .clashSub [1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 10], .clashSub [0, 1, 2, 9, 10, 11], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 12], .clashSub [0, 1, 2, 11, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f (f (f y x) (f z y)) y)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0701

/-!
## H0705
Law as stored: x = (y*y)*(y*((x*((z*y)*x))*y))
Program (stored text, orientation law): S(z,y,h1) & S(h1,x,h2) => C(<y,y>,<y,<<x,h2>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:749 (id H0705, kind mask)
-/
namespace Cert_H0705

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 1) (.node (.node (.var 0) (.var 4)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.var 0))) (.var 1))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 1)) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 6, 7, 8], .clashSub [0, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 4], .clashSub [0, 2, 3, 5], .clashSub [1, 2, 3, 5, 6, 7], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 6, 7, 8], .clashSub [0, 2, 3], .clashSub [0, 7], .clashSub [0, 4], .clashSub [0, 2, 3, 5], .clashSub [1, 2, 3, 5, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f y (f (f x (f (f z y) x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0705

/-!
## H0710
Law as stored: x = y*((x*((z*y)*(y*x)))*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) & S(h1,h2,h3) => C(y,<<x,h3>,y>,x)
Provenance: runs8/sweep/clause.jsonl:754 (id H0710, kind mask)
-/
namespace Cert_H0710

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 1)) (.opq (.var 1) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [true], .clashSub [0, 1, 2, 4, 6, 7, 8, 9], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 6, 7, 8, 10, 11, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 9, 10, 11, 13, 14, 15, 16], .clashSub [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18], .clashSub [0, 1, 4, 7, 8, 9, 11, 12, 13, 14], .clashSub [0, 1, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 0 [false], .split 0 [false], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 3, 7, 8, 11], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7, 10, 11, 12, 13, 15], .split 0 [false], .clashSub [0, 2, 3, 6, 8, 9, 10, 14, 15, 18], .clashSub [1, 2, 4, 5, 8, 9, 10, 11, 12, 16, 17, 20], .split 1 [false], .clashSub [0, 2, 3, 5, 7, 8, 9, 12, 13, 14, 15, 17], .split 0 [false], .clashSub [0, 2, 3, 8, 10, 11, 12, 16, 17, 20], .clashSub [1, 2, 4, 5, 10, 11, 12, 13, 14, 18, 19, 22], .clashSub [0, 1, 3, 5, 7, 8, 9, 10, 12], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 9, 10, 13], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 12, 13, 16], .clashSub [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 15, 16, 18], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15], .split 0 [false], .clashSub [0, 2, 3, 7, 8, 9, 10, 11, 14, 15, 18], .clashSub [1, 2, 4, 5, 9, 10, 12, 13, 15, 16, 17, 18, 20], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 8, 9, 10, 11, 13], .clashSub [1, 2, 3, 4, 5, 6, 8, 11, 12, 15], .clashSub [0, 1, 3, 7, 9, 10, 11, 12, 14], .clashSub [0, 1, 4, 5, 6, 8, 9, 10, 11, 13], .split 0 [false], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 9, 10, 13], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 12, 13, 16], .clashSub [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16, 18], .clashSub [0, 1, 3, 4, 10, 11, 14], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 11, 13], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 15], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 10, 11, 14, 15, 18], .clashSub [1, 2, 4, 5, 8, 9, 15, 16, 17, 18, 20], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 9, 10, 13, 14, 17], .split 0 [false], .clashSub [0, 2, 3, 7, 8, 9, 12, 13, 16, 17, 20], .clashSub [1, 2, 4, 5, 10, 11, 17, 18, 19, 20, 22], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8, 9, 10, 15, 16, 17, 18, 20], .clashSub [1, 2, 4, 5, 10, 11, 17, 18, 19, 20, 22], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 14, 15, 16, 17, 19], .split 0 [false], .clashSub [0, 2, 3, 8, 9, 10, 11, 12, 17, 18, 19, 20, 22], .clashSub [1, 2, 4, 5, 12, 13, 19, 20, 21, 22, 24], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z y) (f y x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0710

/-!
## H0714
Law as stored: x = (y*y)*((x*y)*(x*(y*(z*y))))
Program (stored text, orientation law): S(x,y,h1) & S(z,y,h2) => C(<y,y>,<h1,<x,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:758 (id H0714, kind mask)
-/
namespace Cert_H0714

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 3) (.node (.var 0) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.var 0) (.free (.var 1) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 6], .clashSub [1, 2, 3, 4, 5, 8], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 10], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .split 0 [false], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [0, 1, 4, 5, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x y) (f x (f y (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0714

/-!
## H0728
Law as stored: x = y*((x*x)*((x*y)*(y*(z*(x*y)))))
Program (stored text, orientation law): S(x,y,h1) & S(x,y,h2) & S(z,h2,h3) => C(y,<<x,x>,<h1,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:772 (id H0728, kind mask)
-/
namespace Cert_H0728

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 3) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.node (.var 0) (.var 1)) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.opq (.var 0) (.var 1)) (.free (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 7], .clashSub [1, 2, 3, 4, 5, 6, 9, 10], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [0, 1, 3, 4, 5, 7, 9], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6, 8, 9], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .br [false, false], .clashSub [0, 1, 2, 6, 8], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 9, 11], .clashSub [1, 2, 3, 4, 5, 6, 12, 13, 14], .clashSub [0, 1, 2, 4, 8, 10], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 11, 13], .clashSub [1, 2, 4, 5, 6, 7, 9, 13, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x x) (f (f x y) (f y (f z (f x y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0728

/-!
## H0738
Law as stored: x = y*((x*(y*x))*(z*(y*((y*y)*y))))
Program (stored text, orientation law): S(y,x,h1) => C(y,<<x,h1>,<z,<y,<<y,y>,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:782 (id H0738, kind mask)
-/
namespace Cert_H0738

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.var 2) (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 2) (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.free (.var 2) (.free (.var 1) (.free (.free (.var 1) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y x)) (f z (f y (f (f y y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0738

/-!
## H0749
Law as stored: x = y*((x*((y*z)*x))*(y*y))
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) => C(y,<<x,h2>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:793 (id H0749, kind mask)
-/
namespace Cert_H0749

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 1) (.var 2)) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clash, .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y z) x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0749

/-!
## H0750
Law as stored: x = (((y*(x*(z*z)))*y)*x)*y
Program (stored text, orientation law): S(x,<z,z>,h1) & S(y,h1,h2) => C(<<h2,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:794 (id H0750, kind mask)
-/
namespace Cert_H0750

def P : Program := [{ prem := [((.var 0), (.node (.var 2) (.var 2)), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.var 4) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 2)))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 0) (.free (.var 2) (.var 2)))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 2))))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 2))))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f x (f z z))) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0750

/-!
## H0752
Law as stored: x = y*(x*(((z*(x*y))*y)*y))
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) & S(h2,y,h3) => C(y,<x,<h3,y>>,x)
Provenance: runs8/sweep/clause.jsonl:796 (id H0752, kind mask)
-/
namespace Cert_H0752

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 5) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.opq (.var 2) (.opq (.var 0) (.var 1))) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 4, 5, 6], .split 3 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 7, 10, 11], .clashSub [1, 2, 3, 4, 5, 9, 12, 13], .clashSub [0, 1, 3, 4], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 9, 12, 13], .clashSub [1, 2, 3, 5, 6, 7, 11, 14, 15], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 11, 14, 15], .split 0 [false], .clashSub [0, 1, 2, 11], .clashSub [1, 2, 3, 4, 13, 15, 16, 17, 19, 20], .split 3 [false], .clashSub [0, 1, 2, 7, 10, 11], .split 2 [false], .clashSub [0, 1, 2, 7], .clashSub [1, 2, 3, 4, 9, 11, 12, 13, 15, 16], .clashSub [0, 1, 4, 5, 6, 8, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 8, 9], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 10], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f (f z (f x y)) y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0752

/-!
## H0758
Law as stored: x = y*(x*((((z*w)*x)*(y*y))*y))
Program (stored text, orientation law): S(z,w,h1) & S(h1,x,h2) => C(y,<x,<<h2,<y,y>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:802 (id H0758, kind mask)
-/
namespace Cert_H0758

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.node (.var 5) (.node (.var 1) (.var 1))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.node (.node (.var 2) (.var 3)) (.var 0)) (.node (.var 1) (.var 1))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.free (.opq (.opq (.var 2) (.var 3)) (.var 0)) (.free (.var 1) (.var 1))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 0))))]
def I : List Ins := [.nobr, .nobr, .clash, .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clash, .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f (f (f (f z w) x) (f y y)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0758

/-!
## H0765
Law as stored: x = y*((x*(z*(((y*y)*y)*x)))*y)
Program (stored text, orientation law): S(<<y,y>,y>,x,h1) & S(z,h1,h2) => C(y,<<x,h2>,y>,x)
Provenance: runs8/sweep/clause.jsonl:809 (id H0765, kind mask)
-/
namespace Cert_H0765

def P : Program := [{ prem := [((.node (.node (.var 1) (.var 1)) (.var 1)), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 2) (.opq (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)))))]
def I : List Ins := [.clash, .clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .split 0 [false], .split 0 [true], .clashSub [0, 1, 4, 5, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5], .clashSub [1, 2, 3, 5, 6, 7, 10, 11, 12, 13], .clashSub [0, 1, 4, 5, 6, 9, 10, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 8, 9, 10, 11], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f z (f (f (f y y) y) x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0765

/-!
## H0766
Law as stored: x = ((((y*y)*x)*((y*z)*y))*(x*w))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,w,h2) => C(<<<<y,y>,x>,<h1,y>>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:810 (id H0766, kind mask)
-/
namespace Cert_H0766

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 0), (.var 3), (.var 5))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.node (.var 4) (.var 1))) (.var 5)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.node (.node (.var 1) (.var 2)) (.var 1))) (.node (.var 0) (.var 3))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 0)) (.free (.opq (.var 1) (.var 2)) (.var 1))) (.opq (.var 0) (.var 3)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 3))))]
def I : List Ins := [.clash, .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 9], .clashSub [0, 2, 3, 4, 5, 6, 8, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 11], .clashSub [0, 2, 3, 4, 5, 6, 8, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y y) x) (f (f y z) y)) (f x w)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0766

#print axioms Cert_H0663.model
#print axioms Cert_H0669.model
#print axioms Cert_H0672.model
#print axioms Cert_H0689.model
#print axioms Cert_H0697.model
#print axioms Cert_H0698.model
#print axioms Cert_H0701.model
#print axioms Cert_H0705.model
#print axioms Cert_H0710.model
#print axioms Cert_H0714.model
#print axioms Cert_H0728.model
#print axioms Cert_H0738.model
#print axioms Cert_H0749.model
#print axioms Cert_H0750.model
#print axioms Cert_H0752.model
#print axioms Cert_H0758.model
#print axioms Cert_H0765.model
#print axioms Cert_H0766.model

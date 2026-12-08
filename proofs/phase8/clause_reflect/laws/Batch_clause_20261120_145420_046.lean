import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145420_046
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H3716
Law as stored: x = y*(x*(y*(y*((x*((y*y)*z))*y))))
Program (stored text, orientation law): S(<y,y>,z,h1) & S(x,h1,h2) & S(h2,y,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:3710 (id H3716, kind mask)
-/
namespace Cert_H3716

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 2), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.var 2))) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 0) (.opq (.free (.var 1) (.var 1)) (.var 2))) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.var 2))))), (.var (.opq (.node (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.var 2))) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .clashSub [1, 2, 3, 5, 6, 7], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f x (f (f y y) z)) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3716

/-!
## H3718
Law as stored: x = (((y*y)*(y*y))*((x*(z*z))*x))*y
Program (stored text, orientation law): S(x,<z,z>,h1) => C(<<<y,y>,<y,y>>,<h1,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3712 (id H3718, kind mask)
-/
namespace Cert_H3718

def P : Program := [{ prem := [((.var 0), (.node (.var 2) (.var 2)), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 1))) (.node (.var 3) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.node (.var 2) (.var 2))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.free (.var 1) (.var 1))) (.free (.opq (.var 0) (.free (.var 2) (.var 2))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 2)))))]
def I : List Ins := [.clash, .clashSub [0, 1], .clashSub [0, 1], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 6], .clashSub [0, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 8], .clashSub [0, 3, 4, 5, 6, 7, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f y y)) (f (f x (f z z)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3718

/-!
## H3726
Law as stored: x = ((((y*y)*(y*(y*z)))*x)*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<<<y,y>,h2>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3720 (id H3726, kind mask)
-/
namespace Cert_H3726

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 4)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.var 1) (.var 2)))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.opq (.var 1) (.var 2)))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [0, 4], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 6], .clashSub [0, 2, 3, 7], .clashSub [0, 2, 3, 6, 8], .clashSub [0, 8], .clashSub [0, 2, 4, 5, 6, 7, 9], .clashSub [0, 2, 3, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f y (f y z))) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3726

/-!
## H3730
Law as stored: x = y*(y*((((x*z)*(x*y))*(x*x))*y))
Program (stored text, orientation law): S(x,z,h1) & S(x,y,h2) & S(h1,h2,h3) => C(y,<y,<<h3,<x,x>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3724 (id H3730, kind mask)
-/
namespace Cert_H3730

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 5) (.node (.var 0) (.var 0))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 1))) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.opq (.var 0) (.var 2)) (.opq (.var 0) (.var 1))) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 6, 7, 8], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [1, 2, 3, 5, 7, 8, 10], .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 3, 4, 7, 8], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [1, 2, 3, 5, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f (f x z) (f x y)) (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3730

/-!
## H3739
Law as stored: x = y*(x*(y*(((z*z)*x)*y)))
Program (stored text, orientation law): S(<z,z>,x,h1) & S(h1,y,h2) => C(y,<x,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:3733 (id H3739, kind mask)
-/
namespace Cert_H3739

def P : Program := [{ prem := [((.node (.var 2) (.var 2)), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.node (.var 2) (.var 2)) (.var 0)) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.free (.var 2) (.var 2)) (.var 0)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 2) (.var 2)) (.var 0)))), (.var (.opq (.node (.node (.node (.var 2) (.var 2)) (.var 0)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 4, 5, 7, 8, 9, 11], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 4, 5, 7, 8, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f (f z z) x) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3739

/-!
## H3742
Law as stored: x = ((y*z)*((x*(y*y))*x))*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(x,<y,y>,h2) => C(<h1,<h2,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:3736 (id H3742, kind mask)
-/
namespace Cert_H3742

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.node (.var 1) (.var 1)), (.var 4))], head := ((.node (.var 3) (.node (.var 4) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 0) (.free (.var 1) (.var 1))) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 1)))))]
def I : List Ins := [.br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .br [false, false], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [true], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .br [false, false], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [true], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f x (f y y)) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3742

/-!
## H3755
Law as stored: x = y*(x*(y*((z*(x*z))*(z*z))))
Program (stored text, orientation law): S(x,z,h1) => C(y,<x,<y,<<z,h1>,<z,z>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3749 (id H3755, kind mask)
-/
namespace Cert_H3755

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.node (.var 2) (.var 2))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.free (.var 2) (.opq (.var 0) (.var 2))) (.free (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f z (f x z)) (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3755

/-!
## H3756
Law as stored: x = (((y*y)*(y*z))*((x*w)*x))*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(x,w,h2) => C(<<<y,y>,h1>,<h2,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:3750 (id H3756, kind mask)
-/
namespace Cert_H3756

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 0), (.var 3), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 4)) (.node (.var 5) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))) (.node (.node (.var 0) (.var 3)) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 2))) (.free (.opq (.var 0) (.var 3)) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 3))))]
def I : List Ins := [.clash, .br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) (f y z)) (f (f x w) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3756

/-!
## H3758
Law as stored: x = ((y*(((y*(y*x))*(x*x))*z))*y)*y
Program (stored text, orientation law): S(y,x,h1) & S(y,h1,h2) => C(<<y,<<h2,<x,x>>,z>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3752 (id H3758, kind mask)
-/
namespace Cert_H3758

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.var 1) (.node (.node (.var 4) (.node (.var 0) (.var 0))) (.var 2))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 1) (.node (.var 1) (.var 0))) (.node (.var 0) (.var 0))) (.var 2))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 0))) (.free (.var 0) (.var 0))) (.var 2))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 3, 5, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 3, 4, 5], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f y (f y x)) (f x x)) z)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3758

/-!
## H3769
Law as stored: x = y*((x*(((z*x)*(y*y))*y))*y)
Program (stored text, orientation law): S(z,x,h1) => C(y,<<x,<<h1,<y,y>>,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3763 (id H3769, kind mask)
-/
namespace Cert_H3769

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 3) (.node (.var 1) (.var 1))) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 0)) (.node (.var 1) (.var 1))) (.var 1))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.opq (.var 2) (.var 0)) (.free (.var 1) (.var 1))) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.nobr, .clash, .clashSub [1, 2], .clash, .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z x) (f y y)) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3769

/-!
## H3778
Law as stored: x = ((y*(((x*y)*(x*z))*x))*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(x,z,h2) => C(<<y,<<h1,h2>,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3772 (id H3778, kind mask)
-/
namespace Cert_H3778

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.node (.var 1) (.node (.node (.var 3) (.var 4)) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.var 2))) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.opq (.var 0) (.var 1)) (.opq (.var 0) (.var 2))) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 2, 3, 4, 8], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 2, 3, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f x y) (f x z)) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3778

/-!
## H3781
Law as stored: x = y*((x*(y*x))*(((z*z)*(w*z))*y))
Program (stored text, orientation law): S(y,x,h1) & S(w,z,h2) & S(<<z,z>,h2>,y,h3) => C(y,<<x,h1>,h3>,x)
Provenance: runs8/sweep/clause.jsonl:3775 (id H3781, kind mask)
-/
namespace Cert_H3781

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 4)), ((.var 3), (.var 2), (.var 5)), ((.node (.node (.var 2) (.var 2)) (.var 5)), (.var 1), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.var 6)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.node (.node (.var 2) (.var 2)) (.node (.var 3) (.var 2))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.opq (.free (.free (.var 2) (.var 2)) (.opq (.var 3) (.var 2))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 3) (.var 2)))), (.var (.opq (.node (.node (.node (.var 2) (.var 2)) (.node (.var 3) (.var 2))) (.var 1))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .split 0 [true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6, 7], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .br [false, false], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 9, 10], .split 1 [true], .clashSub [0, 4, 5, 6, 8, 12, 13], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 8, 16, 17], .clashSub [1, 2, 3, 5, 10, 18, 19], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 12, 20, 21], .clashSub [1, 2, 3, 6, 7, 8, 9, 14, 22, 23], .split 0 [false], .clashSub [0, 2, 8], .clashSub [1, 2, 4, 10], .split 0 [true], .split 0 [false], .clashSub [0, 1, 6, 7, 8, 9, 14, 22, 23], .clashSub [1, 2, 3, 8, 9, 10, 11, 16, 24, 25], .split 0 [false], .clashSub [0, 2, 10], .clashSub [1, 2, 4, 12], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .br [false, false], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 11, 12], .split 1 [true], .clashSub [0, 4, 5, 6, 8, 14, 15], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 8, 18, 19], .clashSub [1, 2, 3, 5, 10, 20, 21], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 12, 22, 23], .clashSub [1, 2, 3, 6, 7, 8, 9, 14, 24, 25], .split 0 [false], .clashSub [0, 2, 8], .clashSub [1, 2, 4, 10], .split 0 [true], .split 0 [false], .clashSub [0, 1, 6, 7, 8, 9, 14, 24, 25], .clashSub [1, 2, 3, 8, 9, 10, 11, 16, 26, 27], .split 0 [false], .clashSub [0, 2, 10], .clashSub [1, 2, 4, 12], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6, 7], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .br [false, false], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 7, 8], .split 0 [false], .split 7 [false], .clashSub [0, 1, 2, 3, 4, 6, 10, 12, 13], .clashSub [1, 2, 3, 4, 5, 6, 8, 12, 14, 15], .split 1 [false], .split 6 [false], .clashSub [0, 1, 5, 6, 7, 9, 13, 15, 16], .clashSub [1, 2, 3, 7, 8, 9, 11, 15, 17, 18], .split 4 [true], .clashSub [0, 2, 3, 7, 8, 9, 11, 15, 17, 18], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 10, 11, 12, 14, 18, 20, 21], .clashSub [1, 2, 3, 4, 7, 8, 12, 13, 14, 16, 20, 22, 23], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .br [false, false], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9, 10], .split 0 [false], .split 10 [false], .clashSub [0, 1, 2, 3, 4, 6, 12, 14, 15], .clashSub [1, 2, 3, 4, 5, 6, 8, 14, 16, 17], .split 1 [false], .split 9 [false], .clashSub [0, 1, 5, 6, 7, 9, 15, 17, 18], .clashSub [1, 2, 3, 7, 8, 9, 11, 17, 19, 20], .split 7 [true], .clashSub [0, 2, 3, 7, 8, 9, 11, 17, 19, 20], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 10, 11, 12, 14, 20, 22, 23], .clashSub [1, 2, 3, 4, 7, 8, 12, 13, 14, 16, 22, 24, 25]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f y x)) (f (f (f z z) (f w z)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3781

/-!
## H3782
Law as stored: x = y*(y*(x*(((x*y)*y)*(z*(y*y)))))
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) => C(y,<y,<x,<h2,<z,<y,y>>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3776 (id H3782, kind mask)
-/
namespace Cert_H3782

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 4) (.node (.var 2) (.node (.var 1) (.var 1)))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.node (.var 2) (.node (.var 1) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.opq (.var 0) (.var 1)) (.var 1)) (.free (.var 2) (.free (.var 1) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1))))]
def I : List Ins := [.nobr, .nobr, .clash, .clashSub [1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f (f x y) y) (f z (f y y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3782

/-!
## H3785
Law as stored: x = (y*(((x*y)*((y*y)*(z*w)))*x))*y
Program (stored text, orientation law): S(x,y,h1) & S(z,w,h2) & S(h1,<<y,y>,h2>,h3) => C(<y,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3779 (id H3785, kind mask)
-/
namespace Cert_H3785

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 4)), ((.var 2), (.var 3), (.var 5)), ((.var 4), (.node (.node (.var 1) (.var 1)) (.var 5)), (.var 6))], head := ((.node (.var 1) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 3)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.opq (.var 0) (.var 1)) (.free (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 3)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 3))))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .split 0 [false], .split 1 [false], .clashSub [0, 2, 5], .clashSub [0, 1, 3, 4, 7], .clashSub [0, 1, 3, 6], .br [false, true], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3, 7], .split 0 [false], .split 1 [false], .clashSub [0, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [0, 1, 4, 5, 6, 8, 9], .split 0 [false], .split 1 [false], .clashSub [0, 2, 7], .clashSub [0, 1, 3, 4, 9], .clashSub [0, 1, 3, 8], .br [false, true], .clashSub [0, 1, 2, 8], .clashSub [0, 1, 2, 3, 9], .split 0 [false], .split 1 [false], .clashSub [0, 3, 4, 5, 9, 10], .clashSub [0, 1, 3, 5, 6, 7, 11, 12], .clashSub [0, 1, 4, 5, 6, 10, 11], .clashSub [0, 1], .br [false, false], .split 0 [false], .split 1 [false], .clashSub [0, 2, 5], .clashSub [0, 1, 3, 4, 7], .clashSub [0, 1, 3, 6], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 10, 11], .split 0 [false], .split 1 [false], .clashSub [0, 2, 7], .clashSub [0, 1, 3, 4, 9], .clashSub [0, 1, 3, 8], .br [false, false], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 10, 11], .clashSub [0, 1, 2, 3, 10, 11], .clashSub [0, 1, 2, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f (f x y) (f (f y y) (f z w))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3785

/-!
## H3787
Law as stored: x = (y*z)*(x*(z*(z*((y*z)*z))))
Program (stored text, orientation law): S(y,z,h1) & S(y,z,h2) & S(h2,z,h3) => C(h1,<x,<z,<z,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:3781 (id H3787, kind mask)
-/
namespace Cert_H3787

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.var 3), (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.node (.node (.var 1) (.var 2)) (.var 2))))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.var 2) (.opq (.opq (.var 1) (.var 2)) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 2, 3, 5], .clashSub [1, 2, 4, 5, 7], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 8, 10], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 10, 12], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 12, 14], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 11, 13], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f z (f z (f (f y z) z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3787

/-!
## H3788
Law as stored: x = ((y*(x*z))*(((x*y)*x)*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(x,y,h3) => C(<h2,<<h3,x>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3782 (id H3788, kind mask)
-/
namespace Cert_H3788

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.var 4) (.node (.node (.var 5) (.var 0)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 4, 5, 6, 9, 10], .clashSub [0, 2, 3, 6, 7, 8, 11, 12], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 2 [true], .clashSub [0, 1, 2, 3, 8, 9], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 11, 12], .clashSub [0, 3, 4, 5, 6, 7, 8, 13, 14], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 1 [true], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .split 4 [false], .clashSub [0, 4, 5, 6, 7, 8, 9, 10], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 9, 10, 11], .split 0 [true], .clashSub [0, 1, 3, 8, 12, 13, 14], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 11, 15, 16, 17], .clashSub [0, 2, 3, 4, 6, 8, 13, 17, 18, 19], .split 0 [false], .clashSub [0, 1, 3, 7, 11, 12, 13], .split 0 [true], .clashSub [0, 1, 3, 10, 14, 15, 16], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 13, 17, 18, 19], .clashSub [0, 2, 3, 4, 6, 8, 15, 19, 20, 21], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 9, 10, 11, 12], .split 4 [true], .clashSub [0, 1, 3, 4, 5, 6, 9, 10, 11, 12], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 12, 13, 14, 15], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 14, 15, 16, 17], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 2 [true], .clashSub [0, 1, 2, 3, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10, 11], .clashSub [0, 2, 3, 4, 6, 7, 8, 11, 12, 13], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 2 [true], .clashSub [0, 1, 2, 3, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 11, 12, 13], .clashSub [0, 2, 3, 4, 6, 7, 8, 13, 14, 15], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 1 [true], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .split 4 [false], .clashSub [0, 4, 5, 6, 7, 8, 9, 10], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 9, 10, 11], .split 0 [true], .clashSub [0, 1, 3, 8, 12, 13, 14], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 11, 15, 16, 17], .clashSub [0, 2, 3, 4, 6, 8, 13, 17, 18, 19], .split 0 [false], .clashSub [0, 1, 3, 7, 11, 12, 13], .split 0 [true], .clashSub [0, 1, 3, 10, 14, 15, 16], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 13, 17, 18, 19], .clashSub [0, 2, 3, 4, 6, 8, 15, 19, 20, 21], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 9, 10, 11, 12], .split 4 [true], .clashSub [0, 1, 3, 4, 5, 6, 9, 10, 11, 12], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 12, 13, 14, 15], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 14, 15, 16, 17]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f x z)) (f (f (f x y) x) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3788

/-!
## H3789
Law as stored: x = y*((x*(((z*(x*y))*y)*(y*y)))*y)
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) & S(h2,y,h3) => C(y,<<x,<h3,<y,y>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3783 (id H3789, kind mask)
-/
namespace Cert_H3789

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 5) (.node (.var 1) (.var 1)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.var 1)) (.node (.var 1) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.opq (.var 2) (.opq (.var 0) (.var 1))) (.var 1)) (.free (.var 1) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 10, 11], .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 10, 11], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 10, 11], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z (f x y)) y) (f y y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3789

/-!
## H3791
Law as stored: x = ((y*(y*z))*(((y*y)*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<h2,<<<y,y>,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3785 (id H3791, kind mask)
-/
namespace Cert_H3791

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 4) (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y z)) (f (f (f y y) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3791

#print axioms Cert_H3716.model
#print axioms Cert_H3718.model
#print axioms Cert_H3726.model
#print axioms Cert_H3730.model
#print axioms Cert_H3739.model
#print axioms Cert_H3742.model
#print axioms Cert_H3755.model
#print axioms Cert_H3756.model
#print axioms Cert_H3758.model
#print axioms Cert_H3769.model
#print axioms Cert_H3778.model
#print axioms Cert_H3781.model
#print axioms Cert_H3782.model
#print axioms Cert_H3785.model
#print axioms Cert_H3787.model
#print axioms Cert_H3788.model
#print axioms Cert_H3789.model
#print axioms Cert_H3791.model

import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145401_045
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H3652
Law as stored: x = ((y*(z*x))*(x*x))*(((y*y)*w)*y)
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) & S(<y,y>,w,h3) => C(<h2,<x,x>>,<h3,y>,x)
Provenance: runs8/sweep/clause.jsonl:3646 (id H3652, kind mask)
-/
namespace Cert_H3652

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.node (.var 1) (.var 1)), (.var 3), (.var 6))], head := ((.node (.var 5) (.node (.var 0) (.var 0))), (.node (.var 6) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.node (.var 0) (.var 0))) (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 1)))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 2) (.var 0))) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.free (.var 1) (.var 1)) (.var 3)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 2, 4, 6], .clashSub [0, 2, 4, 6, 8], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8, 12], .br [false, false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 2, 4, 6], .clashSub [0, 2, 4, 6, 8], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f z x)) (f x x)) (f (f (f y y) w) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3652

/-!
## H3653
Law as stored: x = ((((y*z)*(y*(x*y)))*y)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) & S(y,h2,h3) & S(h1,h3,h4) => C(<<h4,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3647 (id H3653, kind mask)
-/
namespace Cert_H3653

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 3), (.var 5), (.var 6))], head := ((.node (.node (.var 6) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.node (.var 0) (.var 1)))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.var 2)) (.opq (.var 1) (.opq (.var 0) (.var 1)))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.node (.var 0) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .br [false, true], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 8], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5, 8, 9, 10, 13], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 10], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5, 8, 9, 10, 15], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 7], .br [false, false], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 12], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5, 8, 9, 10, 17], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 8, 9], .split 5 [false], .split 5 [false], .split 5 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 14], .split 4 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .split 1 [false], .split 1 [false], .split 0 [false], .split 0 [false], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 7, 8, 9, 10, 11, 17, 18, 19], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 7, 8, 9, 10, 12, 13, 14, 17, 18], .clashSub [0, 1, 3, 4], .split 0 [false], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 9, 10, 11, 12, 13, 19, 20, 21], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 7, 9, 10, 11, 12, 14, 15, 16, 19, 20], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 13, 14], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 7, 8], .br [false, true], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 3, 4, 5, 8, 9], .clashSub [1, 2, 3, 4, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f y (f x y))) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3653

/-!
## H3654
Law as stored: x = ((y*y)*((x*(z*y))*x))*y
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) => C(<<y,y>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3648 (id H3654, kind mask)
-/
namespace Cert_H3654

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.opq (.var 2) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clash, .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 8], .clashSub [0, 2, 3, 10], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 10], .clashSub [0, 2, 3, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f x (f z y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3654

/-!
## H3660
Law as stored: x = y*(x*((z*y)*(y*((z*y)*y))))
Program (stored text, orientation law): S(z,y,h1) & S(z,y,h2) & S(h2,y,h3) => C(y,<x,<h1,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:3654 (id H3660, kind mask)
-/
namespace Cert_H3660

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 3) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 2) (.var 1)) (.free (.var 1) (.opq (.opq (.var 2) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 5], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 7, 8, 9, 10, 12], .clashSub [1, 2, 4], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4, 8, 10], .clashSub [1, 2, 4, 5, 6, 10, 12], .split 2 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 10, 12], .clashSub [1, 2, 3, 5, 6, 7, 8, 12, 14], .clashSub [1, 2, 4, 5, 6, 7, 11, 13], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 9, 11], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 11, 13], .clashSub [1, 2, 4, 5, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f z y) (f y (f (f z y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3660

/-!
## H3661
Law as stored: x = y*((x*((z*w)*((y*y)*x)))*y)
Program (stored text, orientation law): S(z,w,h1) & S(<y,y>,x,h2) & S(h1,h2,h3) => C(y,<<x,h3>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3655 (id H3661, kind mask)
-/
namespace Cert_H3661

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.node (.var 1) (.var 1)), (.var 0), (.var 5)), ((.var 4), (.var 5), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 6)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 3)) (.node (.node (.var 1) (.var 1)) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 3)) (.opq (.free (.var 1) (.var 1)) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.node (.node (.var 1) (.var 1)) (.var 0)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .split 4 [false], .split 4 [false], .clashSub [0, 1, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8, 9], .clashSub [0, 1], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .split 4 [false], .split 4 [false], .clashSub [0, 1, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f z w) (f (f y y) x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3661

/-!
## H3662
Law as stored: x = y*(y*(x*(((y*z)*y)*(y*(w*y)))))
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) & S(w,y,h3) => C(y,<y,<x,<h2,<y,h3>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3656 (id H3662, kind mask)
-/
namespace Cert_H3662

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 1), (.var 5)), ((.var 3), (.var 1), (.var 6))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 5) (.node (.var 1) (.var 6))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 1) (.node (.var 3) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.opq (.var 1) (.var 2)) (.var 1)) (.free (.var 1) (.opq (.var 3) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 8], .clashSub [1, 2, 4, 5, 6, 7, 10], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 3, 4, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f y (f x (f (f (f y z) y) (f y (f w y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3662

/-!
## H3667
Law as stored: x = ((((y*(z*x))*y)*y)*(x*x))*y
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) => C(<<<h2,y>,y>,<x,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3661 (id H3667, kind mask)
-/
namespace Cert_H3667

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 1)) (.node (.var 0) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 1)) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 0))) (.var 1)) (.var 1)) (.free (.var 0) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 4], .clashSub [0, 1], .clashSub [0, 3, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 4], .clashSub [0, 1], .clashSub [0, 3, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z x)) y) y) (f x x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3667

/-!
## H3670
Law as stored: x = y*(((y*z)*x)*(y*(x*(w*(y*y)))))
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) => C(y,<h2,<y,<x,<w,<y,y>>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3664 (id H3670, kind mask)
-/
namespace Cert_H3670

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 1), (.node (.var 5) (.node (.var 1) (.node (.var 0) (.node (.var 3) (.node (.var 1) (.var 1)))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.node (.var 1) (.node (.var 0) (.node (.var 3) (.node (.var 1) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.opq (.var 1) (.var 2)) (.var 0)) (.free (.var 1) (.free (.var 0) (.free (.var 3) (.free (.var 1) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f (f y z) x) (f y (f x (f w (f y y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3670

/-!
## H3672
Law as stored: x = ((((y*z)*((y*(x*y))*y))*y)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) & S(y,h2,h3) => C(<<<h1,<h3,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3666 (id H3672, kind mask)
-/
namespace Cert_H3672

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 3) (.node (.var 5) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.node (.var 0) (.var 1))) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 1) (.opq (.var 0) (.var 1))) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 8], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 9], .clashSub [0, 1, 2, 10], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 3, 4, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 10, 11], .clashSub [0, 2, 3, 4, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f (f y (f x y)) y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3672

/-!
## H3674
Law as stored: x = y*(y*(x*((x*y)*((y*z)*(y*y)))))
Program (stored text, orientation law): S(x,y,h1) & S(y,z,h2) => C(y,<y,<x,<h1,<h2,<y,y>>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3668 (id H3674, kind mask)
-/
namespace Cert_H3674

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 3) (.node (.var 4) (.node (.var 1) (.var 1)))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.var 0) (.var 1)) (.free (.opq (.var 1) (.var 2)) (.free (.var 1) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.nobr, .nobr, .clash, .clashSub [1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f x y) (f (f y z) (f y y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3674

/-!
## H3676
Law as stored: x = ((y*z)*(((x*(y*w))*x)*y))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,w,h2) & S(x,h2,h3) => C(<h1,<<h3,x>,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3670 (id H3676, kind mask)
-/
namespace Cert_H3676

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 3), (.var 5)), ((.var 0), (.var 5), (.var 6))], head := ((.node (.var 4) (.node (.node (.var 6) (.var 0)) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.node (.var 0) (.node (.var 1) (.var 3))) (.var 0)) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.opq (.var 0) (.opq (.var 1) (.var 3))) (.var 0)) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 3)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 2, 3, 4, 5, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 2, 3, 4, 5, 11], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 2, 3, 4, 5, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 11], .clashSub [0, 2, 3, 4, 5, 13], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 8, 9], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y z) (f (f (f x (f y w)) x) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3676

/-!
## H3681
Law as stored: x = y*((z*y)*((x*(z*x))*(y*y)))
Program (stored text, orientation law): S(z,y,h1) & S(z,x,h2) => C(y,<h1,<<x,h2>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:3675 (id H3681, kind mask)
-/
namespace Cert_H3681

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 2) (.var 1)) (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [0, 1, 2, 3, 6, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f z y) (f (f x (f z x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3681

/-!
## H3683
Law as stored: x = ((y*y)*((x*(z*(y*x)))*x))*y
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) & S(x,h2,h3) => C(<<y,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3677 (id H3683, kind mask)
-/
namespace Cert_H3683

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.node (.var 1) (.var 0)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.opq (.var 2) (.opq (.var 1) (.var 0)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.var 0) (.node (.var 2) (.node (.var 1) (.var 0))))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 6, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 4, 5, 6, 7, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 8, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f x (f z (f y x))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3683

/-!
## H3685
Law as stored: x = (y*(y*y))*((x*((z*y)*y))*y)
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(<y,<y,y>>,<<x,h2>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3679 (id H3685, kind mask)
-/
namespace Cert_H3685

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.node (.var 1) (.node (.var 1) (.var 1))), (.node (.node (.var 0) (.var 4)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.var 1))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 1) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 1)) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.clash, .clash, .br [false, false], .br [false, true], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .br [false, false], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 2, 3, 4, 6], .split 1 [true], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 2, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 13], .clashSub [0, 2, 3, 4, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f y y)) (f (f x (f (f z y) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3685

/-!
## H3687
Law as stored: x = ((((y*((y*z)*w))*y)*x)*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,w,h2) & S(y,h2,h3) => C(<<<h3,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3681 (id H3687, kind mask)
-/
namespace Cert_H3687

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 6) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 3))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 3))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 3)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f (f y z) w)) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3687

/-!
## H3695
Law as stored: x = (y*((y*(y*z))*((y*y)*x)))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<y,<h2,<<y,y>,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3689 (id H3695, kind mask)
-/
namespace Cert_H3695

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.var 4) (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.node (.var 1) (.var 1)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.free (.var 1) (.var 1)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 1, 2, 5], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 5, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f y z)) (f (f y y) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3695

/-!
## H3699
Law as stored: x = (((y*y)*(x*z))*(y*((x*y)*x)))*y
Program (stored text, orientation law): S(x,z,h1) & S(x,y,h2) => C(<<<y,y>,h1>,<y,<h2,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3693 (id H3699, kind mask)
-/
namespace Cert_H3699

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.node (.var 1) (.node (.var 4) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 2))) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 2))) (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 5, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 5, 6, 7, 8, 9], .clashSub [0, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 5, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 7, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f x z)) (f y (f (f x y) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3699

/-!
## H3704
Law as stored: x = y*(x*(y*(y*((z*(x*y))*y))))
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) & S(h2,y,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:3698 (id H3704, kind mask)
-/
namespace Cert_H3704

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 2) (.opq (.var 0) (.var 1))) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .split 4 [false], .split 1 [false], .clashSub [0, 1, 5, 8, 9], .clashSub [1, 2, 3, 7, 10, 11], .clashSub [1, 2, 6, 9, 10], .clashSub [0, 1, 5, 8, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 6, 7, 9], .clashSub [1, 2, 3, 4, 5, 7, 8, 10], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f z (f x y)) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3704

/-!
## H3708
Law as stored: x = ((((y*z)*((y*x)*y))*(x*y))*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) & S(x,y,h3) => C(<<<h1,<h2,y>>,h3>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3702 (id H3708, kind mask)
-/
namespace Cert_H3708

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.node (.var 3) (.node (.var 4) (.var 1))) (.var 5)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.var 0)) (.var 1))) (.node (.var 0) (.var 1))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 1) (.var 0)) (.var 1))) (.opq (.var 0) (.var 1))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2, 3, 6], .split 2 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 9], .clashSub [0, 2, 3, 4, 6, 8, 9, 11], .clashSub [0, 2, 3, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 6, 7, 9], .clashSub [0, 1, 3, 8, 9, 11], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .clashSub [0, 2, 3, 5, 6, 7, 9, 10, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6], .br [false, true], .clashSub [0, 1, 2, 3, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 7, 10, 11, 12], .clashSub [1, 2, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 8, 9], .clashSub [0, 1, 3, 5, 6, 7, 10, 11], .split 1 [false], .clashSub [0, 1, 6, 7, 9, 10], .clashSub [0, 1, 3, 8, 9, 11, 12], .clashSub [0, 1, 2, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7], .br [false, true], .clashSub [0, 1, 2, 3, 8, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 10, 11], .clashSub [0, 1, 3, 5, 6, 7, 12, 13], .clashSub [1, 2, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f (f y x) y)) (f x y)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3708

#print axioms Cert_H3652.model
#print axioms Cert_H3653.model
#print axioms Cert_H3654.model
#print axioms Cert_H3660.model
#print axioms Cert_H3661.model
#print axioms Cert_H3662.model
#print axioms Cert_H3667.model
#print axioms Cert_H3670.model
#print axioms Cert_H3672.model
#print axioms Cert_H3674.model
#print axioms Cert_H3676.model
#print axioms Cert_H3681.model
#print axioms Cert_H3683.model
#print axioms Cert_H3685.model
#print axioms Cert_H3687.model
#print axioms Cert_H3695.model
#print axioms Cert_H3699.model
#print axioms Cert_H3704.model
#print axioms Cert_H3708.model

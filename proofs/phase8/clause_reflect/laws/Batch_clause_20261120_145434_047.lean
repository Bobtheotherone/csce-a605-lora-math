import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145434_047
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H3799
Law as stored: x = y*(y*((x*((z*y)*(y*x)))*y))
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) & S(h1,h2,h3) => C(y,<y,<<x,h3>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3793 (id H3799, kind mask)
-/
namespace Cert_H3799

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.var 5)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.var 0)))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 1)) (.opq (.var 1) (.var 0)))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [1, 3, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 5, 6], .clashSub [1, 2, 3, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 3, 8, 9], .br [false, false], .br [false, true], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 8], .clashSub [1, 2, 3, 5, 6, 7, 10], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 10], .clashSub [1, 2, 4, 5, 7, 8, 9, 12], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 5, 6], .clashSub [1, 2, 3, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 3, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x (f (f z y) (f y x))) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3799

/-!
## H3800
Law as stored: x = y*(((x*x)*(((z*y)*(x*y))*y))*y)
Program (stored text, orientation law): S(z,y,h1) & S(x,y,h2) & S(<h1,h2>,y,h3) => C(y,<<<x,x>,h3>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3794 (id H3800, kind mask)
-/
namespace Cert_H3800

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.node (.var 3) (.var 4)), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.node (.var 0) (.var 0)) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.node (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 1))) (.var 1))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.free (.var 0) (.var 0)) (.opq (.free (.opq (.var 2) (.var 1)) (.opq (.var 0) (.var 1))) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 1))) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .br [false, true], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 8], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .br [false, true], .split 1 [false], .split 1 [false], .clashSub [0, 3, 4, 5, 6, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 6, 10], .clashSub [0, 1, 2, 6, 7, 9], .clashSub [1, 2, 3, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .br [false, true], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 10], .clashSub [1, 2, 5, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 10, 11], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5, 7], .br [false, false], .split 1 [false], .split 1 [false], .clashSub [0, 3, 4, 5, 6, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 10, 12, 13], .clashSub [0, 1, 2, 6, 7, 11], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12], .clashSub [0, 1, 2, 8, 9, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x x) (f (f (f z y) (f x y)) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3800

/-!
## H3806
Law as stored: x = y*(y*(x*((x*y)*(z*(y*y)))))
Program (stored text, orientation law): S(x,y,h1) => C(y,<y,<x,<h1,<z,<y,y>>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3800 (id H3806, kind mask)
-/
namespace Cert_H3806

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 3) (.node (.var 2) (.node (.var 1) (.var 1)))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.var 1) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.var 0) (.var 1)) (.free (.var 2) (.free (.var 1) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.nobr, .clash, .clashSub [1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f x y) (f z (f y y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3806

/-!
## H3807
Law as stored: x = y*(x*(y*((x*y)*(z*y))))
Program (stored text, orientation law): S(x,y,h1) & S(z,y,h2) & S(h1,h2,h3) => C(y,<x,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:3801 (id H3807, kind mask)
-/
namespace Cert_H3807

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 0) (.var 1)) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 7, 8, 9, 10], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 7], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, true], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 7, 8, 9, 10], .split 2 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 6, 7, 8, 9], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 7, 8, 10, 11, 12, 14, 16], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 8, 10, 12, 13, 15, 16, 17, 19, 21], .clashSub [0, 1, 4, 5, 6, 11, 12, 13, 14], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 14], .clashSub [1, 2, 4, 5, 10, 11, 12, 13], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 12], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8, 9, 10, 12], .clashSub [1, 2, 4, 5, 8, 9, 10, 11, 12, 14], .clashSub [0, 1, 4, 5, 6, 8, 10], .split 1 [false], .split 1 [true], .split 0 [true], .split 1 [true], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 8, 9, 12], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 4, 5, 9, 10, 13], .split 0 [false], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 12, 13, 16], .clashSub [1, 2, 3, 5, 7, 8, 9, 10, 11, 14, 15, 18], .clashSub [0, 1, 3, 4], .split 0 [false], .split 1 [false], .clashSub [0, 1, 5, 7, 8, 9, 10, 11, 14, 15, 18], .clashSub [1, 2, 3, 7, 9, 10, 11, 12, 13, 16, 17, 20], .clashSub [0, 1, 4, 5, 6], .split 3 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 12, 13, 16], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 11, 14, 15, 18], .split 3 [false], .split 0 [false], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 9, 12, 13, 16], .clashSub [0, 1, 3, 6], .split 1 [false], .clashSub [0, 2, 3, 8, 9, 10, 11, 14, 15, 18], .clashSub [1, 2, 4, 5, 10, 11, 12, 13, 16, 17, 20], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 8, 9, 10, 11, 14, 15, 18], .clashSub [0, 1, 3, 8], .split 1 [false], .clashSub [0, 2, 3, 10, 11, 12, 13, 16, 17, 20], .clashSub [1, 2, 4, 5, 12, 13, 14, 15, 18, 19, 22], .split 1 [false], .split 1 [false], .clashSub [0, 1, 5, 6, 10, 11, 12, 13, 16, 17, 20], .clashSub [0, 1, 3, 10], .split 1 [false], .clashSub [0, 2, 3, 12, 13, 14, 15, 18, 19, 22], .clashSub [1, 2, 4, 5, 14, 15, 16, 17, 20, 21, 24], .clashSub [0, 1, 4, 5, 6, 10, 11, 14], .split 3 [false], .clashSub [0, 1, 2, 4], .split 0 [false], .split 1 [false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 8, 9, 10, 13, 14, 17], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 9, 10, 11, 14, 15, 18], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .split 2 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 9, 10, 11, 14, 15, 18], .split 2 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 10, 11, 12, 15, 16, 19], .split 0 [false], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 9, 10, 13], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 10, 11, 14], .clashSub [0, 1, 3, 5, 6], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 7, 8, 11, 12, 15], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 7, 9, 10, 12, 13, 16, 17, 20], .clashSub [0, 1, 3, 5, 6, 12, 13, 16], .clashSub [0, 1, 4, 5, 7, 8], .br [false, true], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 8, 9, 10, 11, 13, 14, 16], .clashSub [0, 1, 4, 5, 6, 10, 12], .clashSub [1, 2, 3, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f x y) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3807

/-!
## H3813
Law as stored: x = ((y*(y*z))*((y*y)*x))*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<h2,<<y,y>,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:3806 (id H3813, kind mask)
-/
namespace Cert_H3813

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 4) (.node (.node (.var 1) (.var 1)) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.node (.var 1) (.var 1)) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.free (.var 1) (.var 1)) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clash, .clashSub [0, 1], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y z)) (f (f y y) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3813

/-!
## H3816
Law as stored: x = y*((x*x)*(y*((z*(x*(w*z)))*y)))
Program (stored text, orientation law): S(w,z,h1) & S(x,h1,h2) & S(<z,h2>,y,h3) => C(y,<<x,x>,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:3809 (id H3816, kind mask)
-/
namespace Cert_H3816

def P : Program := [{ prem := [((.var 3), (.var 2), (.var 4)), ((.var 0), (.var 4), (.var 5)), ((.node (.var 2) (.var 5)), (.var 1), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.var 6))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.node (.var 2) (.node (.var 0) (.node (.var 3) (.var 2)))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.var 1) (.opq (.free (.var 2) (.opq (.var 0) (.opq (.var 3) (.var 2)))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 3) (.var 2))))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.node (.var 3) (.var 2)))) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .br [false, false], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 8, 10, 11], .clashSub [0, 1, 3, 8, 9, 10, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 4, 8, 9, 10, 12, 13], .clashSub [0, 1, 3, 4, 6, 10, 11, 12, 14, 15], .split 0 [false], .split 0 [false], .clashSub [0, 1, 8, 9, 10, 12, 13], .clashSub [0, 1, 3, 10, 11, 12, 14, 15], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 4, 7, 8, 12, 13, 14, 16, 17], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 8, 9, 10, 12, 13], .clashSub [0, 1, 3, 10, 11, 12, 14, 15], .split 0 [false], .clashSub [0, 1, 2, 4, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 4, 6, 12, 13, 14, 16, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 12, 13, 14, 16, 17], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11, 12, 16, 17], .clashSub [0, 1, 3, 4, 7, 8, 14, 15, 16, 18, 19], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 8, 9, 10, 12, 13], .clashSub [0, 1, 3, 10, 11, 12, 14, 15], .split 0 [false], .clashSub [0, 1, 2, 4, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 4, 6, 12, 13, 14, 16, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 12, 13, 14, 16, 17], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 12, 13, 14, 16, 17], .clashSub [0, 1, 3, 4, 7, 8, 14, 15, 16, 18, 19], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 12, 13, 14, 16, 17], .split 0 [false], .clashSub [0, 1, 2, 4, 12, 13, 14, 16, 17], .clashSub [0, 1, 3, 4, 6, 14, 15, 16, 18, 19], .split 0 [false], .split 0 [false], .clashSub [0, 1, 12, 13, 14, 16, 17], .clashSub [0, 1, 3, 14, 15, 16, 18, 19], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 14, 15, 16, 18, 19], .clashSub [0, 1, 3, 4, 7, 8, 16, 17, 18, 20, 21], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 8, 9, 10, 12, 13], .clashSub [0, 1, 3, 10, 11, 12, 14, 15], .split 0 [false], .clashSub [0, 1, 2, 4, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 4, 6, 12, 13, 14, 16, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 12, 13, 14, 16, 17], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 12, 13, 14, 16, 17], .clashSub [0, 1, 3, 4, 7, 8, 14, 15, 16, 18, 19], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 12, 13, 14, 16, 17], .split 0 [false], .clashSub [0, 1, 2, 4, 12, 13, 14, 16, 17], .clashSub [0, 1, 3, 4, 6, 14, 15, 16, 18, 19], .split 0 [false], .split 0 [false], .clashSub [0, 1, 12, 13, 14, 16, 17], .clashSub [0, 1, 3, 14, 15, 16, 18, 19], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 12, 13, 14, 18, 19], .clashSub [0, 1, 3, 4, 7, 8, 16, 17, 18, 20, 21], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 12, 13, 14, 16, 17], .split 0 [false], .clashSub [0, 1, 2, 4, 12, 13, 14, 16, 17], .clashSub [0, 1, 3, 4, 6, 14, 15, 16, 18, 19], .split 0 [false], .split 0 [false], .clashSub [0, 1, 12, 13, 14, 16, 17], .clashSub [0, 1, 3, 14, 15, 16, 18, 19], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 14, 15, 16, 18, 19], .clashSub [0, 1, 3, 4, 7, 8, 16, 17, 18, 20, 21], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 12, 13, 14, 16, 17], .clashSub [0, 1, 3, 14, 15, 16, 18, 19], .split 0 [false], .clashSub [0, 1, 2, 4, 14, 15, 16, 18, 19], .clashSub [0, 1, 3, 4, 6, 16, 17, 18, 20, 21], .split 0 [false], .split 0 [false], .clashSub [0, 1, 14, 15, 16, 18, 19], .clashSub [0, 1, 3, 16, 17, 18, 20, 21], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 16, 17, 18, 20, 21], .clashSub [0, 1, 3, 4, 7, 8, 18, 19, 20, 22, 23], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 1, 2, 4], .split 5 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 2, 4, 5, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 9], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13], .clashSub [0, 1, 2, 4, 5, 7], .br [false, false], .clashSub [1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 10, 11], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x x) (f y (f (f z (f x (f w z))) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3816

/-!
## H3818
Law as stored: x = y*(y*(((z*((x*y)*y))*(x*x))*y))
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) & S(z,h2,h3) => C(y,<y,<<h3,<x,x>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3811 (id H3818, kind mask)
-/
namespace Cert_H3818

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 5) (.node (.var 0) (.var 0))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 2) (.node (.node (.var 0) (.var 1)) (.var 1))) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.var 2) (.opq (.opq (.var 0) (.var 1)) (.var 1))) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.node (.var 0) (.var 1)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [2, 3, 4, 6], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 11, 12], .clashSub [1, 2, 3, 5, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f z (f (f x y) y)) (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3818

/-!
## H3841
Law as stored: x = ((((y*z)*y)*((y*y)*(x*x)))*x)*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,y>,<<y,y>,<x,x>>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3833 (id H3841, kind mask)
-/
namespace Cert_H3841

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0)))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0)))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.free (.var 1) (.var 1)) (.free (.var 0) (.var 0)))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 1], .clashSub [0, 3], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 1], .clashSub [0, 3], .clashSub [0, 5, 6, 7], .clashSub [0, 2, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f (f y y) (f x x))) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3841

/-!
## H3845
Law as stored: x = ((((y*y)*(y*z))*(x*x))*y)*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<<y,y>,h1>,<x,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3837 (id H3845, kind mask)
-/
namespace Cert_H3845

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.node (.var 0) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))) (.node (.var 0) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 2))) (.free (.var 0) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 3], .clashSub [0, 1], .clashSub [0, 3, 4, 5], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 5], .clashSub [0, 1], .clashSub [0, 3, 5, 7], .clashSub [0, 2, 4, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f y z)) (f x x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3845

/-!
## H3846
Law as stored: x = y*(y*((x*((z*y)*(x*y)))*y))
Program (stored text, orientation law): S(z,y,h1) & S(x,y,h2) => C(y,<y,<<x,<h1,h2>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3838 (id H3846, kind mask)
-/
namespace Cert_H3846

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.node (.var 3) (.var 4))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 1)))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.free (.opq (.var 2) (.var 1)) (.opq (.var 0) (.var 1)))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 5, 6], .clashSub [1, 2, 3, 4, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x (f (f z y) (f x y))) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3846

/-!
## H3856
Law as stored: x = (((y*((x*y)*(z*y)))*y)*x)*y
Program (stored text, orientation law): S(x,y,h1) & S(z,y,h2) & S(h1,h2,h3) & S(y,h3,h4) => C(<<h4,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3848 (id H3856, kind mask)
-/
namespace Cert_H3856

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.var 6) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.var 1)))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.opq (.var 0) (.var 1)) (.opq (.var 2) (.var 1)))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 5], .br [false, true], .clashSub [0, 1, 2], .clash, .clashSub [1, 2, 3, 4, 7], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [1, 2, 3, 7], .br [false, true], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 6, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 13], .clashSub [1, 2, 3, 4, 9], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 11, 12], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 11, 12, 13], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 11, 12], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 10, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f x y) (f z y))) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3856

/-!
## H3862
Law as stored: x = ((y*z)*(((x*(y*y))*x)*y))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,<y,y>,h2) => C(<h1,<<h2,x>,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3854 (id H3862, kind mask)
-/
namespace Cert_H3862

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.node (.var 1) (.var 1)), (.var 4))], head := ((.node (.var 3) (.node (.node (.var 4) (.var 0)) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 0)) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.opq (.var 0) (.free (.var 1) (.var 1))) (.var 0)) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 1)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 2, 3, 4, 5, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 2, 3, 4, 5, 11], .clashSub [0, 1], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f (f x (f y y)) x) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3862

/-!
## H3867
Law as stored: x = ((((y*x)*y)*(z*y))*((y*y)*x))*y
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) & S(<h1,y>,h2,h3) => C(<h3,<<y,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3859 (id H3867, kind mask)
-/
namespace Cert_H3867

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.node (.var 3) (.var 1)), (.var 4), (.var 5))], head := ((.node (.var 5) (.node (.node (.var 1) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.var 2) (.var 1))) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.free (.opq (.var 1) (.var 0)) (.var 1)) (.opq (.var 2) (.var 1))) (.free (.free (.var 1) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .br [false, false], .br [false, true], .clashSub [0, 1], .split 2 [false], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 2, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [0, 2, 3, 4, 5, 7, 9, 10], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1], .split 2 [false], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 2, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 9, 10], .clashSub [0, 2, 3, 4, 5, 7, 11, 12], .clashSub [0, 1], .split 2 [false], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5, 10], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1], .split 5 [false], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 2, 3, 4, 5, 10, 11], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 7, 9, 11, 12], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1], .split 8 [false], .clashSub [0, 1, 2, 3, 10, 11], .clashSub [0, 2, 3, 4, 5, 12, 13], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 7, 11, 13, 14], .clashSub [0, 1], .split 11 [false], .clashSub [0, 1, 2, 3, 12, 13], .clashSub [0, 2, 3, 4, 5, 14, 15], .clashSub [0, 1, 2, 3, 4, 5, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y x) y) (f z y)) (f (f y y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3867

/-!
## H3879
Law as stored: x = y*(x*(((x*y)*(z*x))*y))
Program (stored text, orientation law): S(x,y,h1) & S(z,x,h2) & S(h1,h2,h3) => C(y,<x,<h3,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3870 (id H3879, kind mask)
-/
namespace Cert_H3879

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 5) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.opq (.var 0) (.var 1)) (.opq (.var 2) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 9], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 10], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 6, 7], .split 3 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 10], .split 3 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 7, 8, 9, 11, 12, 14, 15], .clashSub [0, 1, 3, 4, 5, 7, 8, 10, 11], .clashSub [0, 1, 2, 8, 9], .br [false, false], .split 3 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 9, 10], .split 3 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 12, 14, 15], .clashSub [0, 1, 3, 4, 5, 6, 8, 10, 11], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 4, 5, 7, 9, 10], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f (f x y) (f z x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3879

/-!
## H3885
Law as stored: x = y*((x*((z*((x*y)*y))*(y*y)))*y)
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) & S(z,h2,h3) => C(y,<<x,<h3,<y,y>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3876 (id H3885, kind mask)
-/
namespace Cert_H3885

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 5) (.node (.var 1) (.var 1)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.node (.var 0) (.var 1)) (.var 1))) (.node (.var 1) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.opq (.opq (.var 0) (.var 1)) (.var 1))) (.free (.var 1) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.node (.var 0) (.var 1)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 4, 5, 8], .clashSub [0, 1, 2, 8, 9], .clashSub [2, 3, 4, 6], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 10, 11], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z (f (f x y) y)) (f y y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3885

#print axioms Cert_H3799.model
#print axioms Cert_H3800.model
#print axioms Cert_H3806.model
#print axioms Cert_H3807.model
#print axioms Cert_H3813.model
#print axioms Cert_H3816.model
#print axioms Cert_H3818.model
#print axioms Cert_H3841.model
#print axioms Cert_H3845.model
#print axioms Cert_H3846.model
#print axioms Cert_H3856.model
#print axioms Cert_H3862.model
#print axioms Cert_H3867.model
#print axioms Cert_H3879.model
#print axioms Cert_H3885.model

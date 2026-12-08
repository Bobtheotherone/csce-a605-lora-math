import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145348_044
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H3529
Law as stored: x = ((((y*z)*y)*((x*x)*w))*y)*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,y>,<<x,x>,w>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3525 (id H3529, kind mask)
-/
namespace Cert_H3529

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.free (.var 0) (.var 0)) (.var 3))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 2, 3, 4, 5, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 1, 2, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) y) (f (f x x) w)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3529

/-!
## H3545
Law as stored: x = ((y*y)*(z*y))*(((x*y)*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(x,y,h2) => C(<<y,y>,h1>,<<h2,x>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3541 (id H3545, kind mask)
-/
namespace Cert_H3545

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.var 1) (.var 1)) (.var 3)), (.node (.node (.var 4) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 1))) (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .clash, .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 4], .split 1 [false], .clashSub [0, 1, 2, 5, 7], .clashSub [1, 2, 4, 5, 7, 9], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 4, 5], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 4], .split 1 [false], .clashSub [0, 1, 2, 5, 7], .clashSub [1, 2, 4, 5, 7, 9], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f z y)) (f (f (f x y) x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3545

/-!
## H3554
Law as stored: x = ((((y*z)*y)*((x*x)*w))*(y*w))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,w,h2) => C(<<<h1,y>,<<x,x>,w>>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:3550 (id H3554, kind mask)
-/
namespace Cert_H3554

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 3), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 5)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.node (.var 1) (.var 3))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.free (.var 0) (.var 0)) (.var 3))) (.opq (.var 1) (.var 3)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 3, 4, 8, 9], .clashSub [0, 2, 3, 7, 8], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 8, 11, 12], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 1 [false], .clashSub [0, 1, 5, 6, 7], .clashSub [0, 2, 3, 7, 8, 9], .br [false, false], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 1, 2, 3, 5, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) y) (f (f x x) w)) (f y w)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3554

/-!
## H3557
Law as stored: x = (y*z)*((x*x)*((z*x)*((z*z)*z)))
Program (stored text, orientation law): S(y,z,h1) & S(z,x,h2) => C(h1,<<x,x>,<h2,<<z,z>,z>>>,x)
Provenance: runs8/sweep/clause.jsonl:3553 (id H3557, kind mask)
-/
namespace Cert_H3557

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 0), (.var 4))], head := ((.var 3), (.node (.node (.var 0) (.var 0)) (.node (.var 4) (.node (.node (.var 2) (.var 2)) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 0)) (.node (.node (.var 2) (.var 0)) (.node (.node (.var 2) (.var 2)) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.opq (.var 2) (.var 0)) (.free (.free (.var 2) (.var 2)) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 5 [false], .clashSub [0, 2, 3, 4, 12], .clashSub [1, 2, 4, 5, 6, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f (f x x) (f (f z x) (f (f z z) z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3557

/-!
## H3559
Law as stored: x = y*((x*(x*(y*y)))*((z*y)*y))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(y,<<x,<x,<y,y>>>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:3555 (id H3559, kind mask)
-/
namespace Cert_H3559

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 1)))) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 1)))) (.node (.node (.var 2) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 0) (.free (.var 1) (.var 1)))) (.opq (.opq (.var 2) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.clash, .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2], .br [false, false], .br [false, true], .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 4, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f x (f y y))) (f (f z y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3559

/-!
## H3568
Law as stored: x = ((y*y)*((x*z)*x))*y
Program (stored text, orientation law): S(x,z,h1) => C(<<y,y>,<h1,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3564 (id H3568, kind mask)
-/
namespace Cert_H3568

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 3) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 5], .clashSub [0, 2, 3, 7], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 7], .clashSub [0, 2, 3, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f x z) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3568

/-!
## H3572
Law as stored: x = ((y*(y*(y*z)))*((y*y)*(x*x)))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<h3,<<y,y>,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3568 (id H3572, kind mask)
-/
namespace Cert_H3572

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 5) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.node (.var 1) (.var 2)))) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 1) (.var 2)))) (.free (.free (.var 1) (.var 1)) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 1) (.var 2))))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y (f y z))) (f (f y y) (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3572

/-!
## H3589
Law as stored: x = (((((y*(y*x))*z)*x)*y)*y)*(y*y)
Program (stored text, orientation law): S(y,x,h1) & S(y,h1,h2) => C(<<<<h2,z>,x>,y>,y>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:3584 (id H3589, kind mask)
-/
namespace Cert_H3589

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.node (.var 4) (.var 2)) (.var 0)) (.var 1)) (.var 1)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 0))) (.var 2)) (.var 0)) (.var 1)) (.var 1)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 0))) (.var 2)) (.var 0)) (.var 1)) (.var 1))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 2, 3], .clash, .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [1, 2, 3], .br [false, false], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 7], .clashSub [0, 2, 3, 5, 7, 9], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 2, 4, 6, 7, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [1, 6], .clashSub [1, 7], .clashSub [1, 8], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10], .clashSub [1, 8], .clashSub [1, 9], .clashSub [1, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y (f y x)) z) x) y) y) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3589

/-!
## H3590
Law as stored: x = y*(x*(y*((z*x)*(y*y))))
Program (stored text, orientation law): S(z,x,h1) => C(y,<x,<y,<h1,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3585 (id H3590, kind mask)
-/
namespace Cert_H3590

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 3) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.opq (.var 2) (.var 0)) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.nobr, .clash, .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f z x) (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3590

/-!
## H3604
Law as stored: x = ((y*(y*z))*((y*y)*(x*x)))*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<h2,<<y,y>,<x,x>>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:3598 (id H3604, kind mask)
-/
namespace Cert_H3604

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 4) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0)))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0)))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.free (.var 1) (.var 1)) (.free (.var 0) (.var 0))))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1], .clashSub [0, 1], .clashSub [0, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y z)) (f (f y y) (f x x))) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3604

/-!
## H3631
Law as stored: x = (((y*((x*(y*y))*z))*x)*y)*y
Program (stored text, orientation law): S(x,<y,y>,h1) & S(h1,z,h2) & S(y,h2,h3) => C(<<h3,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3625 (id H3631, kind mask)
-/
namespace Cert_H3631

def P : Program := [{ prem := [((.var 0), (.node (.var 1) (.var 1)), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 2))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.opq (.var 0) (.free (.var 1) (.var 1))) (.var 2))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 1))))), (.var (.opq (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 2)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 8 [true], .clashSub [0, 1, 2, 3, 4, 7, 9, 10], .split 2 [false], .clashSub [0, 1, 10, 12, 13], .clashSub [0, 2, 3, 12, 14, 15], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 1, 2, 3, 7, 8, 9], .clashSub [0, 1, 2, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 8, 9, 10], .clashSub [0, 1, 2, 3, 9, 10, 11], .clashSub [0, 1, 2, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f x (f y y)) z)) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3631

/-!
## H3637
Law as stored: x = y*((x*((z*x)*((y*y)*(x*y))))*y)
Program (stored text, orientation law): S(z,x,h1) & S(x,y,h2) => C(y,<<x,<h1,<<y,y>,h2>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3631 (id H3637, kind mask)
-/
namespace Cert_H3637

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 3) (.node (.node (.var 1) (.var 1)) (.var 4)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 1))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.var 0)) (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 1))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 6, 8], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 7], .clashSub [1, 2, 4, 5, 9], .clashSub [1, 2, 3, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z x) (f (f y y) (f x y)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3637

/-!
## H3642
Law as stored: x = ((y*(((x*(x*y))*(x*z))*x))*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(x,h1,h2) & S(x,z,h3) => C(<<y,<<h2,h3>,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3636 (id H3642, kind mask)
-/
namespace Cert_H3642

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 0), (.var 2), (.var 5))], head := ((.node (.node (.var 1) (.node (.node (.var 4) (.var 5)) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.node (.var 0) (.var 2))) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.opq (.var 0) (.opq (.var 0) (.var 1))) (.opq (.var 0) (.var 2))) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 3, 4], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 5, 6], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 2, 3, 4, 8, 9], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 3, 4, 5], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 8, 9], .clashSub [0, 5, 6, 7], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 2, 3, 10, 11], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 2, 3, 10, 11], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 11, 12], .clashSub [0, 2, 3, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f x (f x y)) (f x z)) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3642

/-!
## H3650
Law as stored: x = y*((x*(y*x))*(z*((y*(x*y))*y)))
Program (stored text, orientation law): S(y,x,h1) & S(x,y,h2) => C(y,<<x,h1>,<z,<<y,h2>,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:3644 (id H3650, kind mask)
-/
namespace Cert_H3650

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.var 2) (.node (.node (.var 1) (.var 4)) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 2) (.node (.node (.var 1) (.node (.var 0) (.var 1))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.free (.var 2) (.free (.free (.var 1) (.opq (.var 0) (.var 1))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 4], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 8, 9], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 6, 8, 9], .clashSub [1, 2, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y x)) (f z (f (f y (f x y)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3650

#print axioms Cert_H3529.model
#print axioms Cert_H3545.model
#print axioms Cert_H3554.model
#print axioms Cert_H3557.model
#print axioms Cert_H3559.model
#print axioms Cert_H3568.model
#print axioms Cert_H3572.model
#print axioms Cert_H3589.model
#print axioms Cert_H3590.model
#print axioms Cert_H3604.model
#print axioms Cert_H3631.model
#print axioms Cert_H3637.model
#print axioms Cert_H3642.model
#print axioms Cert_H3650.model

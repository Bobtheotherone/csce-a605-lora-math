import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145101_033
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H2643
Law as stored: x = ((((y*z)*y)*(x*x))*(y*y))*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,y>,<x,x>>,<y,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2654 (id H2643, kind mask)
-/
namespace Cert_H2643

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.node (.var 0) (.var 0))) (.node (.var 1) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 0) (.var 0))) (.node (.var 1) (.var 1))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.var 0) (.var 0))) (.free (.var 1) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 5], .clashSub [0, 4, 5], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 3, 5], .clashSub [0, 1], .clashSub [0, 3, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f x x)) (f y y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2643

/-!
## H2644
Law as stored: x = (y*z)*(x*((x*z)*((z*z)*z)))
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) => C(h1,<x,<h2,<<z,z>,z>>>,x)
Provenance: runs8/sweep/clause.jsonl:2655 (id H2644, kind mask)
-/
namespace Cert_H2644

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 3), (.node (.var 0) (.node (.var 4) (.node (.node (.var 2) (.var 2)) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.node (.node (.var 2) (.var 2)) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 0) (.var 2)) (.free (.free (.var 2) (.var 2)) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.nobr, .nobr, .split 0 [false], .clash, .clashSub [1, 2, 3, 4], .split 0 [false], .clash, .clashSub [1, 2, 3, 4, 5], .split 1 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3, 4, 7, 8, 9], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f (f x z) (f (f z z) z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2644

/-!
## H2645
Law as stored: x = (y*(((y*x)*(y*(y*z)))*x))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) & S(y,h2,h3) => C(<y,<<h1,h3>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2656 (id H2645, kind mask)
-/
namespace Cert_H2645

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 5)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 2)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 1) (.var 0)) (.opq (.var 1) (.opq (.var 1) (.var 2)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2, 9], .clashSub [0, 1, 2, 3, 10], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 11, 12], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 3, 8, 9], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 10, 11], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 15, 16], .clashSub [0, 1, 2, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y x) (f y (f y z))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2645

/-!
## H2651
Law as stored: x = ((y*(y*z))*((y*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<h2,<<y,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2662 (id H2651, kind mask)
-/
namespace Cert_H2651

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 4) (.node (.node (.var 1) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.free (.var 1) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y z)) (f (f y y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2651

/-!
## H2652
Law as stored: x = (y*((((x*y)*x)*(y*z))*x))*y
Program (stored text, orientation law): S(x,y,h1) & S(h1,x,h2) & S(y,z,h3) => C(<y,<<h2,h3>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2663 (id H2652, kind mask)
-/
namespace Cert_H2652

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 4) (.var 5)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.node (.var 1) (.var 2))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.opq (.var 0) (.var 1)) (.var 0)) (.opq (.var 1) (.var 2))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 3, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 10], .split 0 [false], .split 0 [false], .clashSub [0, 2, 4, 5, 6, 7, 8, 9, 11, 12, 14], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16], .clashSub [0, 1, 3, 6, 7, 8, 9, 10, 12, 13, 15], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 11], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 9, 11], .clashSub [0, 2, 3, 4, 6, 7, 8, 10, 11, 13], .clashSub [0, 1, 3, 5, 6, 7, 9, 10, 12], .split 8 [false], .clashSub [0, 1, 2, 3, 9, 11], .clashSub [0, 2, 3, 4, 5, 11, 13], .br [false, true], .br [false, false], .split 1 [true], .clash, .split 0 [false], .split 2 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 11, 12], .clashSub [0, 2, 3, 4, 5, 8, 11, 12, 13], .clashSub [0, 2, 4, 5], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 7, 8], .split 2 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 9, 10], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 11, 12, 13, 14], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 9, 10, 13, 15, 17, 18], .clashSub [0, 2, 3, 4, 6, 11, 12, 15, 17, 19, 20], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6, 8, 10, 11], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 9, 10], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f x y) x) (f y z)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2652

/-!
## H2660
Law as stored: x = ((((y*z)*((y*x)*y))*y)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<<<h1,<h2,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2670 (id H2660, kind mask)
-/
namespace Cert_H2660

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 3) (.node (.var 4) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 1) (.var 0)) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 4, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f (f y x) y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2660

/-!
## H2661
Law as stored: x = (y*y)*((y*y)*((x*(z*x))*(y*y)))
Program (stored text, orientation law): S(z,x,h1) => C(<y,y>,<<y,y>,<<x,h1>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2671 (id H2661, kind mask)
-/
namespace Cert_H2661

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 3)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [1, 6], .clashSub [1, 2, 4, 5], .clashSub [0, 4], .clashSub [0, 1], .clashSub [1, 8], .clashSub [1, 2, 4, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f y y) (f (f x (f z x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2661

/-!
## H2663
Law as stored: x = y*(x*(y*(y*((z*(y*y))*y))))
Program (stored text, orientation law): S(z,<y,y>,h1) => C(y,<x,<y,<y,<h1,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:2673 (id H2663, kind mask)
-/
namespace Cert_H2663

def P : Program := [{ prem := [((.var 2), (.node (.var 1) (.var 1)), (.var 3))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.var 3) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.free (.opq (.var 2) (.free (.var 1) (.var 1))) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .clash, .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .clashSub [1, 4, 5], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 6, 7], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f z (f y y)) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2663

/-!
## H2676
Law as stored: x = (((y*((x*(x*y))*z))*x)*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(x,h1,h2) & S(h2,z,h3) & S(y,h3,h4) => C(<<h4,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2686 (id H2676, kind mask)
-/
namespace Cert_H2676

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 4), (.var 2), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.var 6) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 2))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.opq (.var 0) (.opq (.var 0) (.var 1))) (.var 2))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3, 4], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 4, 6, 7], .split 0 [true], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 3, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 9, 11, 12, 13, 15, 17, 18], .clashSub [0, 2, 3, 4, 6, 8, 14, 15, 17, 19, 20], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 9, 10], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 6, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 3, 4, 6, 7], .split 3 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 7, 8, 9], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 3, 5, 6, 8, 10, 12, 13, 14], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 8, 9, 11, 13, 15, 17], .clashSub [0, 2, 3, 4, 6, 8, 10, 11, 13, 15, 17, 19], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6, 8, 10, 12, 14], .clashSub [0, 1, 3], .split 2 [false], .split 2 [false], .split 3 [false], .clashSub [0, 3, 4, 6, 8, 10, 12], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 11, 13, 14, 15], .clashSub [0, 2, 3, 4, 6, 8, 9, 13, 15, 16, 17], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 8, 10, 11, 12], .clashSub [0, 2, 4, 6, 7, 8], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 9, 10], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 11, 12], .clashSub [0, 1, 2, 3, 12, 13], .clashSub [0, 1, 2, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f x (f x y)) z)) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2676

/-!
## H2680
Law as stored: x = y*((z*y)*((x*(w*x))*(y*y)))
Program (stored text, orientation law): S(z,y,h1) & S(w,x,h2) => C(y,<h1,<<x,h2>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2690 (id H2680, kind mask)
-/
namespace Cert_H2680

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 0), (.var 5))], head := ((.var 1), (.node (.var 4) (.node (.node (.var 0) (.var 5)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.node (.node (.var 0) (.node (.var 3) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 2) (.var 1)) (.free (.free (.var 0) (.opq (.var 3) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 3) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [0, 1, 2, 3, 6, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 6, 9], .clashSub [0, 1, 2, 3, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f z y) (f (f x (f w x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2680

/-!
## H2688
Law as stored: x = ((((y*y)*(x*(z*w)))*x)*y)*y
Program (stored text, orientation law): S(z,w,h1) & S(x,h1,h2) => C(<<<<y,y>,h2>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2698 (id H2688, kind mask)
-/
namespace Cert_H2688

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 5)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.node (.var 2) (.var 3)))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.opq (.var 2) (.var 3)))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 3)))))]
def I : List Ins := [.clash, .nobr, .nobr, .clashSub [0, 2], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y y) (f x (f z w))) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2688

/-!
## H2691
Law as stored: x = y*((x*((z*z)*x))*(y*y))
Program (stored text, orientation law): S(<z,z>,x,h1) => C(y,<<x,h1>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2701 (id H2691, kind mask)
-/
namespace Cert_H2691

def P : Program := [{ prem := [((.node (.var 2) (.var 2)), (.var 0), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 2)) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.free (.var 2) (.var 2)) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 2) (.var 2)) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z z) x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2691

/-!
## H2696
Law as stored: x = ((y*y)*((x*((z*w)*w))*x))*y
Program (stored text, orientation law): S(z,w,h1) & S(h1,w,h2) & S(x,h2,h3) => C(<<y,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2706 (id H2696, kind mask)
-/
namespace Cert_H2696

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 0), (.var 5), (.var 6))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 2) (.var 3)) (.var 3))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.opq (.opq (.var 2) (.var 3)) (.var 3))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.node (.var 2) (.var 3)) (.var 3)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 7], .clashSub [0, 2, 3, 9], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 13], .clashSub [0, 2, 3, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y y) (f (f x (f (f z w) w)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2696

/-!
## H2702
Law as stored: x = (y*((y*(y*(y*z)))*x))*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<y,<h3,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2712 (id H2702, kind mask)
-/
namespace Cert_H2702

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 5) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.var 1) (.node (.var 1) (.var 2)))) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 1) (.var 2)))) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 1) (.var 2))))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .split 2 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [2, 3, 4, 5], .br [false, false], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [1, 6, 7, 8, 9], .split 2 [false], .clashSub [0, 1, 3, 4, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 13, 14, 15], .clashSub [0, 1, 2, 3, 4, 7, 8, 9, 10], .clashSub [1, 8, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f y (f y z))) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2702

/-!
## H2707
Law as stored: x = y*(x*(y*(y*((z*(y*x))*y))))
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) & S(h2,y,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:2717 (id H2707, kind mask)
-/
namespace Cert_H2707

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 2) (.opq (.var 1) (.var 0))) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 6, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f z (f y x)) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2707

/-!
## H2712
Law as stored: x = (((((y*(y*z))*w)*(y*y))*y)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(h2,w,h3) => C(<<<h3,<y,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2722 (id H2712, kind mask)
-/
namespace Cert_H2712

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 5), (.var 3), (.var 6))], head := ((.node (.node (.node (.var 6) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 3)) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 3)) (.free (.var 1) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1], .clashSub [0, 3, 4, 5], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 7, 9, 10, 11], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7, 9, 10, 11], .clashSub [0, 2, 3, 4, 6, 7, 9, 11, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 11, 12, 13], .clashSub [0, 2, 3, 5, 9, 11, 13, 14, 15], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 3, 4, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 6, 8, 9, 10], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 4, 5, 7, 8], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 3, 4, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 6, 8, 9, 10], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 3, 4, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 6, 8, 9, 10], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 7, 9, 11], .clashSub [0, 3, 9, 11, 13], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 9, 11, 13], .clashSub [0, 3, 11, 13, 15], .clashSub [0, 1, 3, 5, 10, 12, 14], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 9, 11, 13], .clashSub [0, 3, 11, 13, 15], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7, 8, 9, 11, 13, 15], .clashSub [0, 3, 13, 15, 17], .clashSub [0, 1, 3, 5, 12, 14, 16], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 9, 11, 13], .clashSub [0, 3, 11, 13, 15], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 11, 13, 15], .clashSub [0, 3, 13, 15, 17], .clashSub [0, 1, 3, 5, 12, 14, 16], .clashSub [0, 2, 3, 4, 6, 8, 10, 12], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 11, 13, 15], .clashSub [0, 3, 13, 15, 17], .clashSub [0, 5, 6, 8, 10, 12, 14, 16], .clashSub [0, 4, 5, 7, 9, 11, 13, 15], .clashSub [0, 2, 3, 5, 10, 12, 14], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 5, 6], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9], .clashSub [0, 3, 4, 6, 7, 8], .clashSub [0, 3, 5, 6, 7, 10, 11, 12, 13], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f (f y (f y z)) w) (f y y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2712

/-!
## H2713
Law as stored: x = (((((y*x)*(z*x))*y)*x)*y)*y
Program (stored text, orientation law): S(y,x,h1) & S(z,x,h2) & S(h1,h2,h3) => C(<<<h3,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2723 (id H2713, kind mask)
-/
namespace Cert_H2713

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 0))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 0)) (.opq (.var 2) (.var 0))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 3, 4, 6, 7, 8, 9], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 9], .clashSub [0, 2, 3, 4, 6, 7, 11], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 11], .clashSub [0, 2, 3, 5, 6, 8, 9, 13], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 10], .clashSub [0, 3, 4, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 2, 5, 10], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 9, 10], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [0, 1, 2, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) (f z x)) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2713

/-!
## H2729
Law as stored: x = y*((x*y)*(x*(y*(z*y))))
Program (stored text, orientation law): S(x,y,h1) & S(z,y,h2) => C(y,<h1,<x,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:2739 (id H2729, kind mask)
-/
namespace Cert_H2729

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.var 0) (.free (.var 1) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 10], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f x (f y (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2729

#print axioms Cert_H2643.model
#print axioms Cert_H2644.model
#print axioms Cert_H2645.model
#print axioms Cert_H2651.model
#print axioms Cert_H2652.model
#print axioms Cert_H2660.model
#print axioms Cert_H2661.model
#print axioms Cert_H2663.model
#print axioms Cert_H2676.model
#print axioms Cert_H2680.model
#print axioms Cert_H2688.model
#print axioms Cert_H2691.model
#print axioms Cert_H2696.model
#print axioms Cert_H2702.model
#print axioms Cert_H2707.model
#print axioms Cert_H2712.model
#print axioms Cert_H2713.model
#print axioms Cert_H2729.model

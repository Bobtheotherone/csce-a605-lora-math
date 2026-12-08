import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144219_008
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0517
Law as stored: x = y*(x*(y*((z*x)*((x*y)*y))))
Program (stored text, orientation law): S(z,x,h1) & S(x,y,h2) & S(h2,y,h3) & S(h1,h3,h4) => C(y,<x,<y,h4>>,x)
Provenance: runs8/sweep/clause.jsonl:563 (id H0517, kind mask)
-/
namespace Cert_H0517

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5)), ((.var 3), (.var 5), (.var 6))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 6))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.node (.var 0) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 2) (.var 0)) (.opq (.opq (.var 0) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.node (.node (.var 0) (.var 1)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3, 4, 7, 8, 9], .clashSub [0, 1, 3], .clashSub [0, 1, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 8], .split 1 [false], .split 1 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 8, 9, 10, 11], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 6, 7, 11, 12, 15], .clashSub [1, 2, 3, 4, 8, 9, 12, 13, 14, 16, 17, 18], .clashSub [0, 1, 3], .clashSub [0, 1, 10, 11, 12, 14, 15, 16], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 1, 3], .clashSub [0, 1, 5, 6, 7, 9], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 10], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6, 8], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3, 4, 7, 8, 9], .clashSub [0, 1, 3], .clashSub [0, 1, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 8, 10], .split 1 [false], .split 1 [false], .split 1 [false], .split 0 [false], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 4, 5, 8, 9, 10, 12, 13, 14, 16], .clashSub [1, 2, 3, 4, 6, 7, 10, 11, 12, 14, 15, 16, 18], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 9, 10, 11, 13], .clashSub [1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 15], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14], .clashSub [0, 1, 3], .clashSub [0, 1, 5, 6, 7, 9], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 10, 12], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f z x) (f (f x y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0517

/-!
## H0531
Law as stored: x = (y*(((y*x)*(y*(x*z)))*x))*y
Program (stored text, orientation law): S(y,x,h1) & S(x,z,h2) & S(y,h2,h3) => C(<y,<<h1,h3>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:577 (id H0531, kind mask)
-/
namespace Cert_H0531

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 5)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.node (.var 0) (.var 2)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 1) (.var 0)) (.opq (.var 1) (.opq (.var 0) (.var 2)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 3, 8], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2, 9], .clashSub [0, 1, 2, 5, 6, 7, 8], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 3, 5, 6], .br [false, true], .clashSub [0, 1, 2, 6, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 11, 12], .clashSub [0, 1, 2, 9, 10], .clashSub [1, 2, 3, 4, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y x) (f y (f x z))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0531

/-!
## H0536
Law as stored: x = ((((y*y)*x)*(y*y))*(x*(z*z)))*y
Program (stored text, orientation law): S(x,<z,z>,h1) => C(<<<<y,y>,x>,<y,y>>,h1>,y,x)
Provenance: runs8/sweep/clause.jsonl:582 (id H0536, kind mask)
-/
namespace Cert_H0536

def P : Program := [{ prem := [((.var 0), (.node (.var 2) (.var 2)), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.node (.var 1) (.var 1))) (.var 3)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.node (.var 1) (.var 1))) (.node (.var 0) (.node (.var 2) (.var 2)))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 0)) (.free (.var 1) (.var 1))) (.opq (.var 0) (.free (.var 2) (.var 2))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 2)))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 3, 4], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2, 3, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) x) (f y y)) (f x (f z z))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0536

/-!
## H0537
Law as stored: x = ((((y*z)*y)*x)*(y*y))*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,y>,x>,<y,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:583 (id H0537, kind mask)
-/
namespace Cert_H0537

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 0)) (.node (.var 1) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 0)) (.node (.var 1) (.var 1))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 0)) (.free (.var 1) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1], .split 0 [false], .clash, .clashSub [0, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) x) (f y y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0537

/-!
## H0538
Law as stored: x = y*(y*((x*(y*x))*(z*(y*y))))
Program (stored text, orientation law): S(y,x,h1) => C(y,<y,<<x,h1>,<z,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:584 (id H0538, kind mask)
-/
namespace Cert_H0538

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.var 3)) (.node (.var 2) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 2) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.free (.var 2) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [1, 2], .clash, .clashSub [1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x (f y x)) (f z (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0538

/-!
## H0539
Law as stored: x = ((y*z)*((y*((x*(y*x))*x))*y))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) & S(x,h2,h3) => C(<h1,<<y,<h3,x>>,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:585 (id H0539, kind mask)
-/
namespace Cert_H0539

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.var 3) (.node (.node (.var 1) (.node (.var 5) (.var 0))) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.var 0))) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 1) (.free (.opq (.var 0) (.opq (.var 1) (.var 0))) (.var 0))) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 5, 10], .clashSub [1, 2, 3], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 10], .clashSub [0, 2, 3, 4, 5, 12], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 12], .clashSub [0, 2, 3, 4, 5, 14], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 3], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f y (f (f x (f y x)) x)) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0539

/-!
## H0543
Law as stored: x = (((y*z)*y)*(((y*y)*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) => C(<<h1,y>,<<<y,y>,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:589 (id H0543, kind mask)
-/
namespace Cert_H0543

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.var 3) (.var 1)) (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 2, 5], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) y) (f (f (f y y) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0543

/-!
## H0545
Law as stored: x = ((((y*y)*y)*(y*x))*x)*(y*z)
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) => C(<<<<y,y>,y>,h1>,x>,h2,x)
Provenance: runs8/sweep/clause.jsonl:591 (id H0545, kind mask)
-/
namespace Cert_H0545

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 3)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.var 1) (.var 0))) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.opq (.var 1) (.var 0))) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .nobr, .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 2, 3, 4], .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) y) (f y x)) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0545

/-!
## H0546
Law as stored: x = y*(((x*x)*x)*(y*((z*(x*z))*y)))
Program (stored text, orientation law): S(x,z,h1) & S(<z,h1>,y,h2) => C(y,<<<x,x>,x>,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:592 (id H0546, kind mask)
-/
namespace Cert_H0546

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.node (.var 2) (.var 3)), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.node (.var 0) (.var 0)) (.var 0)) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.var 0)) (.node (.var 1) (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.free (.var 0) (.var 0)) (.var 0)) (.free (.var 1) (.opq (.free (.var 2) (.opq (.var 0) (.var 2))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.var 1))))]
def I : List Ins := [.clash, .clash, .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 5], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x x) x) (f y (f (f z (f x z)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0546

/-!
## H0551
Law as stored: x = y*(x*((z*y)*((y*y)*(w*y))))
Program (stored text, orientation law): S(z,y,h1) & S(w,y,h2) => C(y,<x,<h1,<<y,y>,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:597 (id H0551, kind mask)
-/
namespace Cert_H0551

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 4) (.node (.node (.var 1) (.var 1)) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.node (.var 1) (.var 1)) (.node (.var 3) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 2) (.var 1)) (.free (.free (.var 1) (.var 1)) (.opq (.var 3) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9, 10], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5, 7, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f (f z y) (f (f y y) (f w y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0551

/-!
## H0552
Law as stored: x = (((y*y)*(x*z))*((x*y)*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(x,y,h2) => C(<<<y,y>,h1>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:598 (id H0552, kind mask)
-/
namespace Cert_H0552

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 2))) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 2))) (.free (.opq (.var 0) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .split 0 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 8], .split 0 [false], .clashSub [0, 1, 6], .clashSub [0, 2, 3, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f x z)) (f (f x y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0552

/-!
## H0555
Law as stored: x = ((y*z)*(((x*x)*(y*y))*x))*y
Program (stored text, orientation law): S(y,z,h1) => C(<h1,<<<x,x>,<y,y>>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:601 (id H0555, kind mask)
-/
namespace Cert_H0555

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.var 3) (.node (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.var 1))) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.free (.var 0) (.var 0)) (.free (.var 1) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 2, 3], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 9], .clashSub [0, 2, 3, 7, 8, 9, 11], .clashSub [0, 1], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 3, 4, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f (f x x) (f y y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0555

/-!
## H0559
Law as stored: x = ((((y*((z*x)*w))*y)*x)*y)*y
Program (stored text, orientation law): S(z,x,h1) & S(h1,w,h2) & S(y,h2,h3) => C(<<<h3,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:605 (id H0559, kind mask)
-/
namespace Cert_H0559

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 6) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 3))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.opq (.var 2) (.var 0)) (.var 3))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 3)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f (f z x) w)) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0559

/-!
## H0561
Law as stored: x = y*(((x*z)*y)*(x*(x*(y*y))))
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) => C(y,<h2,<x,<x,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:607 (id H0561, kind mask)
-/
namespace Cert_H0561

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 4) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 2)) (.var 1)) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.opq (.var 0) (.var 2)) (.var 1)) (.free (.var 0) (.free (.var 0) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 6, 7, 8], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x z) y) (f x (f x (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0561

/-!
## H0563
Law as stored: x = y*(x*(y*(y*(((z*x)*y)*y))))
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) & S(h2,y,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:609 (id H0563, kind mask)
-/
namespace Cert_H0563

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 2) (.var 0)) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.opq (.var 2) (.var 0)) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 0)) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f (f z x) y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0563

/-!
## H0567
Law as stored: x = ((y*z)*((y*(((x*y)*x)*x))*y))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<h1,<<y,<<h2,x>,x>>,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:613 (id H0567, kind mask)
-/
namespace Cert_H0567

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.var 3) (.node (.node (.var 1) (.node (.node (.var 4) (.var 0)) (.var 0))) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.var 0))) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 1) (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.var 0))) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 5, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 10], .clashSub [0, 2, 3, 4, 5, 12], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f y (f (f (f x y) x) x)) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0567

/-!
## H0568
Law as stored: x = (((((y*z)*z)*y)*(x*x))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,z,h2) => C(<<<h2,y>,<x,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:614 (id H0568, kind mask)
-/
namespace Cert_H0568

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.node (.var 0) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.var 1)) (.node (.var 0) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 2)) (.var 2)) (.var 1)) (.free (.var 0) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 2, 3, 4, 7, 8, 9], .clashSub [0, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 4, 6, 8, 9, 10], .clashSub [0, 3, 5, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 7], .clashSub [0, 1, 2, 4, 5, 6, 8], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 2, 4, 7], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 7, 8], .clashSub [0, 2, 4, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y z) z) y) (f x x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0568

/-!
## H0572
Law as stored: x = (y*y)*(x*(y*(y*((z*y)*y))))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(<y,y>,<x,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:618 (id H0572, kind mask)
-/
namespace Cert_H0572

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 1))))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 2) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 3, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f x (f y (f y (f (f z y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0572

/-!
## H0573
Law as stored: x = y*(x*(y*((z*(w*x))*((y*y)*y))))
Program (stored text, orientation law): S(w,x,h1) & S(z,h1,h2) => C(y,<x,<y,<h2,<<y,y>,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:619 (id H0573, kind mask)
-/
namespace Cert_H0573

def P : Program := [{ prem := [((.var 3), (.var 0), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 5) (.node (.node (.var 1) (.var 1)) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.node (.var 3) (.var 0))) (.node (.node (.var 1) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.opq (.var 2) (.opq (.var 3) (.var 0))) (.free (.free (.var 1) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 0)))))]
def I : List Ins := [.nobr, .nobr, .clash, .clash, .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 3, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9], .clashSub [1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 3, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f y (f (f z (f w x)) (f (f y y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0573

#print axioms Cert_H0517.model
#print axioms Cert_H0531.model
#print axioms Cert_H0536.model
#print axioms Cert_H0537.model
#print axioms Cert_H0538.model
#print axioms Cert_H0539.model
#print axioms Cert_H0543.model
#print axioms Cert_H0545.model
#print axioms Cert_H0546.model
#print axioms Cert_H0551.model
#print axioms Cert_H0552.model
#print axioms Cert_H0555.model
#print axioms Cert_H0559.model
#print axioms Cert_H0561.model
#print axioms Cert_H0563.model
#print axioms Cert_H0567.model
#print axioms Cert_H0568.model
#print axioms Cert_H0572.model
#print axioms Cert_H0573.model

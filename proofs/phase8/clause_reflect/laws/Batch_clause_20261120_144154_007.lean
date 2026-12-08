import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144154_007
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0448
Law as stored: x = ((((y*z)*y)*y)*x)*(y*y)
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,y>,y>,x>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:491 (id H0448, kind mask)
-/
namespace Cert_H0448

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 1)) (.var 0)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) y) x) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0448

/-!
## H0452
Law as stored: x = (((y*(y*z))*y)*(x*((y*x)*y)))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(y,x,h3) => C(<<h2,y>,<x,<h3,y>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:495 (id H0452, kind mask)
-/
namespace Cert_H0452

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.node (.var 4) (.var 1)) (.node (.var 0) (.node (.var 5) (.var 1)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)) (.node (.var 0) (.node (.node (.var 1) (.var 0)) (.var 1)))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1)) (.free (.var 0) (.free (.opq (.var 1) (.var 0)) (.var 1))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 7, 8, 9], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 7, 8, 9, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y z)) y) (f x (f (f y x) y))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0452

/-!
## H0454
Law as stored: x = (((y*(y*(z*x)))*y)*(x*x))*y
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<<h3,y>,<x,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:497 (id H0454, kind mask)
-/
namespace Cert_H0454

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.var 1)) (.node (.var 0) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 0)))) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 0)))) (.var 1)) (.free (.var 0) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 0))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 8, 9, 10], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 5 [false], .clashSub [0, 1, 4, 6], .clashSub [0, 2, 3, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y (f z x))) y) (f x x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0454

/-!
## H0451
Law as stored: x = y*((x*(z*(w*x)))*(y*(x*y)))
Program (stored text, orientation law): S(w,x,h1) & S(z,h1,h2) & S(x,y,h3) => C(y,<<x,h2>,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:499 (id H0451, kind mask)
-/
namespace Cert_H0451

def P : Program := [{ prem := [((.var 3), (.var 0), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 0), (.var 1), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.node (.var 1) (.var 6))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.node (.var 3) (.var 0)))) (.node (.var 1) (.node (.var 0) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 2) (.opq (.var 3) (.var 0)))) (.free (.var 1) (.opq (.var 0) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 0))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .split 5 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .clashSub [0, 1, 2, 4, 5, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f z (f w x))) (f y (f x y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0451

/-!
## H0457
Law as stored: x = y*(((x*(y*y))*y)*(y*(z*y)))
Program (stored text, orientation law): S(z,y,h1) => C(y,<<<x,<y,y>>,y>,<y,h1>>,x)
Provenance: runs8/sweep/clause.jsonl:500 (id H0457, kind mask)
-/
namespace Cert_H0457

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.var 1), (.node (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 1)) (.node (.var 1) (.var 3))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 1)) (.node (.var 1) (.node (.var 2) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.free (.var 0) (.free (.var 1) (.var 1))) (.var 1)) (.free (.var 1) (.opq (.var 2) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .clashSub [1, 2], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x (f y y)) y) (f y (f z y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0457

/-!
## H0460
Law as stored: x = y*(x*(y*((z*x)*((x*x)*y))))
Program (stored text, orientation law): S(z,x,h1) & S(<x,x>,y,h2) & S(h1,h2,h3) => C(y,<x,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:503 (id H0460, kind mask)
-/
namespace Cert_H0460

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.node (.var 0) (.var 0)), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.node (.var 0) (.var 0)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 2) (.var 0)) (.opq (.free (.var 0) (.var 0)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.node (.node (.var 0) (.var 0)) (.var 1)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .br [false, false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 6], .clash, .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 10, 11], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2, 4, 5, 7], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 12], .clashSub [0, 1, 4, 5, 6, 8, 9, 11], .clashSub [0, 1], .br [false, false], .br [false, false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 11], .clashSub [0, 1, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 3, 6, 8], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9], .split 4 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 4, 5, 6, 8, 9, 10], .clashSub [1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15], .clashSub [1, 2, 4, 5, 8, 9, 10, 12, 13, 14], .clashSub [0, 1, 7, 8, 9, 10, 11, 13], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 8, 10], .clashSub [0, 1, 2, 4, 5, 7], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 12], .clashSub [0, 1, 4, 5, 6, 8, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f z x) (f (f x x) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0460

/-!
## H0462
Law as stored: x = (y*(((y*y)*(y*z))*(x*(x*x))))*y
Program (stored text, orientation law): S(y,z,h1) => C(<y,<<<y,y>,h1>,<x,<x,x>>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:505 (id H0462, kind mask)
-/
namespace Cert_H0462

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.node (.var 0) (.node (.var 0) (.var 0))))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))) (.node (.var 0) (.node (.var 0) (.var 0))))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 2))) (.free (.var 0) (.free (.var 0) (.var 0)))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .nobr, .clashSub [0, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clash, .clashSub [0, 1, 2, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y y) (f y z)) (f x (f x x)))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0462

/-!
## H0465
Law as stored: x = ((((y*y)*(y*(y*z)))*(x*x))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<<<y,y>,h2>,<x,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:508 (id H0465, kind mask)
-/
namespace Cert_H0465

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 4)) (.node (.var 0) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.var 1) (.var 2)))) (.node (.var 0) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.opq (.var 1) (.var 2)))) (.free (.var 0) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.clash, .nobr, .nobr, .clashSub [0, 2], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 5, 6], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f y (f y z))) (f x x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0465

/-!
## H0467
Law as stored: x = y*(((x*y)*y)*(x*(y*(z*y))))
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) & S(z,y,h3) => C(y,<h2,<x,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:510 (id H0467, kind mask)
-/
namespace Cert_H0467

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 4) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.opq (.var 0) (.var 1)) (.var 1)) (.free (.var 0) (.free (.var 1) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [1, 2, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [1, 2, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 9, 10, 11], .clashSub [1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x y) y) (f x (f y (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0467

/-!
## H0469
Law as stored: x = y*(y*((z*y)*(x*(y*y))))
Program (stored text, orientation law): S(z,y,h1) => C(y,<y,<h1,<x,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:512 (id H0469, kind mask)
-/
namespace Cert_H0469

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.var 3) (.node (.var 0) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.opq (.var 2) (.var 1)) (.free (.var 0) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.nobr, .clash, .clashSub [1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f z y) (f x (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0469

/-!
## H0473
Law as stored: x = ((((y*z)*y)*y)*((x*w)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,w,h2) => C(<<<h1,y>,y>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:516 (id H0473, kind mask)
-/
namespace Cert_H0473

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 0), (.var 3), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 3)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.var 3)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 3))))]
def I : List Ins := [.br [false, false], .clash, .clash, .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 5, 6, 7], .clashSub [0, 2, 3, 7, 8, 9], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 7, 8, 9], .clashSub [0, 2, 3, 9, 10, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) y) y) (f (f x w) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0473

/-!
## H0484
Law as stored: x = y*(y*(((z*(y*y))*(x*x))*(w*y)))
Program (stored text, orientation law): S(w,y,h1) => C(y,<y,<<<z,<y,y>>,<x,x>>,h1>>,x)
Provenance: runs8/sweep/clause.jsonl:527 (id H0484, kind mask)
-/
namespace Cert_H0484

def P : Program := [{ prem := [((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.node (.var 0) (.var 0))) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.node (.var 0) (.var 0))) (.node (.var 3) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.free (.var 2) (.free (.var 1) (.var 1))) (.free (.var 0) (.var 0))) (.opq (.var 3) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.clash, .clashSub [1, 2], .clashSub [0, 1], .clashSub [1, 2], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [1, 2, 3, 5, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f y (f (f (f z (f y y)) (f x x)) (f w y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0484

/-!
## H0503
Law as stored: x = y*((x*(y*x))*((z*(y*z))*y))
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) => C(y,<<x,h1>,<<z,h2>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:546 (id H0503, kind mask)
-/
namespace Cert_H0503

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.node (.var 2) (.var 4)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.node (.var 2) (.node (.var 1) (.var 2))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.free (.free (.var 2) (.opq (.var 1) (.var 2))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 5, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y x)) (f (f z (f y z)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0503

/-!
## H0506
Law as stored: x = y*((x*((x*z)*x))*(y*y))
Program (stored text, orientation law): S(x,z,h1) & S(h1,x,h2) => C(y,<<x,h2>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:552 (id H0506, kind mask)
-/
namespace Cert_H0506

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 0) (.var 2)) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f x z) x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0506

/-!
## H0511
Law as stored: x = y*((x*((z*(y*y))*(x*(y*x))))*y)
Program (stored text, orientation law): S(y,x,h1) & S(x,h1,h2) => C(y,<<x,<<z,<y,y>>,h2>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:557 (id H0511, kind mask)
-/
namespace Cert_H0511

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 3), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.var 4))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.node (.var 0) (.node (.var 1) (.var 0))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.var 2) (.free (.var 1) (.var 1))) (.opq (.var 0) (.opq (.var 1) (.var 0))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.clash, .clashSub [1, 2], .br [false, false], .br [false, false], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [0, 1, 2, 6, 7], .br [false, true], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 6, 7], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z (f y y)) (f x (f y x)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0511

#print axioms Cert_H0448.model
#print axioms Cert_H0452.model
#print axioms Cert_H0454.model
#print axioms Cert_H0451.model
#print axioms Cert_H0457.model
#print axioms Cert_H0460.model
#print axioms Cert_H0462.model
#print axioms Cert_H0465.model
#print axioms Cert_H0467.model
#print axioms Cert_H0469.model
#print axioms Cert_H0473.model
#print axioms Cert_H0484.model
#print axioms Cert_H0503.model
#print axioms Cert_H0506.model
#print axioms Cert_H0511.model

import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144544_019
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H1481
Law as stored: x = (y*y)*(y*((x*(y*y))*(z*y)))
Program (stored text, orientation law): S(z,y,h1) => C(<y,y>,<y,<<x,<y,y>>,h1>>,x)
Provenance: runs8/sweep/clause.jsonl:1515 (id H1481, kind mask)
-/
namespace Cert_H1481

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.node (.var 1) (.var 1)), (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 3))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 2) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.free (.var 1) (.var 1))) (.opq (.var 2) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .clashSub [0, 1], .clashSub [1, 3], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f y (f (f x (f y y)) (f z y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1481

/-!
## H1489
Law as stored: x = ((((y*z)*y)*(y*(y*x)))*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) & S(y,h2,h3) => C(<<<h1,y>,h3>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1522 (id H1489, kind mask)
-/
namespace Cert_H1489

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 5)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 1) (.node (.var 1) (.var 0)))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.opq (.var 1) (.opq (.var 1) (.var 0)))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 8, 9, 10, 11], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 6, 7, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 8, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 10, 11, 12, 13], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5, 6], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 2, 4, 6, 9, 10, 11], .clashSub [0, 1, 3, 5, 6, 8, 9, 10], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6, 7, 8], .split 2 [false], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 2, 3, 5, 10, 11, 12], .clashSub [0, 1, 2, 3, 8, 9, 10], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f y (f y x))) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1489

/-!
## H1499
Law as stored: x = (y*(((y*x)*(y*z))*(x*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) => C(<y,<<h1,h2>,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1532 (id H1499, kind mask)
-/
namespace Cert_H1499

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 4)) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.var 2))) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 1) (.var 0)) (.opq (.var 1) (.var 2))) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 4, 8], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 1, 2, 3, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y x) (f y z)) (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1499

/-!
## H1502
Law as stored: x = y*(x*((y*(z*x))*((y*y)*y)))
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) => C(y,<x,<h2,<<y,y>,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:1535 (id H1502, kind mask)
-/
namespace Cert_H1502

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 4) (.node (.node (.var 1) (.var 1)) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.node (.node (.var 1) (.var 1)) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 1) (.opq (.var 2) (.var 0))) (.free (.free (.var 1) (.var 1)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .split 1 [true], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .split 1 [true], .clashSub [0, 1, 3, 5, 6, 7, 8, 10, 11], .split 2 [false], .split 1 [false], .clashSub [0, 1, 3, 8, 10, 11, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 5, 7, 8, 10, 12, 13, 14, 15, 17, 18], .clashSub [1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19], .clashSub [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 6, 7, 8], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10, 12], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 6, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f y (f z x)) (f (f y y) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1502

/-!
## H1504
Law as stored: x = y*((x*(((z*z)*w)*x))*(y*y))
Program (stored text, orientation law): S(<z,z>,w,h1) & S(h1,x,h2) => C(y,<<x,h2>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1537 (id H1504, kind mask)
-/
namespace Cert_H1504

def P : Program := [{ prem := [((.node (.var 2) (.var 2)), (.var 3), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 2)) (.var 3)) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.free (.var 2) (.var 2)) (.var 3)) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.node (.var 2) (.var 2)) (.var 3)))), (.var (.opq (.node (.node (.node (.var 2) (.var 2)) (.var 3)) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f (f z z) w) x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1504

/-!
## H1506
Law as stored: x = ((y*(((y*(x*y))*(x*x))*z))*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(y,h1,h2) => C(<<y,<<h2,<x,x>>,z>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1539 (id H1506, kind mask)
-/
namespace Cert_H1506

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.var 1) (.node (.node (.var 4) (.node (.var 0) (.var 0))) (.var 2))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 1) (.node (.var 0) (.var 1))) (.node (.var 0) (.var 0))) (.var 2))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.opq (.var 1) (.opq (.var 0) (.var 1))) (.free (.var 0) (.var 0))) (.var 2))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 3, 5, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 2, 3, 4, 5, 8, 9], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [0, 2, 3, 4, 5, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f y (f x y)) (f x x)) z)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1506

/-!
## H1509
Law as stored: x = y*((x*(x*(y*y)))*((z*(x*x))*y))
Program (stored text, orientation law): S(<z,<x,x>>,y,h1) => C(y,<<x,<x,<y,y>>>,h1>,x)
Provenance: runs8/sweep/clause.jsonl:1542 (id H1509, kind mask)
-/
namespace Cert_H1509

def P : Program := [{ prem := [((.node (.var 2) (.node (.var 0) (.var 0))), (.var 1), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 1)))) (.var 3)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 1)))) (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 0) (.free (.var 1) (.var 1)))) (.opq (.free (.var 2) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 1))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f x (f y y))) (f (f z (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1509

/-!
## H1510
Law as stored: x = ((((y*y)*(y*y))*y)*x)*(y*(y*z))
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<<<y,y>,<y,y>>,y>,x>,h2,x)
Provenance: runs8/sweep/clause.jsonl:1543 (id H1510, kind mask)
-/
namespace Cert_H1510

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 2))))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.free (.var 1) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.var 1) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4], .clashSub [0, 2, 3], .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f y y)) y) x) (f y (f y z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1510

/-!
## H1512
Law as stored: x = (y*(x*x))*((y*((z*x)*w))*y)
Program (stored text, orientation law): S(z,x,h1) & S(h1,w,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/sweep/clause.jsonl:1545 (id H1512, kind mask)
-/
namespace Cert_H1512

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 6) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 3))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.opq (.var 2) (.var 0)) (.var 3))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 3)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f y (f (f z x) w)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1512

/-!
## H1515
Law as stored: x = (((((y*z)*w)*y)*(x*x))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,w,h2) => C(<<<h2,y>,<x,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1548 (id H1515, kind mask)
-/
namespace Cert_H1515

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.node (.var 0) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 3)) (.var 1)) (.node (.var 0) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 2)) (.var 3)) (.var 1)) (.free (.var 0) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 2, 3, 4, 7, 8, 9], .clashSub [0, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 3, 5, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 7], .clashSub [0, 1, 2, 4, 5, 6, 8], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 2, 4, 7], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 7, 8], .clashSub [0, 2, 4, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f (f y z) w) y) (f x x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1515

/-!
## H1523
Law as stored: x = ((y*((((x*y)*(x*x))*z)*x))*y)*y
Program (stored text, orientation law): S(x,y,h1) => C(<<y,<<<h1,<x,x>>,z>,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1556 (id H1523, kind mask)
-/
namespace Cert_H1523

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.node (.node (.var 1) (.node (.node (.node (.var 3) (.node (.var 0) (.var 0))) (.var 2)) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.var 0))) (.var 2)) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.free (.opq (.var 0) (.var 1)) (.free (.var 0) (.var 0))) (.var 2)) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clash, .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f (f x y) (f x x)) z) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1523

/-!
## H1526
Law as stored: x = y*(x*(y*(y*((x*(x*z))*y))))
Program (stored text, orientation law): S(x,z,h1) & S(x,h1,h2) & S(h2,y,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:1559 (id H1526, kind mask)
-/
namespace Cert_H1526

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.var 0) (.var 2))) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 0) (.opq (.var 0) (.var 2))) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.node (.var 0) (.node (.var 0) (.var 2))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f x (f x z)) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1526

/-!
## H1527
Law as stored: x = (y*(((x*y)*(y*z))*((x*x)*x)))*y
Program (stored text, orientation law): S(x,y,h1) & S(y,z,h2) & S(h1,h2,h3) => C(<y,<h3,<<x,x>,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1560 (id H1527, kind mask)
-/
namespace Cert_H1527

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 5) (.node (.node (.var 0) (.var 0)) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 1) (.var 2))) (.node (.node (.var 0) (.var 0)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.opq (.var 0) (.var 1)) (.opq (.var 1) (.var 2))) (.free (.free (.var 0) (.var 0)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 5, 7], .split 0 [false], .split 1 [true], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 7, 9, 10, 11, 12], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 11, 12], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14], .clashSub [0, 1, 4, 5, 6, 7], .br [false, true], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 1, 2, 5, 9], .split 1 [false], .split 1 [false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 5, 8, 10], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 10, 12], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 11], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 11], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 13], .split 1 [false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 7, 10, 12], .clashSub [0, 2, 3, 4, 5, 7, 9, 10, 11, 12, 14], .split 0 [false], .clashSub [0, 1, 2, 4, 9, 12, 14], .clashSub [0, 1, 11, 12, 13, 14, 16], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 8, 9, 10, 11, 13], .clashSub [0, 2, 3, 4, 6, 8, 10, 11, 12, 13, 15], .br [false, false], .br [false, false], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 4, 5, 8, 9], .clashSub [0, 1, 2, 3, 10, 11], .br [false, false], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 4, 8, 9], .clashSub [0, 1, 2, 3, 10, 11], .clashSub [0, 1], .split 9 [false], .split 10 [false], .clashSub [0, 1, 2, 4, 12], .clashSub [0, 2, 3, 4, 6, 11, 14, 15], .clashSub [0, 1, 7, 8, 9, 10, 12, 14], .clashSub [0, 1, 2, 4, 5, 10, 11], .clashSub [0, 1, 2, 3, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f x y) (f y z)) (f (f x x) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1527

/-!
## H1528
Law as stored: x = (((y*((y*y)*(z*y)))*y)*x)*y
Program (stored text, orientation law): S(z,y,h1) & S(<y,y>,h1,h2) => C(<<<y,h2>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1561 (id H1528, kind mask)
-/
namespace Cert_H1528

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.node (.var 1) (.var 1)), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 4)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 1)))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.opq (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 1)))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 8], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f y y) (f z y))) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1528

/-!
## H1529
Law as stored: x = y*(x*(y*((z*x)*(y*(w*y)))))
Program (stored text, orientation law): S(z,x,h1) & S(w,y,h2) => C(y,<x,<y,<h1,<y,h2>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1562 (id H1529, kind mask)
-/
namespace Cert_H1529

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 4)), ((.var 3), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 4) (.node (.var 1) (.var 5))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.var 1) (.node (.var 3) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.opq (.var 2) (.var 0)) (.free (.var 1) (.opq (.var 3) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 5, 6, 7], .clashSub [1, 2, 4, 7, 8, 9], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 8], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 5, 6, 7], .clashSub [1, 2, 4, 7, 8, 9], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6, 8], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f y (f (f z x) (f y (f w y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1529

/-!
## H1537
Law as stored: x = y*(y*(x*((z*x)*(y*y))))
Program (stored text, orientation law): S(z,x,h1) => C(y,<y,<x,<h1,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1570 (id H1537, kind mask)
-/
namespace Cert_H1537

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 3) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.var 2) (.var 0)) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.nobr, .clash, .clashSub [1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f z x) (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1537

#print axioms Cert_H1481.model
#print axioms Cert_H1489.model
#print axioms Cert_H1499.model
#print axioms Cert_H1502.model
#print axioms Cert_H1504.model
#print axioms Cert_H1506.model
#print axioms Cert_H1509.model
#print axioms Cert_H1510.model
#print axioms Cert_H1512.model
#print axioms Cert_H1515.model
#print axioms Cert_H1523.model
#print axioms Cert_H1526.model
#print axioms Cert_H1527.model
#print axioms Cert_H1528.model
#print axioms Cert_H1529.model
#print axioms Cert_H1537.model

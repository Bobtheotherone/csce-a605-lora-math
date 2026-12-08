import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144600_020
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H1539
Law as stored: x = ((y*(((x*y)*x)*z))*(y*x))*y
Program (stored text, orientation law): S(x,y,h1) & S(y,x,h2) => C(<<y,<<h1,x>,z>>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:1572 (id H1539, kind mask)
-/
namespace Cert_H1539

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.var 1) (.node (.node (.var 3) (.var 0)) (.var 2))) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.var 2))) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.var 2))) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clash, .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3, 5, 6], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f x y) x) z)) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1539

/-!
## H1545
Law as stored: x = ((((y*y)*(x*z))*(x*x))*y)*y
Program (stored text, orientation law): S(x,z,h1) => C(<<<<y,y>,h1>,<x,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1578 (id H1545, kind mask)
-/
namespace Cert_H1545

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.node (.var 0) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 2))) (.node (.var 0) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 2))) (.free (.var 0) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .nobr, .clashSub [0, 2], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 5], .clashSub [0, 3, 6, 7], .clashSub [0, 1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f x z)) (f x x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1545

/-!
## H1553
Law as stored: x = y*((y*(y*x))*(y*(x*(z*(y*y)))))
Program (stored text, orientation law): S(y,x,h1) & S(y,h1,h2) => C(y,<h2,<y,<x,<z,<y,y>>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1585 (id H1553, kind mask)
-/
namespace Cert_H1553

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.var 1), (.node (.var 4) (.node (.var 1) (.node (.var 0) (.node (.var 2) (.node (.var 1) (.var 1)))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 1) (.node (.var 1) (.var 0))) (.node (.var 1) (.node (.var 0) (.node (.var 2) (.node (.var 1) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 0))) (.free (.var 1) (.free (.var 0) (.free (.var 2) (.free (.var 1) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .br [false, false], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 8, 9], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f y (f y x)) (f y (f x (f z (f y y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1553

/-!
## H1560
Law as stored: x = (((((y*z)*y)*z)*(x*x))*z)*z
Program (stored text, orientation law): S(y,z,h1) => C(<<<<h1,y>,z>,<x,x>>,z>,z,x)
Provenance: runs8/sweep/clause.jsonl:1592 (id H1560, kind mask)
-/
namespace Cert_H1560

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 3) (.var 1)) (.var 2)) (.node (.var 0) (.var 0))) (.var 2)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 2)) (.node (.var 0) (.var 0))) (.var 2)) (.var 2))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 2)) (.free (.var 0) (.var 0))) (.var 2))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 2, 3], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 2, 3, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 3, 5, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y z) y) z) (f x x)) z) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1560

/-!
## H1561
Law as stored: x = y*(x*(y*(((x*z)*(y*x))*y)))
Program (stored text, orientation law): S(x,z,h1) & S(y,x,h2) & S(h1,h2,h3) & S(h3,y,h4) => C(y,<x,<y,h4>>,x)
Provenance: runs8/sweep/clause.jsonl:1593 (id H1561, kind mask)
-/
namespace Cert_H1561

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 6))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 0))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.opq (.var 0) (.var 2)) (.opq (.var 1) (.var 0))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4], .br [false, true], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 8, 9], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f (f x z) (f y x)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1561

/-!
## H1565
Law as stored: x = y*(y*((x*(z*x))*(y*(w*y))))
Program (stored text, orientation law): S(z,x,h1) & S(w,y,h2) => C(y,<y,<<x,h1>,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:1597 (id H1565, kind mask)
-/
namespace Cert_H1565

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 4)), ((.var 3), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.node (.var 3) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.var 1) (.opq (.var 3) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 4, 5, 8, 9], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 4, 5, 8, 9, 11], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 6, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f y (f (f x (f z x)) (f y (f w y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1565

/-!
## H1569
Law as stored: x = (y*y)*((x*((x*x)*(z*z)))*(x*z))
Program (stored text, orientation law): S(x,z,h1) => C(<y,y>,<<x,<<x,x>,<z,z>>>,h1>,x)
Provenance: runs8/sweep/clause.jsonl:1600 (id H1569, kind mask)
-/
namespace Cert_H1569

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.node (.node (.var 0) (.var 0)) (.node (.var 2) (.var 2)))) (.var 3)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 0) (.var 0)) (.node (.var 2) (.var 2)))) (.node (.var 0) (.var 2))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.var 0) (.var 0)) (.free (.var 2) (.var 2)))) (.opq (.var 0) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 4], .nobr, .clashSub [0, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f (f x x) (f z z))) (f x z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1569

/-!
## H1573
Law as stored: x = ((((y*z)*y)*y)*((x*z)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) => C(<<<h1,y>,y>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1604 (id H1573, kind mask)
-/
namespace Cert_H1573

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 1)) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clash, .br [false, false], .clashSub [0, 1, 2], .clash, .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) y) (f (f x z) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1573

/-!
## H1577
Law as stored: x = (((y*(x*z))*((x*x)*y))*x)*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) => C(<<h2,<<x,x>,y>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1608 (id H1577, kind mask)
-/
namespace Cert_H1577

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.var 4) (.node (.node (.var 0) (.var 0)) (.var 1))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.node (.var 0) (.var 0)) (.var 1))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.free (.free (.var 0) (.var 0)) (.var 1))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f x z)) (f (f x x) y)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1577

/-!
## H1579
Law as stored: x = ((((y*y)*(y*(z*y)))*(x*x))*y)*y
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<<<<y,y>,h2>,<x,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1610 (id H1579, kind mask)
-/
namespace Cert_H1579

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 4)) (.node (.var 0) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.var 2) (.var 1)))) (.node (.var 0) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.opq (.var 2) (.var 1)))) (.free (.var 0) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [0, 4], .clashSub [0, 1], .clashSub [0, 3, 4, 6], .clashSub [0, 2, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 6], .clashSub [0, 1], .clashSub [0, 3, 4, 8], .clashSub [0, 1, 2, 4, 9], .clashSub [0, 8], .clashSub [0, 1], .clashSub [0, 3, 5, 10], .clashSub [0, 2, 4, 6, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f y (f z y))) (f x x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1579

/-!
## H1584
Law as stored: x = (((y*(y*(y*z)))*y)*(x*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<<h3,y>,<x,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1615 (id H1584, kind mask)
-/
namespace Cert_H1584

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.var 1)) (.node (.var 0) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.node (.var 1) (.var 2)))) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 1) (.var 2)))) (.var 1)) (.free (.var 0) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 1) (.var 2))))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 2, 3, 4], .clashSub [0, 1], .clash, .clashSub [1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 5 [false], .clashSub [0, 1, 4, 6], .clashSub [0, 2, 3, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y (f y z))) y) (f x x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1584

/-!
## H1585
Law as stored: x = (((((y*z)*y)*z)*z)*((x*z)*x))*z
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) => C(<<<<h1,y>,z>,z>,<h2,x>>,z,x)
Provenance: runs8/sweep/clause.jsonl:1616 (id H1585, kind mask)
-/
namespace Cert_H1585

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.node (.node (.node (.var 3) (.var 1)) (.var 2)) (.var 2)) (.node (.var 4) (.var 0))), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 2)) (.var 2)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 2))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 2)) (.var 2)) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 6, 7, 8, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y z) y) z) z) (f (f x z) x)) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1585

/-!
## H1586
Law as stored: x = ((((y*z)*y)*y)*((x*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<<<h1,y>,y>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1617 (id H1586, kind mask)
-/
namespace Cert_H1586

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 1)) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) y) (f (f x y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1586

/-!
## H1596
Law as stored: x = (((y*(y*z))*((y*y)*x))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<h2,<<y,y>,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1627 (id H1596, kind mask)
-/
namespace Cert_H1596

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.var 4) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.free (.var 1) (.var 1)) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y z)) (f (f y y) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1596

/-!
## H1601
Law as stored: x = (y*((y*((y*y)*(y*(z*y))))*x))*y
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<y,<<y,<<y,y>,h2>>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1632 (id H1601, kind mask)
-/
namespace Cert_H1601

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 4))) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.var 2) (.var 1))))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 1) (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.opq (.var 2) (.var 1))))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.clash, .nobr, .nobr, .clashSub [0, 2], .clash, .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f (f y y) (f y (f z y)))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1601

/-!
## H1608
Law as stored: x = ((((y*(y*z))*y)*((x*x)*w))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<<h2,y>,<<x,x>,w>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1639 (id H1608, kind mask)
-/
namespace Cert_H1608

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1)) (.free (.free (.var 0) (.var 0)) (.var 3))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 2, 3], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 1, 2, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f y z)) y) (f (f x x) w)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1608

/-!
## H1619
Law as stored: x = (((y*y)*(y*z))*((x*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<<<y,y>,h1>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1649 (id H1619, kind mask)
-/
namespace Cert_H1619

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 2))) (.free (.opq (.var 0) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f y z)) (f (f x y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1619

/-!
## H1622
Law as stored: x = (((y*(y*x))*y)*((x*z)*x))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,h1,h2) & S(x,z,h3) => C(<<h2,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1652 (id H1622, kind mask)
-/
namespace Cert_H1622

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 2), (.var 5))], head := ((.node (.node (.var 4) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 0))) (.var 1)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 0))) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 4, 8, 9, 10, 11], .clashSub [0, 1, 3, 7, 8, 9, 10], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 2, 4, 10, 11, 12, 13], .clashSub [0, 1, 3, 9, 10, 11, 12], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7, 8, 9, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y x)) y) (f (f x z) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1622

#print axioms Cert_H1539.model
#print axioms Cert_H1545.model
#print axioms Cert_H1553.model
#print axioms Cert_H1560.model
#print axioms Cert_H1561.model
#print axioms Cert_H1565.model
#print axioms Cert_H1569.model
#print axioms Cert_H1573.model
#print axioms Cert_H1577.model
#print axioms Cert_H1579.model
#print axioms Cert_H1584.model
#print axioms Cert_H1585.model
#print axioms Cert_H1586.model
#print axioms Cert_H1596.model
#print axioms Cert_H1601.model
#print axioms Cert_H1608.model
#print axioms Cert_H1619.model
#print axioms Cert_H1622.model

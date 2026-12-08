import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144246_009
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0578
Law as stored: x = ((((y*y)*y)*y)*((x*z)*x))*(y*y)
Program (stored text, orientation law): S(x,z,h1) => C(<<<<y,y>,y>,y>,<h1,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:624 (id H0578, kind mask)
-/
namespace Cert_H0578

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 1)) (.node (.var 3) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .clash, .clashSub [0, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) y) y) (f (f x z) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0578

/-!
## H0579
Law as stored: x = (y*y)*(x*((x*z)*(z*z)))
Program (stored text, orientation law): S(x,z,h1) => C(<y,y>,<x,<h1,<z,z>>>,x)
Provenance: runs8/sweep/clause.jsonl:625 (id H0579, kind mask)
-/
namespace Cert_H0579

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.var 1) (.var 1)), (.node (.var 0) (.node (.var 3) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 0) (.var 2)) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.split 0 [false], .clash, .clash, .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 7], .clashSub [0, 1, 2, 4, 5, 6, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f x (f (f x z) (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0579

/-!
## H0580
Law as stored: x = ((((y*((x*z)*w))*y)*x)*y)*y
Program (stored text, orientation law): S(x,z,h1) & S(h1,w,h2) & S(y,h2,h3) => C(<<<h3,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:626 (id H0580, kind mask)
-/
namespace Cert_H0580

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 6) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 3))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.opq (.var 0) (.var 2)) (.var 3))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 3)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f (f x z) w)) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0580

/-!
## H0588
Law as stored: x = y*(y*(((x*y)*(z*(x*x)))*y))
Program (stored text, orientation law): S(x,y,h1) => C(y,<y,<<h1,<z,<x,x>>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:634 (id H0588, kind mask)
-/
namespace Cert_H0588

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 3) (.node (.var 2) (.node (.var 0) (.var 0)))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.var 0) (.var 0)))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.var 0) (.var 1)) (.free (.var 2) (.free (.var 0) (.var 0)))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clash, .clashSub [0, 1, 2, 5], .clashSub [1, 2, 3, 6], .clashSub [0, 1], .clashSub [1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f x y) (f z (f x x))) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0588

/-!
## H0589
Law as stored: x = ((y*y)*((x*((z*w)*z))*x))*y
Program (stored text, orientation law): S(z,w,h1) & S(x,<h1,z>,h2) => C(<<y,y>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:635 (id H0589, kind mask)
-/
namespace Cert_H0589

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.node (.var 4) (.var 2)), (.var 5))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 2) (.var 3)) (.var 2))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.free (.opq (.var 2) (.var 3)) (.var 2))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.node (.var 2) (.var 3)) (.var 2)))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 7], .clashSub [0, 2, 3, 9], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y y) (f (f x (f (f z w) z)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0589

/-!
## H0593
Law as stored: x = (y*y)*(x*(y*((z*y)*y)))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(<y,y>,<x,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:639 (id H0593, kind mask)
-/
namespace Cert_H0593

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 0) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 2) (.var 1)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 11], .clashSub [1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 5, 6, 7, 8, 10], .clashSub [1, 2, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f x (f y (f (f z y) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0593

/-!
## H0597
Law as stored: x = (((y*(y*z))*y)*((y*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<h2,y>,<<y,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:643 (id H0597, kind mask)
-/
namespace Cert_H0597

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.var 4) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1)) (.free (.free (.var 1) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 2, 3, 5], .clashSub [0, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 2, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 2, 8], .clashSub [0, 4, 5, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y z)) y) (f (f y y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0597

/-!
## H0602
Law as stored: x = (((y*y)*y)*((x*z)*(x*x)))*(y*y)
Program (stored text, orientation law): S(x,z,h1) => C(<<<y,y>,y>,<h1,<x,x>>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:648 (id H0602, kind mask)
-/
namespace Cert_H0602

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.var 3) (.node (.var 0) (.var 0)))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 0)))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.free (.var 0) (.var 0))))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .clash, .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 5, 6], .clashSub [0, 1], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) (f (f x z) (f x x))) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0602

/-!
## H0614
Law as stored: x = y*((x*(((z*(w*y))*y)*(y*y)))*y)
Program (stored text, orientation law): S(w,y,h1) & S(z,h1,h2) & S(h2,y,h3) => C(y,<<x,<h3,<y,y>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:660 (id H0614, kind mask)
-/
namespace Cert_H0614

def P : Program := [{ prem := [((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 6) (.node (.var 1) (.var 1)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.node (.var 3) (.var 1))) (.var 1)) (.node (.var 1) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.opq (.var 2) (.opq (.var 3) (.var 1))) (.var 1)) (.free (.var 1) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 1))))), (.var (.opq (.node (.node (.var 2) (.node (.var 3) (.var 1))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4], .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 9, 11], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f (f z (f w y)) y) (f y y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0614

/-!
## H0618
Law as stored: x = (((y*y)*z)*(((x*y)*x)*(y*x)))*y
Program (stored text, orientation law): S(x,y,h1) & S(y,x,h2) => C(<<<y,y>,z>,<<h1,x>,h2>>,y,x)
Provenance: runs8/sweep/clause.jsonl:664 (id H0618, kind mask)
-/
namespace Cert_H0618

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.var 3) (.var 0)) (.var 4))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.node (.var 1) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.opq (.var 1) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 6, 7], .clashSub [0, 1, 3, 8, 9], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 6, 7, 8, 9], .clashSub [1, 2, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) z) (f (f (f x y) x) (f y x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0618

/-!
## H0624
Law as stored: x = y*((x*(((z*y)*(x*y))*y))*y)
Program (stored text, orientation law): S(z,y,h1) & S(x,y,h2) & S(<h1,h2>,y,h3) => C(y,<<x,h3>,y>,x)
Provenance: runs8/sweep/clause.jsonl:670 (id H0624, kind mask)
-/
namespace Cert_H0624

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.node (.var 3) (.var 4)), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 1))) (.var 1))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.free (.opq (.var 2) (.var 1)) (.opq (.var 0) (.var 1))) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 1))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .br [false, true], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 8], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .br [false, true], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [1, 2, 3, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .br [false, true], .split 2 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5, 7], .br [false, false], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9, 11], .clashSub [0, 1, 2, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z y) (f x y)) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0624

/-!
## H0635
Law as stored: x = ((((y*z)*(y*z))*((x*z)*x))*z)*z
Program (stored text, orientation law): S(y,z,h1) & S(y,z,h2) & S(x,z,h3) => C(<<<h1,h2>,<h3,x>>,z>,z,x)
Provenance: runs8/sweep/clause.jsonl:681 (id H0635, kind mask)
-/
namespace Cert_H0635

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 0), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 3) (.var 4)) (.node (.var 5) (.var 0))) (.var 2)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 2))) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 2)) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.opq (.var 1) (.var 2))) (.free (.opq (.var 0) (.var 2)) (.var 0))) (.var 2))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 5], .clashSub [0, 1, 3, 7], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3], .br [true, false], .clashSub [0, 1, 2], .clashSub [0, 1], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 5], .clashSub [0, 1, 3, 7], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 7], .clashSub [0, 1, 3, 9], .clashSub [0, 1, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f y z)) (f (f x z) x)) z) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0635

/-!
## H0636
Law as stored: x = ((((y*z)*y)*((y*y)*x))*y)*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,y>,<<y,y>,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:682 (id H0636, kind mask)
-/
namespace Cert_H0636

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.free (.var 1) (.var 1)) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 2, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f (f y y) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0636

/-!
## H0637
Law as stored: x = y*(x*(y*((z*x)*((y*y)*y))))
Program (stored text, orientation law): S(z,x,h1) => C(y,<x,<y,<h1,<<y,y>,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:683 (id H0637, kind mask)
-/
namespace Cert_H0637

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 3) (.node (.node (.var 1) (.var 1)) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.node (.var 1) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.opq (.var 2) (.var 0)) (.free (.free (.var 1) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f z x) (f (f y y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0637

/-!
## H0639
Law as stored: x = (y*(x*x))*((((y*z)*y)*(z*w))*y)
Program (stored text, orientation law): S(y,z,h1) & S(z,w,h2) => C(<y,<x,x>>,<<<h1,y>,h2>,y>,x)
Provenance: runs8/sweep/clause.jsonl:685 (id H0639, kind mask)
-/
namespace Cert_H0639

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 2), (.var 3), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.node (.node (.var 4) (.var 1)) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 2) (.var 3))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.opq (.var 2) (.var 3))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 3))))]
def I : List Ins := [.clash, .clashSub [1, 2], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 8], .clashSub [0, 2, 3, 5, 6, 10], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f (f (f y z) y) (f z w)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0639

/-!
## H0645
Law as stored: x = ((((y*(x*(z*x)))*y)*y)*x)*y
Program (stored text, orientation law): S(z,x,h1) & S(x,h1,h2) & S(y,h2,h3) => C(<<<h3,y>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:691 (id H0645, kind mask)
-/
namespace Cert_H0645

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 0)))) (.var 1)) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 0) (.opq (.var 2) (.var 0)))) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 0))))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f x (f z x))) y) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0645

/-!
## H0656
Law as stored: x = ((((y*(z*y))*y)*(x*x))*y)*y
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<<<h2,y>,<x,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:702 (id H0656, kind mask)
-/
namespace Cert_H0656

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.node (.var 0) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.node (.var 0) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.var 1)) (.free (.var 0) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 2, 3], .clashSub [0, 1], .clashSub [0, 3, 4], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 3, 4], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 3, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 3, 4, 5], .clashSub [0, 2, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z y)) y) (f x x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0656

#print axioms Cert_H0578.model
#print axioms Cert_H0579.model
#print axioms Cert_H0580.model
#print axioms Cert_H0588.model
#print axioms Cert_H0589.model
#print axioms Cert_H0593.model
#print axioms Cert_H0597.model
#print axioms Cert_H0602.model
#print axioms Cert_H0614.model
#print axioms Cert_H0618.model
#print axioms Cert_H0624.model
#print axioms Cert_H0635.model
#print axioms Cert_H0636.model
#print axioms Cert_H0637.model
#print axioms Cert_H0639.model
#print axioms Cert_H0645.model
#print axioms Cert_H0656.model

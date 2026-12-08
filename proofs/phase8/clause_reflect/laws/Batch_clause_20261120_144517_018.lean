import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144517_018
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H1399
Law as stored: x = (((y*(x*z))*((y*x)*y))*x)*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(y,x,h3) => C(<<h2,<h3,y>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1434 (id H1399, kind mask)
-/
namespace Cert_H1399

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.node (.var 4) (.node (.var 5) (.var 1))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.free (.opq (.var 1) (.var 0)) (.var 1))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 8, 9, 10], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3, 5, 6, 8, 9], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 7, 8, 9], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3, 5, 6, 8, 9], .clashSub [1, 2, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f x z)) (f (f y x) y)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1399

/-!
## H1403
Law as stored: x = (y*(z*z))*(x*(z*(z*(w*(x*z)))))
Program (stored text, orientation law): S(x,z,h1) & S(w,h1,h2) => C(<y,<z,z>>,<x,<z,<z,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:1438 (id H1403, kind mask)
-/
namespace Cert_H1403

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 2) (.var 2))), (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 2))) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.node (.var 3) (.node (.var 0) (.var 2)))))))
def m0 : MTm := (.free (.var 1) (.free (.var 2) (.var 2)))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.var 2) (.opq (.var 3) (.opq (.var 0) (.var 2))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 3) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.clash, .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 4, 5], .br [false, false], .br [false, false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 10, 11], .clashSub [0, 4, 5, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 4, 5, 6, 7, 8, 9], .split 0 [false], .split 0 [true], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [1, 2, 3, 5, 7, 8, 9, 10], .clashSub [0, 1, 4, 6, 7, 8, 9], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 4, 5, 6], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 4, 5], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 1, 4, 5, 6], .br [false, false], .clashSub [0, 5], .clashSub [0, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 7], .clashSub [0, 8], .clashSub [1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f z z)) (f x (f z (f z (f w (f x z))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1403

/-!
## H1407
Law as stored: x = y*((x*x)*(y*(y*(z*((x*x)*y)))))
Program (stored text, orientation law): S(<x,x>,y,h1) & S(z,h1,h2) => C(y,<<x,x>,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:1442 (id H1407, kind mask)
-/
namespace Cert_H1407

def P : Program := [{ prem := [((.node (.var 0) (.var 0)), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.var 1) (.node (.var 2) (.node (.node (.var 0) (.var 0)) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.var 1) (.free (.var 1) (.opq (.var 2) (.opq (.free (.var 0) (.var 0)) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.node (.var 0) (.var 0)) (.var 1)))))]
def I : List Ins := [.clash, .clashSub [0, 1], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [1, 3, 5, 6, 7, 8, 10], .clashSub [1, 4, 5, 6, 7, 9], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 3, 5, 6, 7], .clashSub [1, 4, 5, 6], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [1, 2, 5, 6], .clashSub [1, 2, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 6], .clashSub [1, 2, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 8], .clashSub [1, 2, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x x) (f y (f y (f z (f (f x x) y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1407

/-!
## H1410
Law as stored: x = ((((y*((z*z)*w))*y)*x)*y)*y
Program (stored text, orientation law): S(y,<<z,z>,w>,h1) => C(<<<h1,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1445 (id H1410, kind mask)
-/
namespace Cert_H1410

def P : Program := [{ prem := [((.var 1), (.node (.node (.var 2) (.var 2)) (.var 3)), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.node (.var 2) (.var 2)) (.var 3))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.free (.free (.var 2) (.var 2)) (.var 3))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 2)) (.var 3)))))]
def I : List Ins := [.clash, .clashSub [0, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f (f z z) w)) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1410

/-!
## H1417
Law as stored: x = y*(x*(y*(y*((z*w)*(x*y)))))
Program (stored text, orientation law): S(z,w,h1) & S(x,y,h2) & S(h1,h2,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:1452 (id H1417, kind mask)
-/
namespace Cert_H1417

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5)), ((.var 4), (.var 5), (.var 6))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 6)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.node (.var 0) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 2) (.var 3)) (.opq (.var 0) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [true], .clashSub [0, 1, 3, 4, 5, 6], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [1, 2, 3, 5, 7, 8, 9, 10], .clashSub [0, 1, 4, 6, 7, 8, 9], .clashSub [0, 1, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 4, 5, 6], .split 4 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 4 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 4, 6, 7, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [true], .clashSub [0, 1, 3, 4, 5, 6], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [1, 2, 3, 5, 7, 8, 9, 10], .clashSub [0, 1, 4, 6, 7, 8, 9], .clashSub [0, 1, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 4, 5, 6], .split 4 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 4 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f y (f y (f (f z w) (f x y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1417

/-!
## H1419
Law as stored: x = (y*(((y*(x*x))*(y*(y*z)))*x))*y
Program (stored text, orientation law): S(y,<x,x>,h1) & S(y,z,h2) & S(y,h2,h3) => C(<y,<<h1,h3>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1454 (id H1419, kind mask)
-/
namespace Cert_H1419

def P : Program := [{ prem := [((.var 1), (.node (.var 0) (.var 0)), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 5)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.var 1) (.node (.var 1) (.var 2)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 1) (.free (.var 0) (.var 0))) (.opq (.var 1) (.opq (.var 1) (.var 2)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0))))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 3, 10], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 9, 10, 11], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 11, 12, 13], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y (f x x)) (f y (f y z))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1419

/-!
## H1421
Law as stored: x = ((y*((x*z)*((y*y)*x)))*x)*y
Program (stored text, orientation law): S(x,z,h1) => C(<<y,<h1,<<y,y>,x>>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1456 (id H1421, kind mask)
-/
namespace Cert_H1421

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.var 1) (.node (.var 3) (.node (.node (.var 1) (.var 1)) (.var 0)))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.node (.node (.var 1) (.var 1)) (.var 0)))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.opq (.var 0) (.var 2)) (.free (.free (.var 1) (.var 1)) (.var 0)))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f x z) (f (f y y) x))) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1421

/-!
## H1436
Law as stored: x = y*(((x*x)*x)*(y*(y*(z*(x*y)))))
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) => C(y,<<<x,x>,x>,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:1470 (id H1436, kind mask)
-/
namespace Cert_H1436

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.node (.node (.var 0) (.var 0)) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.var 0)) (.node (.var 1) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.free (.var 0) (.var 0)) (.var 0)) (.free (.var 1) (.free (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.clash, .clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [1, 3, 4, 5, 6], .clashSub [1, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 3, 5, 6, 7], .clashSub [1, 4, 5, 6], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [1, 2, 5, 6], .clashSub [1, 2, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 6], .clashSub [1, 2, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 8], .clashSub [1, 2, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x x) x) (f y (f y (f z (f x y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1436

/-!
## H1437
Law as stored: x = (((y*y)*z)*((x*(y*y))*x))*(y*y)
Program (stored text, orientation law): S(<y,y>,z,h1) & S(x,<y,y>,h2) => C(<h1,<h2,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:1471 (id H1437, kind mask)
-/
namespace Cert_H1437

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 2), (.var 3)), ((.var 0), (.node (.var 1) (.var 1)), (.var 4))], head := ((.node (.var 3) (.node (.var 4) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.opq (.free (.var 1) (.var 1)) (.var 2)) (.free (.opq (.var 0) (.free (.var 1) (.var 1))) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 1)))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [0, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) z) (f (f x (f y y)) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1437

/-!
## H1440
Law as stored: x = (((y*y)*(((z*x)*(z*y))*y))*x)*y
Program (stored text, orientation law): S(z,x,h1) & S(z,y,h2) & S(<h1,h2>,y,h3) => C(<<<y,y>,h3>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1474 (id H1440, kind mask)
-/
namespace Cert_H1440

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.node (.var 3) (.var 4)), (.var 1), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 5)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 2) (.var 0)) (.node (.var 2) (.var 1))) (.var 1))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.free (.opq (.var 2) (.var 0)) (.opq (.var 2) (.var 1))) (.var 1))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 0)) (.node (.var 2) (.var 1))) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 12], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 14], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7, 12], .clashSub [0, 2, 3, 4, 5, 7, 9, 10, 14], .clashSub [0, 1, 3, 4, 6, 8, 9, 13], .clashSub [0, 1, 2, 3, 5, 6, 8], .split 5 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 10], .split 4 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 13], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14], .br [false, true], .clashSub [0, 1, 2, 8], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 14], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 16], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7, 14], .clashSub [0, 2, 3, 4, 5, 7, 9, 10, 16], .clashSub [0, 1, 3, 4, 6, 8, 9, 15], .clashSub [1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 8], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 14], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 16], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7, 14], .clashSub [0, 2, 3, 4, 5, 7, 9, 10, 16], .clashSub [0, 1, 3, 4, 6, 8, 9, 15], .clashSub [0, 1, 2, 3, 5, 6, 10], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 9, 13], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 16], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 18], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7, 16], .clashSub [0, 2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 18], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 12, 13, 17], .clashSub [0, 1, 2, 3, 5, 6], .br [false, true], .clashSub [0, 1, 2, 10], .clashSub [0, 1, 2, 6, 7, 9, 10, 11], .split 0 [false], .split 1 [true], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 7, 9, 10, 11, 13, 14], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10, 12, 13, 14, 16, 17], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 11, 13, 15, 16, 17, 19, 20], .clashSub [0, 1, 3, 4, 9, 10, 13], .clashSub [0, 1, 3, 4, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 8, 9, 10, 12, 13], .clashSub [0, 2, 3, 4, 5, 8, 10, 11, 12, 14, 15], .clashSub [0, 1, 3, 4, 7, 9, 10, 11, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f (f (f z x) (f z y)) y)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1440

/-!
## H1444
Law as stored: x = ((((y*z)*y)*((y*y)*(x*y)))*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<<<h1,y>,<<y,y>,h2>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1478 (id H1444, kind mask)
-/
namespace Cert_H1444

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 4))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 1)))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 1)))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 7, 8], .clashSub [0, 2, 3, 5, 9, 10], .split 1 [false], .clashSub [0, 1, 6], .clashSub [0, 2, 3, 8], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 1, 2, 5, 6, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 3, 5, 6, 8, 9, 10, 11], .split 1 [false], .clashSub [0, 1, 6], .clashSub [0, 2, 3, 8], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [0, 1, 2, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f (f y y) (f x y))) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1444

/-!
## H1446
Law as stored: x = ((y*((x*z)*y))*((y*y)*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) & S(y,h2,h3) => C(<h3,<<y,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1480 (id H1446, kind mask)
-/
namespace Cert_H1446

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 5) (.node (.node (.var 1) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 1))) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.opq (.var 0) (.var 2)) (.var 1))) (.free (.free (.var 1) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 2 [true], .clashSub [0, 1, 2, 3, 4, 5], .split 7 [false], .split 2 [false], .clashSub [0, 1, 2, 6, 7, 8, 11, 12, 13], .clashSub [0, 2, 3, 4, 8, 9, 10, 13, 14, 15], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 12, 13, 14], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .br [false, true], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [0, 1, 2, 4, 5, 6, 8, 9], .clashSub [0, 1], .clashSub [0, 1, 2, 7, 8, 9, 10], .clashSub [0, 1, 2, 4, 5, 8, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f x z) y)) (f (f y y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1446

/-!
## H1448
Law as stored: x = (((y*(x*z))*x)*y)*((y*y)*y)
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) => C(<<h2,x>,y>,<<y,y>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1482 (id H1448, kind mask)
-/
namespace Cert_H1448

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.var 4) (.var 0)) (.var 1)), (.node (.node (.var 1) (.var 1)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.var 0)) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 1)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.var 0)) (.var 1))
def m1 : MTm := (.free (.free (.var 1) (.var 1)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2], .clashSub [1, 4, 5], .clashSub [0, 1, 2, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2], .br [false, false], .split 3 [false], .clashSub [0, 2, 5], .clashSub [0, 2, 4, 7], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2], .split 5 [false], .clashSub [0, 2, 7], .clashSub [0, 2, 4, 9], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f x z)) x) y) (f (f y y) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1448

/-!
## H1449
Law as stored: x = (y*(((y*x)*(y*z))*((x*x)*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) => C(<y,<<h1,h2>,<<x,x>,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1483 (id H1449, kind mask)
-/
namespace Cert_H1449

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 4)) (.node (.node (.var 0) (.var 0)) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.var 2))) (.node (.node (.var 0) (.var 0)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 1) (.var 0)) (.opq (.var 1) (.var 2))) (.free (.free (.var 0) (.var 0)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 5, 7], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11], .clashSub [0, 1, 2, 5, 9], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 5, 7, 8, 10, 11], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], .clashSub [0, 1, 2, 3, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y x) (f y z)) (f (f x x) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1449

/-!
## H1454
Law as stored: x = ((((y*z)*y)*y)*(x*x))*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,y>,y>,<x,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1488 (id H1454, kind mask)
-/
namespace Cert_H1454

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 1)) (.node (.var 0) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.free (.var 0) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clash, .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 4], .clashSub [0, 1], .clashSub [0, 3, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) y) (f x x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1454

/-!
## H1455
Law as stored: x = ((((y*z)*((y*(y*x))*y))*y)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) & S(y,h2,h3) => C(<<<h1,<h3,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1489 (id H1455, kind mask)
-/
namespace Cert_H1455

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 3) (.node (.var 5) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.node (.var 1) (.var 0))) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 1) (.opq (.var 1) (.var 0))) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 8], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 10], .clashSub [0, 1, 2, 3, 4, 9, 10], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 3, 4, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 10, 11], .clashSub [0, 2, 3, 4, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f (f y (f y x)) y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1455

/-!
## H1465
Law as stored: x = (y*z)*((x*x)*((x*z)*((z*z)*z)))
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) => C(h1,<<x,x>,<h2,<<z,z>,z>>>,x)
Provenance: runs8/sweep/clause.jsonl:1499 (id H1465, kind mask)
-/
namespace Cert_H1465

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 3), (.node (.node (.var 0) (.var 0)) (.node (.var 4) (.node (.node (.var 2) (.var 2)) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 0)) (.node (.node (.var 0) (.var 2)) (.node (.node (.var 2) (.var 2)) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.opq (.var 0) (.var 2)) (.free (.free (.var 2) (.var 2)) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.nobr, .split 0 [false], .clash, .clashSub [1, 2, 3, 4], .nobr, .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3, 4, 7, 8, 9], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f (f x x) (f (f x z) (f (f z z) z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1465

/-!
## H1472
Law as stored: x = (((y*(y*(z*x)))*(x*x))*y)*(y*y)
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<<h3,<x,x>>,y>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:1506 (id H1472, kind mask)
-/
namespace Cert_H1472

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.node (.var 0) (.var 0))) (.var 1)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 0)))) (.node (.var 0) (.var 0))) (.var 1)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 0)))) (.free (.var 0) (.var 0))) (.var 1))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 0))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clash, .clash, .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 2 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [0, 2, 3, 6, 7, 8], .clashSub [0, 1, 2, 3, 6, 7, 8], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 6, 7, 8, 9, 10], .clashSub [1, 5, 6, 7, 8], .clashSub [1, 6, 7, 8, 9], .br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 1, 7], .clashSub [0, 2, 3, 9], .split 2 [false], .clashSub [0, 1, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 7, 8, 13], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 4, 5, 7], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .split 2 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .split 2 [false], .split 1 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 13], .clashSub [0, 2, 3, 4, 5, 6, 9, 11], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 9, 10, 11, 13, 17], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 9, 10, 11, 12, 13, 15, 19], .clashSub [0, 2, 3, 4, 6, 11, 12, 15, 16, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9, 10, 11, 12, 13, 15, 19], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 11, 12, 13, 14, 15, 17, 21], .clashSub [0, 1, 3, 5, 14, 17, 19], .clashSub [0, 2, 3, 4, 7, 8, 9], .clashSub [0, 2, 3, 6, 7, 8], .split 5 [false], .clashSub [0, 2, 7], .clashSub [0, 2, 4, 9], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 6, 7, 8, 9, 10], .clashSub [1, 5, 6, 7, 8], .clashSub [1, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y (f z x))) (f x x)) y) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1472

/-!
## H1473
Law as stored: x = (y*(((y*y)*(y*(z*y)))*x))*y
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<y,<<<y,y>,h2>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1507 (id H1473, kind mask)
-/
namespace Cert_H1473

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.var 4)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.var 2) (.var 1)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.opq (.var 2) (.var 1)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [0, 4], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 6], .clashSub [0, 2, 3, 7], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 8], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 2, 3, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y y) (f y (f z y))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1473

#print axioms Cert_H1399.model
#print axioms Cert_H1403.model
#print axioms Cert_H1407.model
#print axioms Cert_H1410.model
#print axioms Cert_H1417.model
#print axioms Cert_H1419.model
#print axioms Cert_H1421.model
#print axioms Cert_H1436.model
#print axioms Cert_H1437.model
#print axioms Cert_H1440.model
#print axioms Cert_H1444.model
#print axioms Cert_H1446.model
#print axioms Cert_H1448.model
#print axioms Cert_H1449.model
#print axioms Cert_H1454.model
#print axioms Cert_H1455.model
#print axioms Cert_H1465.model
#print axioms Cert_H1472.model
#print axioms Cert_H1473.model

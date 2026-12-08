import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144055_005
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0274
Law as stored: x = ((y*y)*((x*(((y*y)*z)*y))*x))*y
Program (stored text, orientation law): S(<<y,y>,z>,y,h1) & S(x,h1,h2) => C(<<y,y>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:348 (id H0274, kind mask)
-/
namespace Cert_H0274

def P : Program := [{ prem := [((.node (.node (.var 1) (.var 1)) (.var 2)), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.opq (.free (.free (.var 1) (.var 1)) (.var 2)) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 1)))))]
def I : List Ins := [.clash, .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 9], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 10], .clashSub [0, 2, 3, 12], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 12], .clashSub [0, 2, 3, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f x (f (f (f y y) z) y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0274

/-!
## H0303
Law as stored: x = (((y*y)*y)*((x*z)*x))*y
Program (stored text, orientation law): S(x,z,h1) => C(<<<y,y>,y>,<h1,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:350 (id H0303, kind mask)
-/
namespace Cert_H0303

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.var 3) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) (f (f x z) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0303

/-!
## H0304
Law as stored: x = y*(((z*w)*(x*(w*x)))*(y*(x*y)))
Program (stored text, orientation law): S(z,w,h1) & S(w,x,h2) & S(x,y,h3) => C(y,<<h1,<x,h2>>,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:351 (id H0304, kind mask)
-/
namespace Cert_H0304

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 3), (.var 0), (.var 5)), ((.var 0), (.var 1), (.var 6))], head := ((.var 1), (.node (.node (.var 4) (.node (.var 0) (.var 5))) (.node (.var 1) (.var 6))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 2) (.var 3)) (.node (.var 0) (.node (.var 3) (.var 0)))) (.node (.var 1) (.node (.var 0) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.opq (.var 2) (.var 3)) (.free (.var 0) (.opq (.var 3) (.var 0)))) (.free (.var 1) (.opq (.var 0) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 3) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .split 5 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 8], .clashSub [1, 2, 3, 4, 6, 7, 10], .clashSub [1, 2, 3, 5, 6, 9], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 2, 4], .split 5 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 8], .clashSub [1, 2, 3, 4, 6, 7, 10], .clashSub [1, 2, 3, 5, 6, 9], .clashSub [0, 1, 3, 4, 5, 6, 7, 9], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .split 5 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 8], .clashSub [1, 2, 3, 4, 6, 7, 10], .clashSub [1, 2, 3, 5, 6, 9], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 12, 13, 14], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .split 5 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 8], .clashSub [1, 2, 3, 4, 6, 7, 10], .clashSub [1, 2, 3, 5, 6, 9], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 2, 4], .split 0 [false], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 8], .clashSub [1, 2, 3, 6, 7, 10], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 10], .clashSub [0, 1, 7, 8, 9, 11, 12, 13, 15], .split 0 [false], .split 3 [false], .clashSub [0, 1, 3, 4, 6, 7, 10], .clashSub [1, 2, 3, 8, 9, 12], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 8, 9, 10, 12], .clashSub [0, 1, 9, 10, 11, 13, 14, 15, 17], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .split 5 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 8], .clashSub [1, 2, 3, 4, 6, 7, 10], .clashSub [1, 2, 3, 5, 6, 9], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f (f z w) (f x (f w x))) (f y (f x y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0304

/-!
## H0308
Law as stored: x = (((y*z)*y)*((x*(z*z))*x))*(z*z)
Program (stored text, orientation law): S(y,z,h1) & S(x,<z,z>,h2) => C(<<h1,y>,<h2,x>>,<z,z>,x)
Provenance: runs8/sweep/clause.jsonl:355 (id H0308, kind mask)
-/
namespace Cert_H0308

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.node (.var 2) (.var 2)), (.var 4))], head := ((.node (.node (.var 3) (.var 1)) (.node (.var 4) (.var 0))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.var 2))) (.var 0))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.opq (.var 0) (.free (.var 2) (.var 2))) (.var 0)))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 2)))))]
def I : List Ins := [.br [false, false], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 5, 7], .clashSub [0, 2, 4, 7, 9], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 5, 7], .clashSub [0, 2, 4, 7, 9], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 5, 7], .clashSub [0, 2, 4, 7, 9], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) y) (f (f x (f z z)) x)) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0308

/-!
## H0322
Law as stored: x = ((((y*z)*y)*y)*((x*(x*y))*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) & S(x,h2,h3) => C(<<<h1,y>,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:368 (id H0322, kind mask)
-/
namespace Cert_H0322

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.opq (.var 0) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .clash, .clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 7, 8, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 9, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) y) (f (f x (f x y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0322

/-!
## H0325
Law as stored: x = (y*z)*(z*((x*(w*x))*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(w,x,h2) => C(h1,<z,<<x,h2>,<z,z>>>,x)
Provenance: runs8/sweep/clause.jsonl:371 (id H0325, kind mask)
-/
namespace Cert_H0325

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 3), (.var 0), (.var 5))], head := ((.var 4), (.node (.var 2) (.node (.node (.var 0) (.var 5)) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.node (.node (.var 0) (.node (.var 3) (.var 0))) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 2) (.free (.free (.var 0) (.opq (.var 3) (.var 0))) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 3) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 4, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 4, 5, 6, 7, 8, 10], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .clashSub [1, 2, 3, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .clashSub [1, 2, 3, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y z) (f z (f (f x (f w x)) (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0325

/-!
## H0326
Law as stored: x = ((((y*(z*w))*((x*x)*z))*y)*x)*y
Program (stored text, orientation law): S(z,w,h1) & S(y,h1,h2) & S(h2,<<x,x>,z>,h3) => C(<<h3,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:372 (id H0326, kind mask)
-/
namespace Cert_H0326

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 5), (.node (.node (.var 0) (.var 0)) (.var 2)), (.var 6))], head := ((.node (.node (.var 6) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 3))) (.node (.node (.var 0) (.var 0)) (.var 2))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.opq (.var 2) (.var 3))) (.free (.free (.var 0) (.var 0)) (.var 2))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 3))))), (.var (.opq (.node (.node (.var 1) (.node (.var 2) (.var 3))) (.node (.node (.var 0) (.var 0)) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 3, 4, 6, 8], .br [false, false], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 3, 4, 7], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 10], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 13], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 12, 15], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 11], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12], .clashSub [0, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 3, 4, 6, 8], .br [false, false], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 7, 8], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 9, 10], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 12, 13], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 14, 15], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 3, 4, 6, 8], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 9, 10, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 11], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10, 11], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 12, 13, 14], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 16], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 3, 4, 6, 8], .br [false, false], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 7, 8], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 9, 10], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 12, 13], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 14, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f z w)) (f (f x x) z)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0326

/-!
## H0335
Law as stored: x = ((((y*z)*((y*x)*y))*(y*x))*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) & S(y,x,h3) => C(<<<h1,<h2,y>>,h3>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:381 (id H0335, kind mask)
-/
namespace Cert_H0335

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.node (.node (.var 3) (.node (.var 4) (.var 1))) (.var 5)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.var 0)) (.var 1))) (.node (.var 1) (.var 0))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 1) (.var 0)) (.var 1))) (.opq (.var 1) (.var 0))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .br [false, true], .clashSub [0, 1, 3, 5, 6], .split 2 [false], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6], .br [true, false], .clashSub [0, 3, 4], .clashSub [0, 1, 5, 7, 8, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 7, 10, 11, 12], .clashSub [0, 2, 3, 4, 5, 9, 12, 13, 14], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5], .br [false, true], .clashSub [0, 1, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 5, 7, 8, 9], .clashSub [0, 1, 3, 5, 7, 9, 10, 11], .clashSub [0, 1, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7], .br [true, false], .clashSub [0, 3, 4], .clashSub [0, 1, 5, 7, 8, 10, 11], .split 1 [false], .clashSub [0, 1, 3, 7, 9, 10, 12, 13], .clashSub [0, 1, 3, 5, 9, 11, 12, 14, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f (f y x) y)) (f y x)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0335

/-!
## H0336
Law as stored: x = ((y*((x*z)*((y*x)*x)))*x)*y
Program (stored text, orientation law): S(x,z,h1) & S(y,x,h2) & S(h2,x,h3) & S(h1,h3,h4) => C(<<y,h4>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:382 (id H0336, kind mask)
-/
namespace Cert_H0336

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 4), (.var 0), (.var 5)), ((.var 3), (.var 5), (.var 6))], head := ((.node (.node (.var 1) (.var 6)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.node (.node (.var 1) (.var 0)) (.var 0)))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.opq (.opq (.var 0) (.var 2)) (.opq (.opq (.var 1) (.var 0)) (.var 0)))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.node (.node (.var 1) (.var 0)) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 6, 7, 8, 9], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [1, 2, 3, 5], .br [false, true], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 1 [false], .split 1 [false], .split 3 [false], .split 3 [false], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 7, 9, 10, 12, 14, 15], .split 0 [false], .clashSub [0, 1, 2, 6], .clashSub [0, 2, 3, 5, 6, 10, 12, 14, 15, 17, 19, 20], .clashSub [0, 1, 3, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 5, 7, 9, 11, 12, 14, 16, 17], .split 0 [false], .clashSub [0, 1, 2, 8], .clashSub [0, 2, 3, 5, 6, 12, 14, 16, 17, 19, 21, 22], .clashSub [0, 1, 3, 5, 8], .clashSub [0, 1, 3, 11, 12, 13], .clashSub [0, 1, 10, 11, 12], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 11, 12], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 11], .clashSub [1, 2, 3, 4, 6, 7], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 2, 6, 7], .clashSub [1, 2, 3, 7], .br [false, false], .clashSub [0, 1, 2, 7, 8, 9], .clashSub [0, 1, 2, 8, 9], .split 5 [false], .split 5 [false], .split 5 [false], .clashSub [0, 1, 3, 4, 5, 6, 12, 13, 14], .split 4 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5, 8, 9, 10, 11, 17, 18, 19], .clashSub [0, 1, 3, 4, 5, 6, 7, 13, 14, 15], .clashSub [0, 1, 3, 4, 5, 6, 12, 13, 14], .clashSub [0, 1, 2, 10, 11], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 6, 7, 8, 9], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [1, 2, 3, 5, 6], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 1 [false], .split 1 [false], .split 3 [false], .split 3 [false], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 7, 9, 10, 11, 12, 14], .split 0 [false], .clashSub [0, 1, 2, 6], .clashSub [0, 2, 3, 5, 6, 10, 12, 14, 15, 17, 19, 20, 21], .clashSub [0, 1, 3, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 5, 7, 9, 11, 12, 13, 14, 16], .split 0 [false], .clashSub [0, 1, 2, 8], .clashSub [0, 2, 3, 5, 6, 12, 14, 16, 17, 19, 21, 22, 23], .clashSub [0, 1, 3, 5, 8], .clashSub [0, 1, 3, 11, 12, 13], .clashSub [0, 1, 10, 11, 12], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 11], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 10], .clashSub [1, 2, 3, 4, 6, 7, 8], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [1, 2, 3, 7, 8], .br [false, false], .split 1 [false], .split 1 [false], .split 3 [false], .split 6 [false], .split 9 [false], .split 9 [false], .split 9 [false], .clashSub [0, 1, 7, 8, 9, 14, 15, 16, 17], .split 8 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5, 12, 13, 14, 19, 20, 21, 22], .clashSub [0, 1, 3, 8, 9, 10, 15, 16, 17, 18], .clashSub [0, 1, 7, 8, 9, 14, 15, 16, 17], .clashSub [0, 1, 10, 11, 12, 14], .clashSub [0, 1, 5, 6, 7, 8, 10, 12, 13, 14, 15], .clashSub [0, 1, 3, 4, 8, 9, 10, 11, 12], .clashSub [0, 1, 3, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 3, 9, 10, 11, 12], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f x z) (f (f y x) x))) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0336

/-!
## H0344
Law as stored: x = ((((y*y)*(y*z))*x)*(y*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<<<<y,y>,h1>,x>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:390 (id H0344, kind mask)
-/
namespace Cert_H0344

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 0)) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))) (.var 0)) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 2))) (.var 0)) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .clash, .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 5, 6, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 2, 3, 5, 6, 7, 9], .br [false, false], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 1, 2, 3, 5, 6, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f y z)) x) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0344

/-!
## H0346
Law as stored: x = ((y*y)*((x*(z*w))*x))*y
Program (stored text, orientation law): S(z,w,h1) & S(x,h1,h2) => C(<<y,y>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:392 (id H0346, kind mask)
-/
namespace Cert_H0346

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.var 3))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.opq (.var 2) (.var 3))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 3)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 6], .clashSub [0, 2, 3, 8], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 8], .clashSub [0, 2, 3, 10], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 8], .clashSub [0, 2, 3, 10], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 10], .clashSub [0, 2, 3, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y y) (f (f x (f z w)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0346

/-!
## H0351
Law as stored: x = ((y*y)*((x*((y*z)*w))*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,w,h2) & S(x,h2,h3) => C(<<y,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:397 (id H0351, kind mask)
-/
namespace Cert_H0351

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 0), (.var 5), (.var 6))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.var 3))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.opq (.opq (.var 1) (.var 2)) (.var 3))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.var 3)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clash, .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 6, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 8, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y y) (f (f x (f (f y z) w)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0351

/-!
## H0352
Law as stored: x = y*((y*y)*((x*(z*x))*(y*y)))
Program (stored text, orientation law): S(z,x,h1) => C(y,<<y,y>,<<x,h1>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:398 (id H0352, kind mask)
-/
namespace Cert_H0352

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 3)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [1, 5], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [1, 7], .clashSub [1, 2, 4, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f y y) (f (f x (f z x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0352

/-!
## H0361
Law as stored: x = ((y*(x*z))*(((x*x)*y)*(x*x)))*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) => C(<h2,<<<x,x>,y>,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:407 (id H0361, kind mask)
-/
namespace Cert_H0361

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 4) (.node (.node (.node (.var 0) (.var 0)) (.var 1)) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.node (.node (.var 0) (.var 0)) (.var 1)) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.free (.free (.free (.var 0) (.var 0)) (.var 1)) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1], .clashSub [0, 3, 6], .clashSub [0, 1, 2, 4, 6, 7], .br [false, false], .clashSub [0, 1], .clashSub [0, 2, 5], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 4, 7, 10], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [0, 1], .clashSub [0, 2, 7], .clashSub [0, 1], .clashSub [0, 3, 6], .clashSub [0, 1, 2, 4, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f x z)) (f (f (f x x) y) (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0361

/-!
## H0364
Law as stored: x = y*(((z*x)*y)*(x*(y*(w*y))))
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) & S(w,y,h3) => C(y,<h2,<x,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:410 (id H0364, kind mask)
-/
namespace Cert_H0364

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5)), ((.var 3), (.var 1), (.var 6))], head := ((.var 1), (.node (.var 5) (.node (.var 0) (.node (.var 1) (.var 6)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 2) (.var 0)) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 3) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.opq (.var 2) (.var 0)) (.var 1)) (.free (.var 0) (.free (.var 1) (.opq (.var 3) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [1, 2, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 10], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10, 12], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f (f z x) y) (f x (f y (f w y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0364

/-!
## H0365
Law as stored: x = y*((x*(y*x))*(z*((y*(x*x))*y)))
Program (stored text, orientation law): S(y,x,h1) => C(y,<<x,h1>,<z,<<y,<x,x>>,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:411 (id H0365, kind mask)
-/
namespace Cert_H0365

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.var 2) (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 2) (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.free (.var 2) (.free (.free (.var 1) (.free (.var 0) (.var 0))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y x)) (f z (f (f y (f x x)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0365

/-!
## H0367
Law as stored: x = ((((y*(z*(x*w)))*y)*x)*y)*y
Program (stored text, orientation law): S(x,w,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<<<h3,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:413 (id H0367, kind mask)
-/
namespace Cert_H0367

def P : Program := [{ prem := [((.var 0), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 6) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 3)))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 3)))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 3)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 3))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 3))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f z (f x w))) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0367

/-!
## H0375
Law as stored: x = ((y*(y*z))*(((x*x)*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<h2,<<<x,x>,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:421 (id H0375, kind mask)
-/
namespace Cert_H0375

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 4) (.node (.node (.node (.var 0) (.var 0)) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.node (.node (.var 0) (.var 0)) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.free (.free (.var 0) (.var 0)) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 3 [false], .clashSub [0, 1, 3, 7], .clashSub [0, 2, 3, 5, 9], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .split 3 [false], .clashSub [0, 1, 3, 6], .clashSub [0, 2, 3, 5, 8], .clashSub [0, 1, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y z)) (f (f (f x x) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0375

#print axioms Cert_H0274.model
#print axioms Cert_H0303.model
#print axioms Cert_H0304.model
#print axioms Cert_H0308.model
#print axioms Cert_H0322.model
#print axioms Cert_H0325.model
#print axioms Cert_H0326.model
#print axioms Cert_H0335.model
#print axioms Cert_H0336.model
#print axioms Cert_H0344.model
#print axioms Cert_H0346.model
#print axioms Cert_H0351.model
#print axioms Cert_H0352.model
#print axioms Cert_H0361.model
#print axioms Cert_H0364.model
#print axioms Cert_H0365.model
#print axioms Cert_H0367.model
#print axioms Cert_H0375.model

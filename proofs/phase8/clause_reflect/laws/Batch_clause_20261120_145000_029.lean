import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145000_029
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H2349
Law as stored: x = y*(x*(y*(y*(z*((x*x)*y)))))
Program (stored text, orientation law): S(<x,x>,y,h1) & S(z,h1,h2) => C(y,<x,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:2364 (id H2349, kind mask)
-/
namespace Cert_H2349

def P : Program := [{ prem := [((.node (.var 0) (.var 0)), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.var 2) (.node (.node (.var 0) (.var 0)) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.var 2) (.opq (.free (.var 0) (.var 0)) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.node (.var 0) (.var 0)) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [1, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 4, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [1, 2, 3, 5, 6, 8, 9, 10], .clashSub [0, 1, 4, 5, 7, 8, 9], .clashSub [1, 2, 3, 5, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10], .clashSub [1, 2, 3, 5, 6, 7, 8, 10, 11, 12], .clashSub [0, 1, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f z (f (f x x) y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2349

/-!
## H2351
Law as stored: x = ((((y*y)*(y*((z*w)*z)))*x)*y)*y
Program (stored text, orientation law): S(z,w,h1) & S(y,<h1,z>,h2) => C(<<<<y,y>,h2>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2366 (id H2351, kind mask)
-/
namespace Cert_H2351

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.node (.var 4) (.var 2)), (.var 5))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 5)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 2)))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.free (.opq (.var 2) (.var 3)) (.var 2)))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 2)))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 5], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 7], .split 1 [false], .clashSub [0, 1, 3, 5, 9], .split 2 [false], .clashSub [0, 1, 4, 6, 8, 12], .clashSub [0, 11, 12, 13], .clashSub [0, 2, 3, 5, 9], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 7], .clashSub [0, 2, 3, 8], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 9], .split 1 [false], .clashSub [0, 1, 3, 5, 11], .split 2 [false], .clashSub [0, 1, 4, 6, 8, 14], .clashSub [0, 11, 12, 13, 14], .clashSub [0, 2, 3, 5, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y y) (f y (f (f z w) z))) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2351

/-!
## H2355
Law as stored: x = (((y*(y*(x*z)))*y)*x)*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<<h3,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2370 (id H2355, kind mask)
-/
namespace Cert_H2355

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.node (.var 0) (.var 2)))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 0) (.var 2)))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 0) (.var 2))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 3], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y (f x z))) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2355

/-!
## H2360
Law as stored: x = (y*((x*y)*x))*(((y*y)*z)*y)
Program (stored text, orientation law): S(x,y,h1) => C(<y,<h1,x>>,<<<y,y>,z>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2375 (id H2360, kind mask)
-/
namespace Cert_H2360

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.node (.var 1) (.node (.var 3) (.var 0))), (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 0))) (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.var 0)))
def m1 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [1, 2, 3], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5, 10], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x y) x)) (f (f (f y y) z) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2360

/-!
## H2361
Law as stored: x = (((y*y)*z)*(((x*y)*x)*x))*y
Program (stored text, orientation law): S(x,y,h1) => C(<<<y,y>,z>,<<h1,x>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2376 (id H2361, kind mask)
-/
namespace Cert_H2361

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.var 3) (.var 0)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clash, .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) z) (f (f (f x y) x) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2361

/-!
## H2369
Law as stored: x = (((y*(y*z))*y)*x)*((y*y)*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<h2,y>,x>,<<y,y>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2384 (id H2369, kind mask)
-/
namespace Cert_H2369

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.var 4) (.var 1)) (.var 0)), (.node (.node (.var 1) (.var 1)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)) (.var 0)) (.node (.node (.var 1) (.var 1)) (.var 1)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1)) (.var 0))
def m1 : MTm := (.free (.free (.var 1) (.var 1)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .split 3 [false], .clashSub [0, 2, 5], .clashSub [0, 2, 4, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 3 [false], .clashSub [0, 2, 8], .clashSub [0, 2, 4, 10], .clashSub [1, 3, 4, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10], .clashSub [1, 5, 6, 7, 8], .clashSub [1, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y z)) y) x) (f (f y y) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2369

/-!
## H2374
Law as stored: x = ((y*(x*z))*(((x*x)*y)*(y*x)))*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(y,x,h3) => C(<h2,<<<x,x>,y>,h3>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2389 (id H2374, kind mask)
-/
namespace Cert_H2374

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.var 4) (.node (.node (.node (.var 0) (.var 0)) (.var 1)) (.var 5))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.node (.node (.var 0) (.var 0)) (.var 1)) (.node (.var 1) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.free (.free (.free (.var 0) (.var 0)) (.var 1)) (.opq (.var 1) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [0, 1], .clashSub [0, 1, 2, 4, 5, 6], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 6, 7, 8], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 6, 7, 8, 9, 10], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f x z)) (f (f (f x x) y) (f y x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2374

/-!
## H2375
Law as stored: x = y*((x*y)*(x*(y*((z*w)*y))))
Program (stored text, orientation law): S(x,y,h1) & S(z,w,h2) & S(h2,y,h3) => C(y,<h1,<x,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:2390 (id H2375, kind mask)
-/
namespace Cert_H2375

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 4)), ((.var 2), (.var 3), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.var 1), (.node (.var 4) (.node (.var 0) (.node (.var 1) (.var 6)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 2) (.var 3)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 3, 4, 5, 6, 9], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 8], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 1, 3, 4, 5, 6, 11], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 10], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 9, 11], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 8, 10], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 10, 11], .clashSub [0, 1, 3, 4, 5, 6, 11, 13], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x y) (f x (f y (f (f z w) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2375

/-!
## H2379
Law as stored: x = y*(y*(((z*y)*(x*(y*x)))*y))
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) => C(y,<y,<<h1,<x,h2>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2394 (id H2379, kind mask)
-/
namespace Cert_H2379

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 3) (.node (.var 0) (.var 4))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.node (.var 1) (.var 0)))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.var 2) (.var 1)) (.free (.var 0) (.opq (.var 1) (.var 0)))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 5], .clashSub [1, 2, 3, 6], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 7], .clashSub [1, 2, 3, 8], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 10], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 12], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 6, 8], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f z y) (f x (f y x))) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2379

/-!
## H2385
Law as stored: x = (((((y*y)*(z*w))*(y*y))*y)*x)*y
Program (stored text, orientation law): S(z,w,h1) & S(<y,y>,h1,h2) => C(<<<h2,<y,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2400 (id H2385, kind mask)
-/
namespace Cert_H2385

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.node (.var 1) (.var 1)), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 3))) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 3))) (.free (.var 1) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 3)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 3, 5], .clashSub [0, 1, 2, 4, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 3, 5, 6, 10], .clashSub [0, 1], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 2, 4, 5, 8], .clashSub [0, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1], .clashSub [0, 3, 7], .clashSub [0, 1, 2, 4, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 3, 5, 6, 12], .clashSub [0, 1], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 2, 4, 5, 10], .clashSub [0, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f (f y y) (f z w)) (f y y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2385

/-!
## H2397
Law as stored: x = (((((y*y)*z)*((y*x)*y))*y)*x)*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<<<y,y>,z>,<h1,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2412 (id H2397, kind mask)
-/
namespace Cert_H2397

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 3) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.free (.opq (.var 1) (.var 0)) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 6, 7], .clashSub [0, 2, 5, 7, 8], .clashSub [0, 2, 3, 4, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) z) (f (f y x) y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2397

/-!
## H2406
Law as stored: x = y*(y*((((x*z)*(y*x))*(x*x))*y))
Program (stored text, orientation law): S(x,z,h1) & S(y,x,h2) & S(h1,h2,h3) => C(y,<y,<<h3,<x,x>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2421 (id H2406, kind mask)
-/
namespace Cert_H2406

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 5) (.node (.var 0) (.var 0))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 0))) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.opq (.var 0) (.var 2)) (.opq (.var 1) (.var 0))) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 6, 7, 8], .clashSub [1, 2, 3, 5, 7, 8, 9], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 3, 4, 7, 8], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 3, 4, 7, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [1, 2, 3, 4, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f (f x z) (f y x)) (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2406

/-!
## H2408
Law as stored: x = y*(y*((((x*(z*y))*y)*(x*x))*y))
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) & S(h2,y,h3) => C(y,<y,<<h3,<x,x>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2423 (id H2408, kind mask)
-/
namespace Cert_H2408

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 5) (.node (.var 0) (.var 0))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.node (.var 0) (.node (.var 2) (.var 1))) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.opq (.var 0) (.opq (.var 2) (.var 1))) (.var 1)) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.node (.var 0) (.node (.var 2) (.var 1))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 10], .clashSub [1, 2, 3, 5, 7], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10, 12], .clashSub [1, 2, 3, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f (f x (f z y)) y) (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2408

/-!
## H2414
Law as stored: x = (((y*z)*((x*x)*((y*w)*y)))*z)*z
Program (stored text, orientation law): S(y,z,h1) & S(y,w,h2) => C(<<h1,<<x,x>,<h2,y>>>,z>,z,x)
Provenance: runs8/sweep/clause.jsonl:2429 (id H2414, kind mask)
-/
namespace Cert_H2414

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 3), (.var 5))], head := ((.node (.node (.var 4) (.node (.node (.var 0) (.var 0)) (.node (.var 5) (.var 1)))) (.var 2)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 0)) (.node (.node (.var 1) (.var 3)) (.var 1)))) (.var 2)) (.var 2))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 0) (.var 0)) (.free (.opq (.var 1) (.var 3)) (.var 1)))) (.var 2))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [0, 1, 3, 4, 5, 6, 9], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 10], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 7], .clashSub [0, 1, 3, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 9], .clashSub [0, 1, 3, 4, 5, 6, 11], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 10], .clashSub [0, 2, 3, 4, 5, 6, 7, 12], .clashSub [0, 1], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 3, 4, 8, 9], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 7], .clashSub [0, 1, 3, 9], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 3, 4, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y z) (f (f x x) (f (f y w) y))) z) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2414

/-!
## H2418
Law as stored: x = y*(((y*x)*y)*(x*(y*(z*y))))
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) & S(z,y,h3) => C(y,<h2,<x,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:2433 (id H2418, kind mask)
-/
namespace Cert_H2418

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 4) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.opq (.var 1) (.var 0)) (.var 1)) (.free (.var 0) (.free (.var 1) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 8, 10, 11], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 8, 9], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 8, 9], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 8, 10, 11], .clashSub [1, 2, 3, 4, 5, 8, 10, 12, 13], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 10, 11], .clashSub [0, 1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f y x) y) (f x (f y (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2418

#print axioms Cert_H2349.model
#print axioms Cert_H2351.model
#print axioms Cert_H2355.model
#print axioms Cert_H2360.model
#print axioms Cert_H2361.model
#print axioms Cert_H2369.model
#print axioms Cert_H2374.model
#print axioms Cert_H2375.model
#print axioms Cert_H2379.model
#print axioms Cert_H2385.model
#print axioms Cert_H2397.model
#print axioms Cert_H2406.model
#print axioms Cert_H2408.model
#print axioms Cert_H2414.model
#print axioms Cert_H2418.model

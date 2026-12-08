import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144454_017
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H1319
Law as stored: x = (((((y*x)*z)*y)*x)*y)*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) => C(<<<h2,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1357 (id H1319, kind mask)
-/
namespace Cert_H1319

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 8, 9, 10], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 3, 4, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 2, 5, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) z) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1319

/-!
## H1325
Law as stored: x = y*((x*((z*y)*x))*(y*y))
Program (stored text, orientation law): S(z,y,h1) & S(h1,x,h2) => C(y,<<x,h2>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1363 (id H1325, kind mask)
-/
namespace Cert_H1325

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 1)) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clash, .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z y) x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1325

/-!
## H1332
Law as stored: x = ((y*y)*((x*(z*(x*y)))*x))*y
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) & S(x,h2,h3) => C(<<y,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1370 (id H1332, kind mask)
-/
namespace Cert_H1332

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.node (.var 0) (.var 1)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.opq (.var 2) (.opq (.var 0) (.var 1)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.var 0) (.node (.var 2) (.node (.var 0) (.var 1))))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 8, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f x (f z (f x y))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1332

/-!
## H1334
Law as stored: x = ((y*(y*((y*x)*(z*x))))*x)*y
Program (stored text, orientation law): S(y,x,h1) & S(z,x,h2) & S(h1,h2,h3) & S(y,h3,h4) => C(<<y,h4>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1372 (id H1334, kind mask)
-/
namespace Cert_H1334

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.var 1) (.var 6)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 0))))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.opq (.var 1) (.opq (.opq (.var 1) (.var 0)) (.opq (.var 2) (.var 0))))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 0))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [0, 1, 3, 5, 6], .clashSub [1, 2, 3, 5], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 5, 6, 7, 8], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 4, 5, 6, 7, 8, 9, 10], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [0, 1, 3, 5, 6], .clashSub [1, 2, 3, 7], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 3 [false], .split 6 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 8, 9], .clashSub [0, 1, 3, 7], .clashSub [0, 1, 3, 6, 7, 9, 10], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 10, 11], .clashSub [0, 1, 3, 9], .split 0 [false], .clashSub [0, 1, 3, 9, 10, 12, 13], .clashSub [0, 1, 3, 5, 11, 12, 14, 15], .clashSub [0, 1, 5, 6, 7, 10, 11, 12, 14, 15], .clashSub [0, 1, 4, 5, 6, 9, 14], .clashSub [0, 1, 3, 5, 6], .split 4 [false], .split 7 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 8, 11, 16], .clashSub [0, 2, 3, 4, 6, 10, 13, 18], .clashSub [0, 1, 3, 5], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 9, 12, 17], .split 2 [false], .clashSub [0, 1, 2, 10], .clashSub [0, 2, 3, 4, 12, 14, 15, 16, 17, 22], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 6, 10, 13, 18], .clashSub [0, 2, 3, 4, 8, 12, 15, 20], .clashSub [0, 1, 3, 7], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 8, 12, 15, 20], .clashSub [0, 2, 3, 4, 6, 10, 14, 17, 22], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 10, 14, 17, 22], .split 1 [false], .clashSub [0, 1, 2, 15], .clashSub [0, 2, 3, 4, 17, 19, 20, 21, 22, 27], .split 5 [false], .clashSub [0, 1, 2, 7, 10, 15], .split 4 [false], .clashSub [0, 1, 2, 8], .clashSub [0, 2, 3, 4, 10, 12, 13, 14, 15, 20], .clashSub [0, 1, 5, 6, 7, 8, 9, 10, 12, 13], .clashSub [0, 1, 4, 5, 6, 7, 12], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 3, 6, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 11, 12], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 3, 4, 5, 9, 10], .clashSub [0, 1, 2, 11, 12], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 11, 12], .clashSub [0, 1, 2, 3, 4, 5, 6, 11, 12], .clashSub [0, 1, 2, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y (f (f y x) (f z x)))) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1334

/-!
## H1344
Law as stored: x = ((y*z)*(((x*y)*x)*y))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<h1,<<h2,x>,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1381 (id H1344, kind mask)
-/
namespace Cert_H1344

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.var 3) (.node (.node (.var 4) (.var 0)) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 2, 3, 4, 5, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 5, 10], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f (f x y) x) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1344

/-!
## H1345
Law as stored: x = ((((((y*z)*y)*w)*x)*y)*y)*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<<<h1,y>,w>,x>,y>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1382 (id H1345, kind mask)
-/
namespace Cert_H1345

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.node (.node (.var 4) (.var 1)) (.var 3)) (.var 0)) (.var 1)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 3)) (.var 0)) (.var 1)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 3)) (.var 0)) (.var 1)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4], .clash, .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f (f (f y z) y) w) x) y) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1345

/-!
## H1346
Law as stored: x = (((y*((z*x)*z))*y)*x)*y
Program (stored text, orientation law): S(z,x,h1) & S(y,<h1,z>,h2) => C(<<h2,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1383 (id H1346, kind mask)
-/
namespace Cert_H1346

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.node (.var 3) (.var 2)), (.var 4))], head := ((.node (.node (.var 4) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 2))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.free (.opq (.var 2) (.var 0)) (.var 2))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 2)))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clash, .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8], .clashSub [0, 1, 3, 4, 6, 8, 9, 10], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8], .clashSub [0, 1, 3, 4, 6, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f z x) z)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1346

/-!
## H1352
Law as stored: x = ((((y*z)*y)*((x*x)*x))*y)*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,y>,<<x,x>,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1389 (id H1352, kind mask)
-/
namespace Cert_H1352

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.free (.var 0) (.var 0)) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 2, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f (f x x) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1352

/-!
## H1358
Law as stored: x = ((((y*y)*(y*y))*(y*x))*x)*(y*z)
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) => C(<<<<y,y>,<y,y>>,h1>,x>,h2,x)
Provenance: runs8/sweep/clause.jsonl:1395 (id H1358, kind mask)
-/
namespace Cert_H1358

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 1))) (.var 3)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 1))) (.node (.var 1) (.var 0))) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.free (.var 1) (.var 1))) (.opq (.var 1) (.var 0))) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .nobr, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5, 7], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f y y)) (f y x)) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1358

/-!
## H1359
Law as stored: x = (((y*y)*(y*x))*x)*(z*z)
Program (stored text, orientation law): S(y,x,h1) => C(<<<y,y>,h1>,x>,<z,z>,x)
Provenance: runs8/sweep/clause.jsonl:1396 (id H1359, kind mask)
-/
namespace Cert_H1359

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 0)), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 0))) (.var 0)) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 0))) (.var 0))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.split 0 [false], .clash, .clash, .br [false, false], .split 0 [false], .clashSub [0, 1, 4], .clashSub [0, 1, 2, 3, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 7], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 6], .clashSub [0, 1, 2, 3, 8], .split 1 [false], .clashSub [0, 1, 3, 5, 7], .clashSub [0, 1, 2, 3, 5, 7, 9], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f y x)) x) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1359

/-!
## H1366
Law as stored: x = y*(x*(y*(y*(z*((y*x)*y)))))
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) & S(z,h2,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:1403 (id H1366, kind mask)
-/
namespace Cert_H1366

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.var 2) (.node (.node (.var 1) (.var 0)) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.var 2) (.opq (.opq (.var 1) (.var 0)) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.node (.var 1) (.var 0)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [1, 2, 3, 4], .clash, .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 10, 11], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 6], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3, 4, 7, 8, 9], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 7, 8, 9], .clashSub [1, 2, 3, 5, 6, 9, 10, 11], .clashSub [0, 1, 4, 5, 8, 9, 10], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 2, 3, 7, 8], .split 3 [false], .split 3 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 3 [false], .split 3 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f z (f (f y x) y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1366

/-!
## H1369
Law as stored: x = y*((y*x)*((x*(y*y))*(x*(z*y))))
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) & S(x,h2,h3) => C(y,<h1,<<x,<y,y>>,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:1406 (id H1369, kind mask)
-/
namespace Cert_H1369

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 3) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 0) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 1) (.var 0)) (.free (.free (.var 0) (.free (.var 1) (.var 1))) (.opq (.var 0) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 4, 5, 9, 10, 11, 12, 13, 14], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 5, 6, 9], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 1, 2, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 5, 6, 8, 11], .clashSub [0, 1], .clashSub [0, 1, 2, 4, 5], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 4, 5, 9, 10, 11, 12, 13, 14], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [1, 2, 3, 7, 8], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6, 9, 10], .clashSub [0, 1, 2, 3, 9, 11], .clashSub [1, 2, 3, 5, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f y x) (f (f x (f y y)) (f x (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1369

/-!
## H1374
Law as stored: x = (y*y)*(((x*x)*((z*y)*y))*y)
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(<y,y>,<<<x,x>,h2>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1411 (id H1374, kind mask)
-/
namespace Cert_H1374

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.node (.var 0) (.var 0)) (.var 4)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 0) (.var 0)) (.node (.node (.var 2) (.var 1)) (.var 1))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.free (.var 0) (.var 0)) (.opq (.opq (.var 2) (.var 1)) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.split 1 [false], .clash, .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 6, 7], .br [false, false], .br [false, true], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 2, 3, 4, 6, 7], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13], .clashSub [0, 1, 2, 3, 4, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f (f x x) (f (f z y) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1374

/-!
## H1375
Law as stored: x = (((((y*y)*(y*z))*(y*y))*y)*x)*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<<<y,y>,h1>,<y,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1412 (id H1375, kind mask)
-/
namespace Cert_H1375

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 2))) (.free (.var 1) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 3, 5], .clashSub [0, 2, 4, 6], .clashSub [0, 2, 3, 5], .clashSub [0, 3, 5], .clashSub [0, 1], .clashSub [0, 3, 7], .clashSub [0, 2, 4, 8], .clashSub [0, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) (f y z)) (f y y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1375

/-!
## H1383
Law as stored: x = (y*y)*((x*(((x*y)*x)*x))*(z*y))
Program (stored text, orientation law): S(x,y,h1) & S(z,y,h2) => C(<y,y>,<<x,<<h1,x>,x>>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:1420 (id H1383, kind mask)
-/
namespace Cert_H1383

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.node (.node (.var 3) (.var 0)) (.var 0))) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.var 0))) (.node (.var 2) (.var 1))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.var 0))) (.opq (.var 2) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [0, 1, 3, 4], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 3, 4], .clashSub [0, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5], .clashSub [1, 2, 3, 5, 7], .split 0 [false], .clashSub [0, 1, 2, 5, 7], .clashSub [1, 2, 4, 5, 7, 9], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 3, 4], .clashSub [0, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f (f (f x y) x) x)) (f z y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1383

/-!
## H1386
Law as stored: x = (((((y*y)*z)*y)*y)*((x*y)*x))*y
Program (stored text, orientation law): S(x,y,h1) => C(<<<<<y,y>,z>,y>,y>,<h1,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1423 (id H1386, kind mask)
-/
namespace Cert_H1386

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 1)) (.var 1)) (.node (.var 3) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) z) y) y) (f (f x y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1386

/-!
## H1391
Law as stored: x = ((((y*z)*y)*y)*((x*z)*x))*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) => C(<<<h1,y>,y>,<h2,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:1427 (id H1391, kind mask)
-/
namespace Cert_H1391

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 1)) (.node (.var 4) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) y) (f (f x z) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1391

/-!
## H1395
Law as stored: x = y*((x*(x*x))*(y*((z*(x*z))*y)))
Program (stored text, orientation law): S(x,z,h1) & S(<z,h1>,y,h2) => C(y,<<x,<x,x>>,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:1431 (id H1395, kind mask)
-/
namespace Cert_H1395

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.node (.var 2) (.var 3)), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 0) (.var 0))) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 0) (.var 0))) (.node (.var 1) (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 0) (.var 0))) (.free (.var 1) (.opq (.free (.var 2) (.opq (.var 0) (.var 2))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.var 1))))]
def I : List Ins := [.clash, .clash, .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 10, 11], .clashSub [1, 2, 3, 4, 6, 12, 13], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f x x)) (f y (f (f z (f x z)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1395

#print axioms Cert_H1319.model
#print axioms Cert_H1325.model
#print axioms Cert_H1332.model
#print axioms Cert_H1334.model
#print axioms Cert_H1344.model
#print axioms Cert_H1345.model
#print axioms Cert_H1346.model
#print axioms Cert_H1352.model
#print axioms Cert_H1358.model
#print axioms Cert_H1359.model
#print axioms Cert_H1366.model
#print axioms Cert_H1369.model
#print axioms Cert_H1374.model
#print axioms Cert_H1375.model
#print axioms Cert_H1383.model
#print axioms Cert_H1386.model
#print axioms Cert_H1391.model
#print axioms Cert_H1395.model

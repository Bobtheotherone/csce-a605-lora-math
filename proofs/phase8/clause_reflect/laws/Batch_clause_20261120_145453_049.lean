import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145453_049
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H3983
Law as stored: x = y*(y*(((z*((y*x)*y))*(x*x))*y))
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) & S(z,h2,h3) => C(y,<y,<<h3,<x,x>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3973 (id H3983, kind mask)
-/
namespace Cert_H3983

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 5) (.node (.var 0) (.var 0))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 2) (.node (.node (.var 1) (.var 0)) (.var 1))) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.var 2) (.opq (.opq (.var 1) (.var 0)) (.var 1))) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.node (.var 1) (.var 0)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [1, 2, 3, 4, 10, 11], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 11, 12], .clashSub [1, 2, 3, 5, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f z (f (f y x) y)) (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3983

/-!
## H3990
Law as stored: x = ((((y*(y*z))*(y*w))*x)*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(y,w,h3) => C(<<<h2,h3>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3980 (id H3990, kind mask)
-/
namespace Cert_H3990

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 1), (.var 3), (.var 6))], head := ((.node (.node (.node (.var 5) (.var 6)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.var 1) (.var 3))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.opq (.var 1) (.var 3))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .split 1 [false], .clashSub [0, 1, 4, 5], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 10, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 12, 13], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 5, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 8], .clashSub [0, 2, 3, 4, 6, 7, 8, 10], .clashSub [0, 2, 3, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 2, 3, 4, 5, 6, 10], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 2 [false], .clashSub [0, 1, 6, 7, 8], .clashSub [0, 2, 3, 8, 9, 10], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 8], .clashSub [0, 2, 3, 4, 6, 7, 8, 10], .clashSub [0, 2, 3, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 2, 3, 4, 5, 6, 10], .br [false, false], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 5, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f y z)) (f y w)) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3990

/-!
## H3994
Law as stored: x = ((((y*x)*(x*z))*y)*x)*y
Program (stored text, orientation law): S(y,x,h1) & S(x,z,h2) & S(h1,h2,h3) => C(<<h3,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3984 (id H3994, kind mask)
-/
namespace Cert_H3994

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.node (.var 0) (.var 2))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.var 0)) (.opq (.var 0) (.var 2))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 1, 2, 3, 4], .clash, .clashSub [0, 1, 2, 3, 4, 7], .br [false, false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 12], .clashSub [0, 1, 2, 3, 4, 5], .split 3 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 5, 10], .clashSub [0, 2, 3, 4, 5, 6, 7, 12], .clashSub [0, 1, 6, 7, 8, 9, 11], .clashSub [0, 1, 2, 3, 4, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6, 7], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10], .clashSub [0, 2, 3, 4, 6, 7, 8, 11, 12], .clashSub [0, 1, 3, 5, 6, 7, 10, 11], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 8, 9], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 11, 12], .clashSub [0, 2, 3, 4, 6, 7, 8, 13, 14], .clashSub [0, 1, 3, 5, 6, 7, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y x) (f x z)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3994

/-!
## H4004
Law as stored: x = y*((x*((z*y)*(x*y)))*(y*y))
Program (stored text, orientation law): S(z,y,h1) & S(x,y,h2) => C(y,<<x,<h1,h2>>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3994 (id H4004, kind mask)
-/
namespace Cert_H4004

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 3) (.var 4))) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 1)))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.var 1)) (.opq (.var 0) (.var 1)))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [1, 2, 4, 5, 6, 8, 9], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [1, 2, 4, 5, 6, 7, 9], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 6, 8], .clashSub [0, 1, 2, 4, 5, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 9], .clashSub [1, 2, 4, 5, 6, 8, 9, 11], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z y) (f x y))) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H4004

/-!
## H4007
Law as stored: x = (((y*(((x*y)*y)*z))*x)*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) & S(h2,z,h3) & S(y,h3,h4) => C(<<h4,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3997 (id H4007, kind mask)
-/
namespace Cert_H4007

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 2), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.var 6) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.var 2))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.opq (.opq (.var 0) (.var 1)) (.var 1)) (.var 2))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .br [false, true], .clash, .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, true], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 9, 10], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 6, 7], .br [false, false], .br [false, false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 3 [false], .clashSub [0, 1, 5, 6, 7, 10, 12], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 12, 14], .clashSub [0, 1, 3, 4], .split 0 [false], .split 3 [false], .clashSub [0, 1, 7, 8, 9, 12, 14], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 16], .clashSub [0, 1, 3, 5, 6, 7], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 2, 8, 9, 10, 13, 15], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5, 7], .split 3 [false], .clashSub [0, 1, 7, 8, 14, 16, 17, 18, 20], .clashSub [0, 2, 3, 6, 8, 9, 16, 17, 18, 19, 20, 21, 23], .clashSub [0, 1, 3, 9, 11, 12, 13, 15], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16], .clashSub [0, 2, 3, 5, 11, 12, 13, 16, 18], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 2, 10, 11, 12, 15, 17], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5, 7], .split 3 [false], .clashSub [0, 1, 7, 8, 16, 18, 19, 20, 22], .clashSub [0, 2, 3, 6, 8, 9, 18, 19, 20, 21, 22, 23, 25], .clashSub [0, 1, 3, 11, 13, 14, 15, 17], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18], .clashSub [0, 2, 3, 5, 13, 14, 15, 18, 20], .split 3 [false], .split 5 [false], .clashSub [0, 2, 3, 5, 6, 7, 10, 12], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 10, 11, 12, 15, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8], .clashSub [0, 2, 3, 9, 10, 12], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23], .clashSub [0, 2, 3, 5, 11, 12, 14, 15, 16, 18, 20, 21, 22, 24], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8], .clashSub [0, 2, 3, 9, 10, 12], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 9, 10, 12, 13, 15, 16, 18, 19, 20, 22], .clashSub [0, 2, 3, 5, 11, 12, 14, 15, 16, 18, 20, 21, 22, 24], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9, 10], .clashSub [0, 2, 3, 11, 12, 14], .split 0 [false], .clashSub [0, 1, 3, 7, 8, 11, 12, 14, 15, 17, 18, 20, 21, 22, 24], .clashSub [0, 2, 3, 5, 13, 14, 16, 17, 18, 20, 22, 23, 24, 26], .clashSub [0, 2, 3, 5, 10, 11, 12, 15, 17], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 12], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 11 [false], .clashSub [0, 1, 2, 3, 4, 8, 10], .clashSub [0, 2, 3, 4, 5, 6, 10, 12], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 15 [false], .clashSub [0, 1, 2, 3, 4, 10, 12], .clashSub [0, 2, 3, 4, 5, 6, 12, 14], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10, 12], .br [false, false], .br [false, false], .br [false, true], .split 3 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 3, 10, 11], .clashSub [0, 1, 2, 11, 12], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 3, 10, 11], .clashSub [0, 1, 2, 11, 12], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 10], .clashSub [0, 1, 2, 11, 12], .clashSub [0, 1, 2, 3, 12, 13], .clashSub [0, 1, 2, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f (f x y) y) z)) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H4007

/-!
## H4011
Law as stored: x = y*((x*(z*((y*y)*(x*y))))*y)
Program (stored text, orientation law): S(x,y,h1) => C(y,<<x,<z,<<y,y>,h1>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:4001 (id H4011, kind mask)
-/
namespace Cert_H4011

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 2) (.node (.node (.var 1) (.var 1)) (.var 3)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 1))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 2) (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 1))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .clash, .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 7], .clashSub [0, 1, 4, 5, 9], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f z (f (f y y) (f x y)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H4011

/-!
## H4019
Law as stored: x = ((((y*z)*((y*x)*y))*(y*y))*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<<<h1,<h2,y>>,<y,y>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:4009 (id H4019, kind mask)
-/
namespace Cert_H4019

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 3) (.node (.var 4) (.var 1))) (.node (.var 1) (.var 1))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.var 0)) (.var 1))) (.node (.var 1) (.var 1))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 1) (.var 0)) (.var 1))) (.free (.var 1) (.var 1))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 2, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 2, 4, 5, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 2, 4, 5, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f (f y x) y)) (f y y)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H4019

/-!
## H4021
Law as stored: x = (((y*(z*y))*((x*y)*x))*(y*y))*y
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) & S(x,y,h3) => C(<<h2,<h3,x>>,<y,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:4011 (id H4021, kind mask)
-/
namespace Cert_H4021

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.var 4) (.node (.var 5) (.var 0))) (.node (.var 1) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.var 0) (.var 1)) (.var 0))) (.node (.var 1) (.var 1))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.free (.opq (.var 0) (.var 1)) (.var 0))) (.free (.var 1) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clash, .clashSub [0, 1], .clashSub [0, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 3, 4, 5], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 6], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f z y)) (f (f x y) x)) (f y y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H4021

/-!
## H4023
Law as stored: x = (y*(((y*y)*x)*x))*((y*(z*x))*y)
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) => C(<y,<<<y,y>,x>,x>>,<h2,y>,x)
Provenance: runs8/sweep/clause.jsonl:4013 (id H4023, kind mask)
-/
namespace Cert_H4023

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.var 0))), (.node (.var 4) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.var 0))) (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.var 1) (.var 1)) (.var 0)) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 2) (.var 0))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.clash, .clashSub [0, 2], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 3, 5, 6], .split 1 [false], .clash, .clashSub [0, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y y) x) x)) (f (f y (f z x)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H4023

/-!
## H4024
Law as stored: x = (((y*(y*z))*y)*(x*(x*x)))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<h2,y>,<x,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:4014 (id H4024, kind mask)
-/
namespace Cert_H4024

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.var 4) (.var 1)) (.node (.var 0) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)) (.node (.var 0) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1)) (.free (.var 0) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 5, 6, 7], .clashSub [0, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 4, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 4, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y z)) y) (f x (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H4024

#print axioms Cert_H3983.model
#print axioms Cert_H3990.model
#print axioms Cert_H3994.model
#print axioms Cert_H4004.model
#print axioms Cert_H4007.model
#print axioms Cert_H4011.model
#print axioms Cert_H4019.model
#print axioms Cert_H4021.model
#print axioms Cert_H4023.model
#print axioms Cert_H4024.model

import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144815_026
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H2083
Law as stored: x = ((y*(x*(z*y)))*((y*y)*x))*y
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) & S(y,h2,h3) => C(<h3,<<y,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2104 (id H2083, kind mask)
-/
namespace Cert_H2083

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 5) (.node (.node (.var 1) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 1)))) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 0) (.opq (.var 2) (.var 1)))) (.free (.free (.var 1) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 7, 8, 9], .clashSub [0, 1, 2, 4, 5, 8, 9, 10], .br [false, false], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f x (f z y))) (f (f y y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2083

/-!
## H2085
Law as stored: x = (((y*((y*x)*(z*y)))*y)*x)*y
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) & S(h1,h2,h3) & S(y,h3,h4) => C(<<h4,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2106 (id H2085, kind mask)
-/
namespace Cert_H2085

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.var 6) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 1)))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.opq (.var 1) (.var 0)) (.opq (.var 2) (.var 1)))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [1, 2, 3, 7], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 8, 9], .clashSub [0, 1, 3, 7], .split 0 [false], .clashSub [0, 1, 3, 7, 8, 10, 11], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 14, 16, 17, 18, 19, 24], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 8, 16, 18, 19, 20, 21, 26], .clashSub [0, 1, 3, 7], .split 0 [false], .clashSub [0, 1, 3, 7, 8, 10, 18, 20, 21, 22, 23, 28], .clashSub [0, 1, 3, 5, 9, 10, 12, 20, 22, 23, 24, 25, 30], .clashSub [0, 1, 3, 5, 13, 15, 16, 17, 18, 23], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 9, 14], .clashSub [0, 2, 3, 4, 6, 8, 11, 16], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 3, 4], .split 1 [true], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 6, 8, 11, 16], .clashSub [0, 2, 3, 4, 8, 10, 13, 18], .split 3 [false], .clashSub [0, 1, 3, 4, 8, 10, 13, 18], .clashSub [0, 2, 3, 5, 6, 10, 12, 15, 20], .split 4 [true], .clashSub [0, 1, 2, 7], .split 8 [false], .split 10 [false], .split 3 [false], .split 6 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 13, 15, 18, 23], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 15, 17, 20, 25], .clashSub [0, 2, 3, 5, 7, 8, 9, 10, 14, 16, 19, 24], .clashSub [0, 2, 4, 6, 7, 8, 13, 15, 18, 23], .clashSub [0, 1, 3, 5, 6, 7, 12, 14, 15, 16, 17, 22], .split 3 [false], .split 5 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 7, 10, 15], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 10, 13, 18], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20], .clashSub [0, 2, 4, 5, 8, 11, 16], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 15], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 12, 13], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 6, 10, 11, 12], .br [false, false], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 12, 13], .clashSub [0, 2, 3, 5, 6, 7, 8, 13, 14], .clashSub [0, 1, 2, 3], .split 0 [false], .split 3 [false], .split 14 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 8, 9, 10], .clashSub [0, 1, 3, 7], .clashSub [0, 1, 3, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 10, 11, 12], .clashSub [0, 1, 3, 9], .split 0 [false], .clashSub [0, 1, 3, 9, 10, 12, 13, 14], .clashSub [0, 1, 3, 5, 11, 12, 14, 15, 16], .clashSub [0, 1, 9, 10, 11, 12, 17, 18], .clashSub [0, 1, 8, 9, 10, 11, 16, 17], .clashSub [0, 1, 3, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f y x) (f z y))) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2085

/-!
## H2096
Law as stored: x = ((((y*z)*((y*x)*y))*(y*w))*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) & S(y,w,h3) => C(<<<h1,<h2,y>>,h3>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2117 (id H2096, kind mask)
-/
namespace Cert_H2096

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 0), (.var 5)), ((.var 1), (.var 3), (.var 6))], head := ((.node (.node (.node (.var 4) (.node (.var 5) (.var 1))) (.var 6)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.var 0)) (.var 1))) (.node (.var 1) (.var 3))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 1) (.var 0)) (.var 1))) (.opq (.var 1) (.var 3))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2, 3, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 5, 8], .split 2 [false], .clashSub [0, 1, 2, 3, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 9, 10, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6], .br [false, false], .clashSub [0, 1, 2, 3, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 7, 10, 11, 12], .clashSub [0, 1, 2, 3, 5, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 7, 10, 11, 12], .clashSub [0, 2, 3, 4, 5, 9, 12, 13, 14], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 8, 9], .clashSub [0, 1, 3, 5, 6, 7, 10, 11], .clashSub [0, 1, 2, 3, 5, 8, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 10, 11], .clashSub [0, 1, 3, 5, 6, 7, 9, 12, 13], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 8, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 10, 11], .clashSub [0, 1, 3, 5, 6, 7, 12, 13], .clashSub [0, 1, 2, 3, 5, 10, 11], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 12, 13], .clashSub [0, 1, 3, 5, 6, 7, 9, 14, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) (f (f y x) y)) (f y w)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2096

/-!
## H2101
Law as stored: x = ((y*(y*((y*x)*(z*y))))*x)*y
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) & S(h1,h2,h3) & S(y,h3,h4) => C(<<y,h4>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2122 (id H2101, kind mask)
-/
namespace Cert_H2101

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.var 1) (.var 6)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 1))))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.opq (.var 1) (.opq (.opq (.var 1) (.var 0)) (.opq (.var 2) (.var 1))))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [0, 1, 3, 5, 6], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [0, 1, 3, 5, 6], .clashSub [1, 2, 3, 7], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 3 [false], .split 6 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 8, 9], .clashSub [0, 1, 3, 7], .clashSub [0, 1, 3, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 10, 11], .clashSub [0, 1, 3, 9], .split 0 [false], .clashSub [0, 1, 3, 9, 10, 12, 13], .clashSub [0, 1, 3, 5, 11, 12, 14, 15], .clashSub [0, 1, 10, 11, 12, 14, 15], .clashSub [0, 1, 4, 5, 6, 9, 14], .clashSub [0, 1, 3, 5, 6], .split 4 [false], .split 7 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 8, 11, 16], .clashSub [0, 2, 3, 4, 6, 10, 13, 18], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 3, 4], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 6, 10, 13, 18], .clashSub [0, 2, 3, 4, 8, 12, 15, 20], .clashSub [0, 1, 3, 7], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 8, 12, 15, 20], .clashSub [0, 2, 3, 4, 6, 10, 14, 17, 22], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 10, 14, 17, 22], .split 1 [false], .clashSub [0, 1, 2, 15], .clashSub [0, 2, 3, 4, 17, 19, 20, 21, 22, 27], .split 5 [false], .clashSub [0, 1, 2, 7, 10, 15], .split 4 [false], .clashSub [0, 1, 2, 8], .clashSub [0, 2, 3, 4, 10, 12, 13, 14, 15, 20], .clashSub [0, 1, 8, 9, 10, 12, 13], .clashSub [0, 1, 4, 5, 6, 7, 12], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 3, 4, 5, 9, 10], .clashSub [0, 1, 2, 11, 12], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 11, 12], .clashSub [0, 1, 2, 3, 4, 5, 6, 11, 12], .clashSub [0, 1, 2, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y (f (f y x) (f z y)))) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2101

/-!
## H2105
Law as stored: x = y*(y*(x*((z*y)*(y*(z*y)))))
Program (stored text, orientation law): S(z,y,h1) & S(z,y,h2) => C(y,<y,<x,<h1,<y,h2>>>>,x)
Provenance: runs8/sweep/clause.jsonl:2126 (id H2105, kind mask)
-/
namespace Cert_H2105

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 3) (.node (.var 1) (.var 4))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.node (.var 2) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.var 2) (.var 1)) (.free (.var 1) (.opq (.var 2) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 3], .clashSub [1, 2, 4], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .clashSub [0, 1, 5, 7], .clashSub [1, 2, 6, 8], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 4, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f z y) (f y (f z y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2105

/-!
## H2110
Law as stored: x = y*(x*(y*(y*(z*(x*y)))))
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) => C(y,<x,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:2131 (id H2110, kind mask)
-/
namespace Cert_H2110

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .split 0 [false], .split 0 [true], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [1, 2, 3, 5, 7, 8, 9, 10], .clashSub [0, 1, 4, 6, 7, 8, 9], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 4, 5, 6], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f z (f x y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2110

/-!
## H2119
Law as stored: x = (((((y*(x*y))*z)*x)*y)*y)*(y*y)
Program (stored text, orientation law): S(x,y,h1) => C(<<<<<y,h1>,z>,x>,y>,y>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2140 (id H2119, kind mask)
-/
namespace Cert_H2119

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 3)) (.var 2)) (.var 0)) (.var 1)) (.var 1)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 1))) (.var 2)) (.var 0)) (.var 1)) (.var 1)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.opq (.var 0) (.var 1))) (.var 2)) (.var 0)) (.var 1)) (.var 1))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 4], .clashSub [0, 2, 5], .clashSub [1, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y (f x y)) z) x) y) y) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2119

/-!
## H2121
Law as stored: x = ((y*y)*((x*((z*x)*w))*x))*y
Program (stored text, orientation law): S(z,x,h1) & S(h1,w,h2) & S(x,h2,h3) => C(<<y,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2142 (id H2121, kind mask)
-/
namespace Cert_H2121

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 0), (.var 5), (.var 6))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.var 3))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.opq (.opq (.var 2) (.var 0)) (.var 3))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.var 3)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 7], .clashSub [0, 3, 4, 5, 6, 7, 8, 9], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 9], .clashSub [0, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 13], .clashSub [0, 2, 3, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y y) (f (f x (f (f z x) w)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2121

/-!
## H2128
Law as stored: x = y*((x*(z*(((y*x)*y)*x)))*y)
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) => C(y,<<x,<z,<h2,x>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2149 (id H2128, kind mask)
-/
namespace Cert_H2128

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 2) (.node (.var 4) (.var 0)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 2) (.free (.opq (.opq (.var 1) (.var 0)) (.var 1)) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clash, .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 7, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 7, 9, 10], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 6, 8, 10, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f z (f (f (f y x) y) x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2128

/-!
## H2132
Law as stored: x = (y*((y*(y*z))*x))*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<y,<h2,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2153 (id H2132, kind mask)
-/
namespace Cert_H2132

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.var 4) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [1, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f y z)) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2132

/-!
## H2133
Law as stored: x = y*((x*(((z*y)*(x*y))*(w*y)))*y)
Program (stored text, orientation law): S(z,y,h1) & S(x,y,h2) & S(w,y,h3) => C(y,<<x,<<h1,h2>,h3>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2154 (id H2133, kind mask)
-/
namespace Cert_H2133

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 0), (.var 1), (.var 5)), ((.var 3), (.var 1), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 4) (.var 5)) (.var 6))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 1))) (.node (.var 3) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.opq (.var 2) (.var 1)) (.opq (.var 0) (.var 1))) (.opq (.var 3) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [0, 1, 2, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [1, 2, 3, 4, 5, 9, 10], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [0, 1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4, 5, 9], .split 1 [false], .clashSub [0, 2, 3, 7, 8, 10, 11], .clashSub [0, 1, 4, 5, 6, 8, 9, 13], .clashSub [0, 1, 2, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2, 3, 5, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 5, 7, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [1, 2, 3, 4, 5, 9, 10], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 2, 4, 5, 7], .br [false, false], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4, 5, 9, 11], .split 1 [false], .clashSub [0, 2, 3, 7, 8, 10, 11, 13], .clashSub [0, 1, 4, 5, 6, 8, 9, 13, 15], .clashSub [0, 1, 2, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f (f z y) (f x y)) (f w y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2133

/-!
## H2135
Law as stored: x = (y*(((y*y)*(y*(z*w)))*x))*y
Program (stored text, orientation law): S(z,w,h1) & S(y,h1,h2) => C(<y,<<<y,y>,h2>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2156 (id H2135, kind mask)
-/
namespace Cert_H2135

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.var 5)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.var 2) (.var 3)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.opq (.var 2) (.var 3)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 3)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 4], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 6], .clashSub [0, 2, 3, 4, 7], .clashSub [0, 1, 2, 3, 8], .br [false, false], .clashSub [0, 6], .clashSub [0, 2, 3, 7], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 8], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 2, 3, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f (f y y) (f y (f z w))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2135

/-!
## H2139
Law as stored: x = (y*y)*(x*(x*(y*(z*(y*z)))))
Program (stored text, orientation law): S(y,z,h1) => C(<y,y>,<x,<x,<y,<z,h1>>>>,x)
Provenance: runs8/sweep/clause.jsonl:2160 (id H2139, kind mask)
-/
namespace Cert_H2139

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.var 1) (.var 1)), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.var 3))))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 2)))))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.free (.var 2) (.opq (.var 1) (.var 2))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [0, 4], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f x (f x (f y (f z (f y z))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2139

/-!
## H2141
Law as stored: x = y*(x*((((x*z)*x)*(y*y))*y))
Program (stored text, orientation law): S(x,z,h1) & S(h1,x,h2) => C(y,<x,<<h2,<y,y>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2162 (id H2141, kind mask)
-/
namespace Cert_H2141

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.node (.var 4) (.node (.var 1) (.var 1))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.node (.node (.var 0) (.var 2)) (.var 0)) (.node (.var 1) (.var 1))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.free (.opq (.opq (.var 0) (.var 2)) (.var 0)) (.free (.var 1) (.var 1))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 0))))]
def I : List Ins := [.nobr, .nobr, .clash, .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clash, .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f (f (f x z) x) (f y y)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2141

/-!
## H2143
Law as stored: x = y*(y*(((x*y)*((x*z)*(x*x)))*y))
Program (stored text, orientation law): S(x,y,h1) & S(x,z,h2) => C(y,<y,<<h1,<h2,<x,x>>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2163 (id H2143, kind mask)
-/
namespace Cert_H2143

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 3) (.node (.var 4) (.node (.var 0) (.var 0)))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 0)))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.var 0) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.free (.var 0) (.var 0)))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 6], .clashSub [1, 2, 3, 7], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2, 8], .clashSub [1, 2, 3, 9], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [1, 2, 3, 7, 9], .clashSub [0, 1], .clashSub [1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [1, 2, 3, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f x y) (f (f x z) (f x x))) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2143

/-!
## H2149
Law as stored: x = (((y*(x*(z*y)))*y)*x)*y
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) & S(y,h2,h3) => C(<<h3,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2169 (id H2149, kind mask)
-/
namespace Cert_H2149

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 1)))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 0) (.opq (.var 2) (.var 1)))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 7, 8, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f x (f z y))) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2149

/-!
## H2151
Law as stored: x = ((y*((x*((y*x)*z))*x))*y)*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) & S(x,h2,h3) => C(<<y,<h3,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2171 (id H2151, kind mask)
-/
namespace Cert_H2151

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.var 1) (.node (.var 5) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 0)) (.var 2))) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.opq (.var 0) (.opq (.opq (.var 1) (.var 0)) (.var 2))) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.node (.var 1) (.var 0)) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4], .clash, .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 5, 7], .clashSub [0, 2, 3, 6, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 9], .clashSub [0, 2, 3, 8, 10], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 10, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f x (f (f y x) z)) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2151

/-!
## H2153
Law as stored: x = (((y*z)*((x*x)*y))*(y*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<<h1,<<x,x>,y>>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:2173 (id H2153, kind mask)
-/
namespace Cert_H2153

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.var 3) (.node (.node (.var 0) (.var 0)) (.var 1))) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 0)) (.var 1))) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 0) (.var 0)) (.var 1))) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [0, 2, 3, 4, 5, 6, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 9], .clashSub [0, 2, 3, 4, 5, 6, 8, 11], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 3, 5, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) (f (f x x) y)) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2153

#print axioms Cert_H2083.model
#print axioms Cert_H2085.model
#print axioms Cert_H2096.model
#print axioms Cert_H2101.model
#print axioms Cert_H2105.model
#print axioms Cert_H2110.model
#print axioms Cert_H2119.model
#print axioms Cert_H2121.model
#print axioms Cert_H2128.model
#print axioms Cert_H2132.model
#print axioms Cert_H2133.model
#print axioms Cert_H2135.model
#print axioms Cert_H2139.model
#print axioms Cert_H2141.model
#print axioms Cert_H2143.model
#print axioms Cert_H2149.model
#print axioms Cert_H2151.model
#print axioms Cert_H2153.model

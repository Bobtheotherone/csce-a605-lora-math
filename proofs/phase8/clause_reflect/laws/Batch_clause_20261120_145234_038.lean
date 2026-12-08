import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145234_038
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H3070
Law as stored: x = ((y*z)*(((x*(x*y))*x)*y))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) & S(x,h2,h3) => C(<h1,<<h3,x>,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3074 (id H3070, kind mask)
-/
namespace Cert_H3070

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.var 3) (.node (.node (.var 5) (.var 0)) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 0)) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.opq (.var 0) (.opq (.var 0) (.var 1))) (.var 0)) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 2, 3, 4, 5, 9], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 2, 3, 4, 5, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 11], .clashSub [0, 2, 3, 4, 5, 13], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f (f x (f x y)) x) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3070

/-!
## H3075
Law as stored: x = (y*((((z*x)*z)*y)*x))*y
Program (stored text, orientation law): S(z,x,h1) & S(h1,z,h2) & S(h2,y,h3) => C(<y,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3079 (id H3075, kind mask)
-/
namespace Cert_H3075

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 2) (.var 0)) (.var 2)) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.opq (.opq (.var 2) (.var 0)) (.var 2)) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 2)))), (.var (.opq (.node (.node (.node (.var 2) (.var 0)) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clash, .clashSub [0, 1, 2, 3], .split 5 [false], .clashSub [0, 4, 6, 7], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 8, 9, 10, 11, 13, 14], .clashSub [0, 2, 3, 7, 8, 13, 15, 16], .split 0 [false], .clashSub [0, 1, 3, 7, 8, 9, 13, 15, 16], .clashSub [0, 1, 3, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 10, 11, 12, 13, 15, 16], .clashSub [0, 2, 3, 9, 10, 15, 17, 18], .split 0 [false], .clashSub [0, 1, 3, 9, 10, 11, 15, 17, 18], .clashSub [0, 1, 3, 5], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 10, 11, 12, 13, 15, 16], .clashSub [0, 2, 3, 9, 10, 15, 17, 18], .split 0 [false], .clashSub [0, 1, 3, 9, 10, 11, 15, 17, 18], .clashSub [0, 1, 3, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9, 10, 12, 13, 14, 15, 17, 18], .clashSub [0, 2, 3, 11, 12, 17, 19, 20], .split 0 [false], .clashSub [0, 1, 3, 11, 12, 13, 17, 19, 20], .clashSub [0, 1, 3, 5], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 10, 11, 12, 13, 15, 16], .clashSub [0, 2, 3, 9, 10, 15, 17, 18], .split 0 [false], .clashSub [0, 1, 3, 9, 10, 11, 15, 17, 18], .clashSub [0, 1, 3, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9, 10, 12, 13, 14, 15, 17, 18], .clashSub [0, 2, 3, 11, 12, 17, 19, 20], .split 0 [false], .clashSub [0, 1, 3, 11, 12, 13, 17, 19, 20], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14], .clashSub [0, 1, 3, 5], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 4, 5, 6, 7, 9], .br [false, true], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3], .split 8 [false], .clashSub [0, 1, 2, 3, 4, 6, 8, 9], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 7, 8, 9, 10, 12, 13, 14, 15], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 14, 16, 17, 18], .clashSub [0, 2, 3, 4, 5, 16, 18, 19, 20], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 13, 14, 15, 16, 18, 19, 20, 21], .clashSub [0, 1, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 9, 10, 11, 12, 14, 15, 16, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 16, 18, 19, 20], .clashSub [0, 2, 3, 4, 6, 7, 8, 10, 11, 15, 16, 17, 18, 20, 22, 23], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 15, 16, 17, 18, 20, 21, 22, 23], .clashSub [0, 1, 3, 5], .split 0 [false], .split 2 [false], .clashSub [0, 1, 9, 10, 11, 12, 14, 15, 16, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 16, 18, 19, 20], .clashSub [0, 2, 3, 4, 5, 18, 20, 21, 22], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 15, 16, 17, 18, 20, 21, 22, 23], .clashSub [0, 1, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 11, 12, 13, 14, 16, 17, 18, 19], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 18, 20, 21, 22], .clashSub [0, 2, 3, 4, 6, 7, 8, 10, 12, 13, 17, 18, 19, 20, 22, 24, 25], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10, 12, 13, 17, 18, 19, 20, 22, 23, 24, 25], .clashSub [0, 1, 3, 5], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 9, 10, 11, 12, 14, 15, 16, 17], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 16, 18, 19, 20], .clashSub [0, 2, 3, 4, 5, 18, 20, 21, 22], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 15, 16, 17, 18, 20, 21, 22, 23], .clashSub [0, 1, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 14, 16, 17, 18, 19], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 18, 20, 21, 22], .clashSub [0, 2, 3, 4, 5, 20, 22, 23, 24], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 18, 19, 20, 22, 23, 24, 25], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f z x) z) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3075

/-!
## H3078
Law as stored: x = (y*y)*((x*(z*((y*y)*x)))*y)
Program (stored text, orientation law): S(<y,y>,x,h1) & S(z,h1,h2) => C(<y,y>,<<x,h2>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3082 (id H3078, kind mask)
-/
namespace Cert_H3078

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.var 4)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.node (.node (.var 1) (.var 1)) (.var 0)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 2) (.opq (.free (.var 1) (.var 1)) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.node (.var 1) (.var 1)) (.var 0)))))]
def I : List Ins := [.split 0 [false], .split 0 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .split 2 [false], .split 2 [false], .clashSub [0, 1, 6, 7, 9], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 13], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 15], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 14], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 8], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 2, 3, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f z (f (f y y) x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3078

/-!
## H3079
Law as stored: x = y*((y*(x*y))*(x*((x*y)*(z*y))))
Program (stored text, orientation law): S(x,y,h1) & S(x,y,h2) & S(z,y,h3) => C(y,<<y,h1>,<x,<h2,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:3083 (id H3079, kind mask)
-/
namespace Cert_H3079

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 2), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 1) (.var 3)) (.node (.var 0) (.node (.var 4) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 1) (.node (.var 0) (.var 1))) (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 1) (.opq (.var 0) (.var 1))) (.free (.var 0) (.free (.opq (.var 0) (.var 1)) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [0, 1, 3, 4, 5], .br [false, true], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3, 6], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 11], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 8], .clashSub [1, 2, 3, 5, 6, 7, 10], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 10], .clashSub [1, 2, 4, 5, 7, 8, 9, 12], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 4, 7], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 7, 10], .clashSub [0, 1, 3, 5, 6, 7, 9, 12], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 9, 12], .clashSub [1, 2, 4, 5, 7, 8, 9, 11, 14], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 2, 4], .clashSub [0, 1, 2, 4], .br [true, false], .clashSub [0, 2, 4], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 8, 10], .clashSub [1, 2, 3, 4, 5, 10, 12], .split 1 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 10, 12], .clashSub [1, 2, 3, 4, 5, 6, 7, 13, 14], .clashSub [1, 2, 3, 4, 5, 6, 12, 13], .clashSub [0, 1, 2, 8, 10, 11], .clashSub [0, 1, 2, 4, 9, 11], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 12, 14], .clashSub [1, 2, 3, 5, 6, 7, 9, 14, 16], .clashSub [0, 1, 4, 5, 6, 8, 13, 15], .clashSub [0, 1, 2, 10, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f y (f x y)) (f x (f (f x y) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3079

/-!
## H3087
Law as stored: x = y*(y*((x*(z*x))*(y*y)))
Program (stored text, orientation law): S(z,x,h1) => C(y,<y,<<x,h1>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:3091 (id H3087, kind mask)
-/
namespace Cert_H3087

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.var 3)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x (f z x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3087

/-!
## H3097
Law as stored: x = ((((y*(z*(w*x)))*y)*x)*y)*y
Program (stored text, orientation law): S(w,x,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<<<h3,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3101 (id H3097, kind mask)
-/
namespace Cert_H3097

def P : Program := [{ prem := [((.var 3), (.var 0), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 6) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 0)))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.opq (.var 3) (.var 0)))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 0))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f z (f w x))) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3097

/-!
## H3099
Law as stored: x = y*(x*(y*(y*((z*y)*y))))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(y,<x,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:3103 (id H3099, kind mask)
-/
namespace Cert_H3099

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 2) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f z y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3099

/-!
## H3103
Law as stored: x = (((y*y)*(z*w))*(y*((x*y)*x)))*y
Program (stored text, orientation law): S(z,w,h1) & S(x,y,h2) => C(<<<y,y>,h1>,<y,<h2,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3107 (id H3103, kind mask)
-/
namespace Cert_H3103

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 4)) (.node (.var 1) (.node (.var 5) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 3))) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 3))) (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 5, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 7, 9], .clashSub [0, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 5, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 7, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) (f z w)) (f y (f (f x y) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3103

/-!
## H3114
Law as stored: x = y*(y*((((z*y)*y)*(x*x))*y))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(y,<y,<<h2,<x,x>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3116 (id H3114, kind mask)
-/
namespace Cert_H3114

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 4) (.node (.var 0) (.var 0))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.opq (.var 2) (.var 1)) (.var 1)) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5, 6, 7, 9], .clashSub [1, 2, 3, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f (f z y) y) (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3114

/-!
## H3117
Law as stored: x = (y*y)*((x*(x*(z*z)))*(w*z))
Program (stored text, orientation law): S(w,z,h1) => C(<y,y>,<<x,<x,<z,z>>>,h1>,x)
Provenance: runs8/sweep/clause.jsonl:3119 (id H3117, kind mask)
-/
namespace Cert_H3117

def P : Program := [{ prem := [((.var 3), (.var 2), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.node (.var 0) (.node (.var 2) (.var 2)))) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 0) (.node (.var 2) (.var 2)))) (.node (.var 3) (.var 2))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.free (.var 0) (.free (.var 2) (.var 2)))) (.opq (.var 3) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 2))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2], .nobr, .clashSub [0, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y y) (f (f x (f x (f z z))) (f w z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3117

/-!
## H3118
Law as stored: x = ((((y*y)*(y*z))*y)*(x*x))*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<<y,y>,h1>,y>,<x,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3120 (id H3118, kind mask)
-/
namespace Cert_H3118

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 1)) (.node (.var 0) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 2))) (.var 1)) (.free (.var 0) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 3], .clashSub [0, 2, 4], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 5], .clashSub [0, 2, 6], .clashSub [0, 1], .clashSub [0, 3, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f y z)) y) (f x x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3118

/-!
## H3120
Law as stored: x = y*((x*((y*(x*y))*x))*((z*y)*y))
Program (stored text, orientation law): S(x,y,h1) & S(z,y,h2) & S(h2,y,h3) => C(y,<<x,<<y,h1>,x>>,h3>,x)
Provenance: runs8/sweep/clause.jsonl:3122 (id H3120, kind mask)
-/
namespace Cert_H3120

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 1) (.var 3)) (.var 0))) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.node (.var 0) (.var 1))) (.var 0))) (.node (.node (.var 2) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.var 1) (.opq (.var 0) (.var 1))) (.var 0))) (.opq (.opq (.var 2) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clash, .clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 4, 8, 9, 10], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 4, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y (f x y)) x)) (f (f z y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3120

/-!
## H3121
Law as stored: x = (((((y*x)*z)*y)*((x*x)*w))*y)*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) => C(<<<h2,y>,<<x,x>,w>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3123 (id H3121, kind mask)
-/
namespace Cert_H3121

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.var 1)) (.free (.free (.var 0) (.var 0)) (.var 3))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 2], .clash, .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 9, 10, 11], .clashSub [0, 1, 3, 4, 5, 8], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6, 8], .clashSub [0, 1, 2, 5, 6, 7, 9], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 4, 8, 9], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 5, 6, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f (f y x) z) y) (f (f x x) w)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3121

/-!
## H3123
Law as stored: x = y*(y*(x*((x*y)*((x*z)*(y*y)))))
Program (stored text, orientation law): S(x,y,h1) & S(x,z,h2) => C(y,<y,<x,<h1,<h2,<y,y>>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3125 (id H3123, kind mask)
-/
namespace Cert_H3123

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 3) (.node (.var 4) (.node (.var 1) (.var 1)))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.var 0) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.free (.var 1) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.nobr, .nobr, .clash, .clashSub [1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f x y) (f (f x z) (f y y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3123

/-!
## H3127
Law as stored: x = y*((x*(((z*w)*w)*x))*(y*y))
Program (stored text, orientation law): S(z,w,h1) & S(h1,w,h2) & S(h2,x,h3) => C(y,<<x,h3>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3129 (id H3127, kind mask)
-/
namespace Cert_H3127

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 5), (.var 0), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 6)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 3)) (.var 3)) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.opq (.var 2) (.var 3)) (.var 3)) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 3)))), (.var (.opq (.node (.node (.node (.var 2) (.var 3)) (.var 3)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f (f z w) w) x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3127

/-!
## H3128
Law as stored: x = ((((y*z)*(y*y))*y)*((y*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,<y,y>>,y>,<<y,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3130 (id H3128, kind mask)
-/
namespace Cert_H3128

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.node (.var 1) (.var 1))) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 1))) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.free (.var 1) (.var 1))) (.var 1)) (.free (.free (.var 1) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clash, .clashSub [0, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 5], .clashSub [0, 4, 5, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 5], .clashSub [0, 4, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f y y)) y) (f (f y y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3128

/-!
## H3134
Law as stored: x = y*((x*(y*x))*(z*(y*(y*(y*y)))))
Program (stored text, orientation law): S(y,x,h1) => C(y,<<x,h1>,<z,<y,<y,<y,y>>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3136 (id H3134, kind mask)
-/
namespace Cert_H3134

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.var 2) (.node (.var 1) (.node (.var 1) (.node (.var 1) (.var 1)))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 2) (.node (.var 1) (.node (.var 1) (.node (.var 1) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.free (.var 2) (.free (.var 1) (.free (.var 1) (.free (.var 1) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y x)) (f z (f y (f y (f y y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3134

#print axioms Cert_H3070.model
#print axioms Cert_H3075.model
#print axioms Cert_H3078.model
#print axioms Cert_H3079.model
#print axioms Cert_H3087.model
#print axioms Cert_H3097.model
#print axioms Cert_H3099.model
#print axioms Cert_H3103.model
#print axioms Cert_H3114.model
#print axioms Cert_H3117.model
#print axioms Cert_H3118.model
#print axioms Cert_H3120.model
#print axioms Cert_H3121.model
#print axioms Cert_H3123.model
#print axioms Cert_H3127.model
#print axioms Cert_H3128.model
#print axioms Cert_H3134.model

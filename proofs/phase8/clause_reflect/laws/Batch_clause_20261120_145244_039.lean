import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145244_039
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H3136
Law as stored: x = ((y*(x*z))*(((y*x)*y)*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(y,x,h3) => C(<h2,<<h3,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3138 (id H3136, kind mask)
-/
namespace Cert_H3136

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.var 4) (.node (.node (.var 5) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3], .split 2 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 7, 8], .br [false, true], .clashSub [0, 1, 2, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 2, 3], .split 2 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 7, 8, 9], .br [false, true], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f x z)) (f (f (f y x) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3136

/-!
## H3142
Law as stored: x = (y*y)*((z*y)*((x*(w*x))*(y*y)))
Program (stored text, orientation law): S(z,y,h1) & S(w,x,h2) => C(<y,y>,<h1,<<x,h2>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:3144 (id H3142, kind mask)
-/
namespace Cert_H3142

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 0), (.var 5))], head := ((.node (.var 1) (.var 1)), (.node (.var 4) (.node (.node (.var 0) (.var 5)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.var 1)) (.node (.node (.var 0) (.node (.var 3) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.opq (.var 2) (.var 1)) (.free (.free (.var 0) (.opq (.var 3) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 3) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 3, 4], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 3, 4, 6], .clashSub [0, 1, 2, 8, 9], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 3, 4], .clashSub [0, 1, 2, 6, 8, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 3, 4, 6], .clashSub [0, 1, 2, 8, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y y) (f (f z y) (f (f x (f w x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3142

/-!
## H3146
Law as stored: x = (y*(z*y))*(((((x*y)*x)*y)*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(x,y,h2) & S(h2,x,h3) => C(<y,h1>,<<<h3,y>,x>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3148 (id H3146, kind mask)
-/
namespace Cert_H3146

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.node (.var 1) (.var 3)), (.node (.node (.node (.var 5) (.var 1)) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.var 1)) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.free (.free (.opq (.opq (.var 0) (.var 1)) (.var 0)) (.var 1)) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .br [false, true], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .split 3 [true], .clashSub [0, 3, 5], .split 5 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 10, 12], .clashSub [1, 2, 3, 6, 8, 12, 14], .clashSub [0, 1, 3], .split 2 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 8, 12, 14], .clashSub [1, 2, 3, 8, 10, 14, 16], .clashSub [0, 1, 3, 4, 9, 13, 15], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 6, 8, 12, 14], .clashSub [1, 2, 3, 8, 10, 14, 16], .clashSub [0, 1, 3], .split 2 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 8, 10, 14, 16], .clashSub [1, 2, 3, 10, 12, 16, 18], .clashSub [0, 1, 3, 4, 11, 15, 17], .clashSub [1, 2, 4, 8, 10], .clashSub [0, 1, 2, 4], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .br [false, true], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .split 3 [true], .clashSub [0, 3, 5], .split 5 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 10, 12], .clashSub [1, 2, 3, 6, 8, 12, 14], .clashSub [0, 1, 3], .split 2 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 8, 12, 14], .clashSub [1, 2, 3, 8, 10, 14, 16], .clashSub [0, 1, 3, 4, 9, 13, 15], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 6, 8, 12, 14], .clashSub [1, 2, 3, 8, 10, 14, 16], .clashSub [0, 1, 3], .split 2 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 8, 10, 14, 16], .clashSub [1, 2, 3, 10, 12, 16, 18], .clashSub [0, 1, 3, 4, 11, 15, 17], .clashSub [1, 2, 4, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z y)) (f (f (f (f (f x y) x) y) x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3146

/-!
## H3150
Law as stored: x = y*((x*((z*x)*x))*(y*y))
Program (stored text, orientation law): S(z,x,h1) & S(h1,x,h2) => C(y,<<x,h2>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3152 (id H3150, kind mask)
-/
namespace Cert_H3150

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 0)) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z x) x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3150

/-!
## H3153
Law as stored: x = y*((x*(((z*y)*y)*x))*(y*y))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) & S(h2,x,h3) => C(y,<<x,h3>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3155 (id H3153, kind mask)
-/
namespace Cert_H3153

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.opq (.var 2) (.var 1)) (.var 1)) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 10], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z y) y) x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3153

/-!
## H3154
Law as stored: x = y*(x*(y*(((x*z)*x)*y)))
Program (stored text, orientation law): S(x,z,h1) & S(h1,x,h2) & S(h2,y,h3) => C(y,<x,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:3156 (id H3154, kind mask)
-/
namespace Cert_H3154

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.node (.var 0) (.var 2)) (.var 0)) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.opq (.var 0) (.var 2)) (.var 0)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 0)))), (.var (.opq (.node (.node (.node (.var 0) (.var 2)) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 4, 5, 7, 8, 9, 11], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 4, 5, 7, 8, 9, 11], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 4, 5, 7, 8, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f (f x z) x) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3154

/-!
## H3158
Law as stored: x = (((((y*x)*z)*((y*x)*y))*y)*x)*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) & S(y,x,h3) => C(<<<h2,<h3,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3160 (id H3158, kind mask)
-/
namespace Cert_H3158

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.node (.node (.var 4) (.node (.var 5) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.free (.opq (.var 1) (.var 0)) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 4], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [0, 1, 4], .br [false, true], .clashSub [0, 1, 6], .clashSub [0, 1, 2, 4, 5], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 6], .br [false, false], .br [true, false], .clashSub [0, 2, 3], .clashSub [0, 1, 6, 7], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 7, 8, 9], .clashSub [0, 1, 2, 3, 4, 10, 11], .br [true, false], .clashSub [0, 4, 5], .clashSub [0, 1, 8, 9], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 7, 8, 10, 11], .clashSub [0, 2, 3, 4, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) z) (f (f y x) y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3158

/-!
## H3159
Law as stored: x = y*((x*((z*((x*y)*(w*y)))*y))*y)
Program (stored text, orientation law): S(x,y,h1) & S(w,y,h2) & S(<z,<h1,h2>>,y,h3) => C(y,<<x,h3>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3161 (id H3159, kind mask)
-/
namespace Cert_H3159

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 4)), ((.var 3), (.var 1), (.var 5)), ((.node (.var 2) (.node (.var 4) (.var 5))), (.var 1), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 6)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.node (.var 0) (.var 1)) (.node (.var 3) (.var 1)))) (.var 1))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.free (.var 2) (.free (.opq (.var 0) (.var 1)) (.opq (.var 3) (.var 1)))) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 3) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.node (.node (.var 0) (.var 1)) (.node (.var 3) (.var 1)))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .split 2 [false], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 7, 8, 9, 10], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4, 5], .split 2 [false], .split 2 [false], .split 3 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 9, 10], .clashSub [1, 2, 3, 4, 5, 7, 8, 11, 12], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [1, 2, 4, 5, 6, 8, 9], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 4, 5, 6, 7, 11], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .split 1 [false], .clashSub [0, 3, 4, 5, 6, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 6, 7, 9], .br [false, true], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 8, 9], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 5, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 6, 7, 9], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 14], .br [false, false], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 10, 11], .clashSub [0, 1, 2, 3, 4, 5, 6, 10, 11, 12], .clashSub [0, 1, 2, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f z (f (f x y) (f w y))) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3159

/-!
## H3165
Law as stored: x = (((y*(((y*z)*y)*w))*y)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(<h1,y>,w,h2) => C(<<<y,h2>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3167 (id H3165, kind mask)
-/
namespace Cert_H3165

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.node (.var 4) (.var 1)), (.var 3), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 5)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 3))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.opq (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 3))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 3))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y (f (f (f y z) y) w)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3165

/-!
## H3167
Law as stored: x = ((((y*(y*z))*y)*x)*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<<h2,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3169 (id H3167, kind mask)
-/
namespace Cert_H3167

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 2, 3], .clashSub [0, 2, 3], .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f y z)) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3167

/-!
## H3168
Law as stored: x = y*((x*(z*((y*y)*x)))*y)
Program (stored text, orientation law): S(<y,y>,x,h1) & S(z,h1,h2) => C(y,<<x,h2>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3170 (id H3168, kind mask)
-/
namespace Cert_H3168

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.node (.node (.var 1) (.var 1)) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 2) (.opq (.free (.var 1) (.var 1)) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.node (.var 1) (.var 1)) (.var 0)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clash, .split 2 [false], .split 2 [false], .clashSub [0, 1, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f z (f (f y y) x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3168

/-!
## H3174
Law as stored: x = y*((x*((z*(x*w))*x))*((y*y)*y))
Program (stored text, orientation law): S(x,w,h1) & S(z,h1,h2) & S(h2,x,h3) => C(y,<<x,h3>,<<y,y>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3176 (id H3174, kind mask)
-/
namespace Cert_H3174

def P : Program := [{ prem := [((.var 0), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 5), (.var 0), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 6)) (.node (.node (.var 1) (.var 1)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 0) (.var 3))) (.var 0))) (.node (.node (.var 1) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.opq (.var 0) (.var 3))) (.var 0))) (.free (.free (.var 1) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 3)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 3))))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 3))) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8, 10], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f z (f x w)) x)) (f (f y y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3174

/-!
## H3181
Law as stored: x = ((y*y)*((x*((z*w)*y))*x))*y
Program (stored text, orientation law): S(z,w,h1) & S(h1,y,h2) & S(x,h2,h3) => C(<<y,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3183 (id H3181, kind mask)
-/
namespace Cert_H3181

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5)), ((.var 0), (.var 5), (.var 6))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 2) (.var 3)) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.opq (.opq (.var 2) (.var 3)) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.node (.var 2) (.var 3)) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 8], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 10], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 13], .clashSub [0, 2, 3, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y y) (f (f x (f (f z w) y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3181

/-!
## H3185
Law as stored: x = y*((x*((z*y)*x))*(y*(w*y)))
Program (stored text, orientation law): S(z,y,h1) & S(h1,x,h2) & S(w,y,h3) => C(y,<<x,h2>,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:3187 (id H3185, kind mask)
-/
namespace Cert_H3185

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 4), (.var 0), (.var 5)), ((.var 3), (.var 1), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.node (.var 1) (.var 6))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.var 0))) (.node (.var 1) (.node (.var 3) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 1)) (.var 0))) (.free (.var 1) (.opq (.var 3) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 0)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clash, .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 9, 10, 11], .clashSub [0, 1, 3, 7, 8, 9, 11, 12, 13], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10], .clashSub [0, 1, 4, 5, 7, 8, 10, 11, 12], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 9, 11, 12, 13], .clashSub [0, 1, 3, 7, 8, 9, 11, 13, 14, 15], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10], .clashSub [0, 1, 4, 5, 7, 8, 10, 11, 12], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4, 6, 7, 8], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13], .clashSub [1, 2, 3, 4, 6, 8, 9, 10], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [1, 2, 3, 5, 6, 8, 9, 10], .split 0 [false], .clashSub [0, 2, 3, 7, 8, 9, 10, 11, 12, 13, 15], .clashSub [1, 2, 3, 4, 7, 8, 10, 11, 12], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4, 6, 7, 8], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 15], .clashSub [1, 2, 3, 4, 6, 8, 9, 10], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [1, 2, 3, 5, 6, 8, 9, 10], .split 0 [false], .clashSub [0, 2, 3, 7, 8, 9, 10, 11, 13, 14, 15, 17], .clashSub [1, 2, 3, 4, 7, 8, 10, 11, 12], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6, 8, 9, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f z y) x)) (f y (f w y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3185

/-!
## H3186
Law as stored: x = (y*((((x*y)*(x*x))*(y*z))*x))*y
Program (stored text, orientation law): S(x,y,h1) & S(y,z,h2) => C(<y,<<<h1,<x,x>>,h2>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3188 (id H3186, kind mask)
-/
namespace Cert_H3186

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.node (.node (.var 3) (.node (.var 0) (.var 0))) (.var 4)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.var 0))) (.node (.var 1) (.var 2))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.opq (.var 0) (.var 1)) (.free (.var 0) (.var 0))) (.opq (.var 1) (.var 2))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clash, .br [false, false], .clashSub [0, 3, 4], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [0, 5, 6], .clashSub [0, 1, 2, 6, 8], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 3, 4], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 5, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f x y) (f x x)) (f y z)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3186

/-!
## H3187
Law as stored: x = ((y*((x*((y*z)*y))*x))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(x,<h1,y>,h2) => C(<<y,<h2,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3189 (id H3187, kind mask)
-/
namespace Cert_H3187

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.node (.var 3) (.var 1)), (.var 4))], head := ((.node (.node (.var 1) (.node (.var 4) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.var 1))) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.opq (.var 0) (.free (.opq (.var 1) (.var 2)) (.var 1))) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.var 1)))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f x (f (f y z) y)) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3187

/-!
## H3188
Law as stored: x = (((y*((y*(y*z))*w))*y)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(h2,w,h3) => C(<<<y,h3>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3190 (id H3188, kind mask)
-/
namespace Cert_H3188

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 5), (.var 3), (.var 6))], head := ((.node (.node (.node (.var 1) (.var 6)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 3))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.opq (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 3))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 6, 8], .clashSub [0, 2, 3, 4, 6, 8, 10], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 8, 10], .clashSub [0, 2, 3, 4, 6, 8, 10, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 8, 10, 12], .clashSub [0, 2, 3, 4, 5, 6, 8, 10, 12, 14], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 2, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y (f (f y (f y z)) w)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3188

/-!
## H3190
Law as stored: x = (y*(z*(y*y)))*((x*(y*x))*y)
Program (stored text, orientation law): S(y,x,h1) => C(<y,<z,<y,y>>>,<<x,h1>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3192 (id H3190, kind mask)
-/
namespace Cert_H3190

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 1)))), (.node (.node (.var 0) (.var 3)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 1)))) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 2) (.free (.var 1) (.var 1))))
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 2, 3], .clashSub [0, 1, 4, 5], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z (f y y))) (f (f x (f y x)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3190

#print axioms Cert_H3136.model
#print axioms Cert_H3142.model
#print axioms Cert_H3146.model
#print axioms Cert_H3150.model
#print axioms Cert_H3153.model
#print axioms Cert_H3154.model
#print axioms Cert_H3158.model
#print axioms Cert_H3159.model
#print axioms Cert_H3165.model
#print axioms Cert_H3167.model
#print axioms Cert_H3168.model
#print axioms Cert_H3174.model
#print axioms Cert_H3181.model
#print axioms Cert_H3185.model
#print axioms Cert_H3186.model
#print axioms Cert_H3187.model
#print axioms Cert_H3188.model
#print axioms Cert_H3190.model

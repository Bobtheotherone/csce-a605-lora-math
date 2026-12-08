import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145304_041
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H3274
Law as stored: x = (((y*y)*(y*y))*((x*z)*x))*y
Program (stored text, orientation law): S(x,z,h1) => C(<<<y,y>,<y,y>>,<h1,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3275 (id H3274, kind mask)
-/
namespace Cert_H3274

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 1))) (.node (.var 3) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.free (.var 1) (.var 1))) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .clashSub [0, 1], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 5], .clashSub [0, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 7], .clashSub [0, 3, 4, 5, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f y y)) (f (f x z) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3274

/-!
## H3279
Law as stored: x = y*(x*((y*y)*((z*x)*(x*y))))
Program (stored text, orientation law): S(z,x,h1) & S(x,y,h2) & S(h1,h2,h3) => C(y,<x,<<y,y>,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:3280 (id H3279, kind mask)
-/
namespace Cert_H3279

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.var 0)) (.node (.var 0) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.free (.var 1) (.var 1)) (.opq (.opq (.var 2) (.var 0)) (.opq (.var 0) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 4, 5, 6, 7], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10], .clashSub [1, 2, 4, 5, 8, 9, 10, 11, 12], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 8, 9, 11], .clashSub [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13], .clashSub [1, 2, 4, 5, 10, 11, 12, 13, 14], .clash, .clashSub [0, 1, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3, 5, 7], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 10], .clashSub [1, 2, 3, 5, 6, 7, 8, 10, 12], .clashSub [0, 1, 4, 5, 6, 8, 9, 10, 11], .clashSub [0, 1, 2, 4, 5, 7, 9], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10, 12], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 12, 14], .clashSub [0, 1, 4, 5, 6, 8, 9, 11, 13], .br [false, false], .br [false, false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 1, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 3, 5, 7], .split 4 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 11], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 13], .clashSub [0, 1, 6, 7, 8, 9, 11], .clashSub [0, 1, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3, 5, 9], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [0, 1, 2, 4, 5, 7, 11], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10, 14], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 12, 16], .clashSub [0, 1, 4, 5, 6, 8, 9, 11, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f y y) (f (f z x) (f x y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3279

/-!
## H3281
Law as stored: x = ((((y*(((z*y)*z)*w))*x)*y)*y)*y
Program (stored text, orientation law): S(z,y,h1) => C(<<<<y,<<h1,z>,w>>,x>,y>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3282 (id H3281, kind mask)
-/
namespace Cert_H3281

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.node (.node (.var 4) (.var 2)) (.var 3))) (.var 0)) (.var 1)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 1)) (.var 2)) (.var 3))) (.var 0)) (.var 1)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.free (.free (.opq (.var 2) (.var 1)) (.var 2)) (.var 3))) (.var 0)) (.var 1)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 2, 3], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f (f (f z y) z) w)) x) y) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3281

/-!
## H3283
Law as stored: x = (((y*z)*y)*(((x*y)*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) & S(h2,y,h3) => C(<<h1,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3284 (id H3283, kind mask)
-/
namespace Cert_H3283

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.node (.var 3) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.opq (.opq (.var 0) (.var 1)) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 1, 3, 4, 5, 6, 7, 9], .clashSub [0, 1, 3, 4, 5, 6, 8], .split 1 [false], .split 1 [false], .clashSub [0, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .split 1 [false], .clashSub [0, 2, 3, 4, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 9, 10, 11], .clashSub [0, 1, 3, 4, 5, 8, 9, 10], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 8, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 5, 6, 7], .split 1 [false], .split 1 [false], .clashSub [0, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 7, 8, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) y) (f (f (f x y) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3283

/-!
## H3285
Law as stored: x = y*((x*(((z*y)*y)*(x*y)))*y)
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) & S(x,y,h3) => C(y,<<x,<h2,h3>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3286 (id H3285, kind mask)
-/
namespace Cert_H3285

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 4) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.node (.var 0) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.opq (.var 2) (.var 1)) (.var 1)) (.opq (.var 0) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 7, 8], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 5, 6], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 5, 6], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 4, 5, 7], .split 1 [false], .clashSub [0, 2, 3, 4, 6, 7, 9], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 14], .clashSub [0, 1, 2, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z y) y) (f x y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3285

/-!
## H3293
Law as stored: x = y*((x*((x*y)*x))*(z*(y*y)))
Program (stored text, orientation law): S(x,y,h1) & S(h1,x,h2) => C(y,<<x,h2>,<z,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:3294 (id H3293, kind mask)
-/
namespace Cert_H3293

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 2) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.var 0))) (.node (.var 2) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 0) (.var 1)) (.var 0))) (.free (.var 2) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 7, 8], .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 7, 8], .split 2 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 10], .clashSub [1, 2, 4, 5, 6, 7, 8, 11, 12], .clashSub [0, 1, 3, 4, 5, 6, 7, 10, 11], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3, 6, 7, 8, 9, 10], .clashSub [1, 2, 4, 5, 8, 9, 10, 11, 12], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f x y) x)) (f z (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3293

/-!
## H3298
Law as stored: x = y*(x*(y*((x*y)*(z*(x*y)))))
Program (stored text, orientation law): S(x,y,h1) & S(x,y,h2) & S(z,h2,h3) => C(y,<x,<y,<h1,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:3299 (id H3298, kind mask)
-/
namespace Cert_H3298

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 3) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.var 0) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.opq (.var 2) (.opq (.var 0) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 8], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6, 10, 12], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7, 8, 12, 14], .clashSub [0, 1, 4, 5, 6, 11, 13], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 9, 11], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [1, 2, 4, 5, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f x y) (f z (f x y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3298

/-!
## H3305
Law as stored: x = y*((x*y)*(y*(z*(x*(y*y)))))
Program (stored text, orientation law): S(x,y,h1) => C(y,<h1,<y,<z,<x,<y,y>>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3306 (id H3305, kind mask)
-/
namespace Cert_H3305

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 3) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.node (.var 1) (.var 1)))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.node (.var 1) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.var 1) (.free (.var 2) (.free (.var 0) (.free (.var 1) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.nobr, .clash, .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3], .clash, .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f y (f z (f x (f y y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3305

/-!
## H3308
Law as stored: x = y*((x*((y*z)*x))*(y*(y*y)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) => C(y,<<x,h2>,<y,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:3309 (id H3308, kind mask)
-/
namespace Cert_H3308

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.var 0))) (.node (.var 1) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 1) (.var 2)) (.var 0))) (.free (.var 1) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y z) x)) (f y (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3308

/-!
## H3314
Law as stored: x = (((y*(y*x))*y)*x)*((y*y)*z)
Program (stored text, orientation law): S(y,x,h1) & S(y,h1,h2) => C(<<h2,y>,x>,<<y,y>,z>,x)
Provenance: runs8/sweep/clause.jsonl:3315 (id H3314, kind mask)
-/
namespace Cert_H3314

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.var 4) (.var 1)) (.var 0)), (.node (.node (.var 1) (.var 1)) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 0))) (.var 1)) (.var 0)) (.node (.node (.var 1) (.var 1)) (.var 2)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 0))) (.var 1)) (.var 0))
def m1 : MTm := (.free (.free (.var 1) (.var 1)) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 4, 5, 6], .clashSub [1, 3, 4, 5, 6], .clash, .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3], .br [false, false], .split 3 [false], .clashSub [0, 2, 5], .clashSub [0, 2, 4, 7], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 1, 3, 4, 5, 10, 11], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 2 [false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 9, 10, 11, 12], .clashSub [0, 2, 3, 4, 5, 7, 11], .clashSub [0, 1, 3], .clashSub [0, 1, 9, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y x)) y) x) (f (f y y) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3314

/-!
## H3323
Law as stored: x = (y*(z*y))*((((x*x)*(y*x))*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) => C(<y,h1>,<<<<x,x>,h2>,x>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3324 (id H3323, kind mask)
-/
namespace Cert_H3323

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.var 1) (.var 3)), (.node (.node (.node (.node (.var 0) (.var 0)) (.var 4)) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.var 0))) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.free (.free (.free (.var 0) (.var 0)) (.opq (.var 1) (.var 0))) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 4], .clashSub [1, 2, 3, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 8], .clashSub [1, 3, 5, 6, 10], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .br [false, true], .split 0 [false], .clashSub [0, 1, 4], .clashSub [1, 2, 3, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 2 [true], .clashSub [0, 1, 3, 9], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 12], .clashSub [1, 2, 3, 4, 6, 8, 14], .split 2 [false], .clashSub [0, 2, 5, 11], .clashSub [1, 2, 4, 7, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z y)) (f (f (f (f x x) (f y x)) x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3323

/-!
## H3331
Law as stored: x = (y*z)*(x*(z*((x*z)*(x*z))))
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) & S(x,z,h3) => C(h1,<x,<z,<h2,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:3332 (id H3331, kind mask)
-/
namespace Cert_H3331

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 0), (.var 2), (.var 5))], head := ((.var 3), (.node (.var 0) (.node (.var 2) (.node (.var 4) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 2))))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.opq (.var 0) (.var 2)) (.opq (.var 0) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 4, 5, 6, 7, 8, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 5, 6, 7], .split 0 [true], .clashSub [0, 8, 9, 10], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 12, 13, 14], .split 0 [true], .clashSub [0, 6, 7, 15, 16, 17], .split 0 [false], .clashSub [0, 1, 2, 7, 8, 10, 18, 19, 20, 22], .clashSub [1, 2, 3, 4, 11, 12, 20, 21, 22], .clashSub [1, 2, 3, 4, 13, 14, 15, 17], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4], .split 2 [true], .clashSub [0, 4, 5, 6, 7, 11, 13], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 10, 14, 16], .clashSub [1, 2, 3, 4, 9, 10, 11, 12, 16, 18], .clashSub [1, 2, 3, 4, 5, 9, 11], .split 1 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .split 5 [true], .clashSub [0, 1, 2, 3, 6, 7, 8, 12, 14], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10, 11, 15, 17], .clashSub [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 17, 19], .clashSub [1, 2, 3, 4, 7, 8, 9, 13, 15], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 4, 5, 6, 7, 8, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 5, 6, 7], .split 0 [true], .clashSub [0, 8, 9, 10], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 12, 13, 14], .split 0 [false], .clashSub [0, 6, 7, 15, 16, 17], .split 1 [true], .clashSub [0, 7, 8, 9, 18, 19, 20, 22, 25], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 10, 11, 12, 21, 22, 23, 25, 28], .clashSub [1, 2, 3, 4, 12, 13, 14, 23, 24, 25, 27, 30], .clashSub [1, 2, 3, 4, 13, 14, 15, 17], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4], .split 2 [true], .clashSub [0, 4, 5, 6, 7, 11, 13], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 10, 14, 16], .clashSub [1, 2, 3, 4, 9, 10, 11, 12, 16, 18], .clashSub [1, 2, 3, 4, 5, 9, 11], .split 1 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .split 5 [true], .clashSub [0, 1, 2, 3, 6, 7, 8, 12, 14], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10, 11, 15, 17], .clashSub [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 17, 19], .clashSub [1, 2, 3, 4, 7, 8, 9, 13, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f z (f (f x z) (f x z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3331

/-!
## H3334
Law as stored: x = ((y*y)*((x*((z*y)*y))*x))*y
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) & S(x,h2,h3) => C(<<y,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3335 (id H3334, kind mask)
-/
namespace Cert_H3334

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.opq (.opq (.var 2) (.var 1)) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 10], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 13], .clashSub [0, 2, 3, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f x (f (f z y) y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3334

/-!
## H3335
Law as stored: x = ((((y*z)*y)*y)*((x*x)*x))*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,y>,y>,<<x,x>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3336 (id H3335, kind mask)
-/
namespace Cert_H3335

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.free (.free (.var 0) (.var 0)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clash, .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 5, 6, 7], .clashSub [0, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 4, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) y) (f (f x x) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3335

/-!
## H3336
Law as stored: x = y*(x*(y*((z*(x*z))*y)))
Program (stored text, orientation law): S(x,z,h1) & S(<z,h1>,y,h2) => C(y,<x,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:3337 (id H3336, kind mask)
-/
namespace Cert_H3336

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.node (.var 2) (.var 3)), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.free (.var 2) (.opq (.var 0) (.var 2))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clash, .clashSub [0, 1, 2, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 9], .clashSub [0, 1, 3, 4, 7, 8, 9, 11], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 9], .clashSub [0, 1, 3, 4, 7, 8, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f z (f x z)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3336

/-!
## H3338
Law as stored: x = (((y*y)*((x*(z*w))*x))*y)*y
Program (stored text, orientation law): S(z,w,h1) & S(x,h1,h2) => C(<<<y,y>,<h2,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3339 (id H3338, kind mask)
-/
namespace Cert_H3338

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.node (.var 5) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.var 3))) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.opq (.var 2) (.var 3))) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 3)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 5], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 7], .clashSub [0, 1, 2, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 7], .clashSub [0, 1, 2, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 9], .clashSub [0, 1, 2, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) (f (f x (f z w)) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3338

/-!
## H3340
Law as stored: x = ((y*y)*((x*((z*z)*y))*x))*y
Program (stored text, orientation law): S(x,<<z,z>,y>,h1) => C(<<y,y>,<h1,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3341 (id H3340, kind mask)
-/
namespace Cert_H3340

def P : Program := [{ prem := [((.var 0), (.node (.node (.var 2) (.var 2)) (.var 1)), (.var 3))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 3) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 2) (.var 2)) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.free (.free (.var 2) (.var 2)) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.node (.node (.var 2) (.var 2)) (.var 1)))))]
def I : List Ins := [.clash, .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f x (f (f z z) y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3340

/-!
## H3342
Law as stored: x = ((y*y)*((z*z)*y))*((x*(w*x))*y)
Program (stored text, orientation law): S(<z,z>,y,h1) & S(w,x,h2) => C(<<y,y>,h1>,<<x,h2>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3343 (id H3342, kind mask)
-/
namespace Cert_H3342

def P : Program := [{ prem := [((.node (.var 2) (.var 2)), (.var 1), (.var 4)), ((.var 3), (.var 0), (.var 5))], head := ((.node (.node (.var 1) (.var 1)) (.var 4)), (.node (.node (.var 0) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.var 2)) (.var 1))) (.node (.node (.var 0) (.node (.var 3) (.var 0))) (.var 1)))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.opq (.free (.var 2) (.var 2)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 3) (.var 0))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.node (.var 2) (.var 2)) (.var 1)))), (.var (.opq (.node (.var 3) (.var 0))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 4, 6], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [1, 2, 3, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y y) (f (f z z) y)) (f (f x (f w x)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3342

#print axioms Cert_H3274.model
#print axioms Cert_H3279.model
#print axioms Cert_H3281.model
#print axioms Cert_H3283.model
#print axioms Cert_H3285.model
#print axioms Cert_H3293.model
#print axioms Cert_H3298.model
#print axioms Cert_H3305.model
#print axioms Cert_H3308.model
#print axioms Cert_H3314.model
#print axioms Cert_H3323.model
#print axioms Cert_H3331.model
#print axioms Cert_H3334.model
#print axioms Cert_H3335.model
#print axioms Cert_H3336.model
#print axioms Cert_H3338.model
#print axioms Cert_H3340.model
#print axioms Cert_H3342.model

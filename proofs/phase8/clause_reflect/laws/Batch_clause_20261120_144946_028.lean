import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144946_028
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H2253
Law as stored: x = y*(y*(((z*(x*y))*(x*x))*y))
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) => C(y,<y,<<h2,<x,x>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2271 (id H2253, kind mask)
-/
namespace Cert_H2253

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 4) (.node (.var 0) (.var 0))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.var 2) (.opq (.var 0) (.var 1))) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 3, 4, 7, 8], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [1, 2, 3, 5, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f z (f x y)) (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2253

/-!
## H2257
Law as stored: x = y*(x*(y*((y*x)*((z*x)*y))))
Program (stored text, orientation law): S(y,x,h1) & S(z,x,h2) & S(h2,y,h3) & S(h1,h3,h4) => C(y,<x,<y,h4>>,x)
Provenance: runs8/sweep/clause.jsonl:2275 (id H2257, kind mask)
-/
namespace Cert_H2257

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5)), ((.var 3), (.var 5), (.var 6))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 6))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.node (.node (.var 2) (.var 0)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 1) (.var 0)) (.opq (.opq (.var 2) (.var 0)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.node (.node (.var 2) (.var 0)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .br [false, true], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 7, 8, 9, 10], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 6], .clashSub [1, 2, 3, 5], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 8], .clashSub [1, 2, 3, 5, 7], .br [false, false], .br [false, true], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 9], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 7, 8, 9, 10], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 7, 11], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 14], .clashSub [1, 2, 4, 5, 9, 10, 11, 12], .clashSub [0, 1, 2, 3, 8], .clashSub [1, 2, 3, 7], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 10], .clashSub [1, 2, 3, 5, 9], .br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 6, 8], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 14], .clashSub [0, 1, 3, 4, 5, 12, 13], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 4, 5, 7, 8, 9, 10], .clashSub [0, 1, 4, 5, 6, 7, 9, 10, 12], .clashSub [0, 1, 2, 3, 8, 10], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 11], .clashSub [0, 1, 2, 3, 5, 6, 7, 9], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 10, 12], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 5, 6, 8, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f y x) (f (f z x) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2257

/-!
## H2259
Law as stored: x = y*(y*((x*((z*x)*(w*x)))*(y*y)))
Program (stored text, orientation law): S(z,x,h1) & S(w,x,h2) => C(y,<y,<<x,<h1,h2>>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2277 (id H2259, kind mask)
-/
namespace Cert_H2259

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 4)), ((.var 3), (.var 0), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.node (.var 4) (.var 5))) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.node (.var 3) (.var 0)))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.free (.opq (.var 2) (.var 0)) (.opq (.var 3) (.var 0)))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 3) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 6], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f y (f (f x (f (f z x) (f w x))) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2259

/-!
## H2260
Law as stored: x = ((y*(y*(z*x)))*((y*y)*x))*(y*y)
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<h3,<<y,y>,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2278 (id H2260, kind mask)
-/
namespace Cert_H2260

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 5) (.node (.node (.var 1) (.var 1)) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 0)))) (.node (.node (.var 1) (.var 1)) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 0)))) (.free (.free (.var 1) (.var 1)) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 0))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [1, 2, 3, 6, 7, 8], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [1, 2, 3, 8, 9, 10], .clashSub [0, 1], .br [false, false], .br [false, true], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y (f z x))) (f (f y y) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2260

/-!
## H2281
Law as stored: x = y*((x*((x*y)*y))*(y*(z*y)))
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) & S(z,y,h3) => C(y,<<x,h2>,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:2298 (id H2281, kind mask)
-/
namespace Cert_H2281

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.var 1))) (.node (.var 1) (.node (.var 2) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 0) (.var 1)) (.var 1))) (.free (.var 1) (.opq (.var 2) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .split 2 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 7, 8], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 10, 11], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6, 7], .clash, .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 8, 9, 10, 12], .clashSub [1, 2, 4, 5, 6, 8, 13, 14], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f x y) y)) (f y (f z y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2281

/-!
## H2287
Law as stored: x = y*(y*((x*(z*(y*x)))*(y*y)))
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) => C(y,<y,<<x,h2>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2304 (id H2287, kind mask)
-/
namespace Cert_H2287

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.node (.var 1) (.var 0)))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.var 2) (.opq (.var 1) (.var 0)))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x (f z (f y x))) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2287

/-!
## H2293
Law as stored: x = y*(((y*((y*x)*x))*x)*(z*z))
Program (stored text, orientation law): S(y,x,h1) & S(h1,x,h2) => C(y,<<<y,h2>,x>,<z,z>>,x)
Provenance: runs8/sweep/clause.jsonl:2310 (id H2293, kind mask)
-/
namespace Cert_H2293

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.node (.var 1) (.var 4)) (.var 0)) (.node (.var 2) (.var 2))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.var 0))) (.var 0)) (.node (.var 2) (.var 2))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.free (.var 1) (.opq (.opq (.var 1) (.var 0)) (.var 0))) (.var 0)) (.free (.var 2) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clash, .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clash, .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5], .clash, .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 3, 4, 5, 6, 9, 10, 11, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f y (f (f y x) x)) x) (f z z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2293

/-!
## H2296
Law as stored: x = (((y*y)*(y*x))*x)*((y*y)*(z*y))
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) => C(<<<y,y>,h1>,x>,<<y,y>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:2313 (id H2296, kind mask)
-/
namespace Cert_H2296

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 0)), (.node (.node (.var 1) (.var 1)) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 0))) (.var 0)) (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 1))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 0))) (.var 0))
def m1 : MTm := (.free (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .clash, .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 7], .clashSub [0, 1], .br [false, false], .split 0 [false], .clashSub [0, 1, 8], .clashSub [0, 1, 3, 10], .split 0 [false], .clashSub [0, 1, 10], .clashSub [0, 1, 3, 12], .split 0 [false], .clashSub [0, 1, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1], .br [false, false], .split 0 [false], .clashSub [0, 1, 10], .clashSub [0, 1, 3, 12], .split 0 [false], .clashSub [0, 1, 12], .clashSub [0, 1, 3, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f y x)) x) (f (f y y) (f z y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2296

/-!
## H2303
Law as stored: x = (((y*(y*z))*(y*y))*((x*w)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(x,w,h3) => C(<<h2,<y,y>>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2320 (id H2303, kind mask)
-/
namespace Cert_H2303

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 0), (.var 3), (.var 6))], head := ((.node (.node (.var 5) (.node (.var 1) (.var 1))) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.var 3)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.var 1) (.var 1))) (.free (.opq (.var 0) (.var 3)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 0) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 5, 7, 8], .clashSub [0, 2, 3, 7, 9, 10], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 7, 9, 10], .clashSub [0, 2, 3, 9, 11, 12], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 7, 8], .clashSub [0, 2, 3, 9, 10], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 7, 8], .clashSub [0, 2, 3, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y (f y z)) (f y y)) (f (f x w) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2303

/-!
## H2304
Law as stored: x = (((y*(x*z))*((x*x)*(y*x)))*y)*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(y,x,h3) => C(<<h2,<<x,x>,h3>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2321 (id H2304, kind mask)
-/
namespace Cert_H2304

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.node (.var 4) (.node (.node (.var 0) (.var 0)) (.var 5))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.var 0)))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.free (.free (.var 0) (.var 0)) (.opq (.var 1) (.var 0)))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 6], .clashSub [0, 2, 3, 8], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 5, 6, 7], .br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 6], .clashSub [0, 2, 3, 8], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f x z)) (f (f x x) (f y x))) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2304

/-!
## H2309
Law as stored: x = y*((x*(y*x))*((y*y)*(z*y)))
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) => C(y,<<x,h1>,<<y,y>,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:2326 (id H2309, kind mask)
-/
namespace Cert_H2309

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.node (.var 1) (.var 1)) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.free (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5], .clashSub [1, 2, 4, 5, 7], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5], .clashSub [1, 2, 4, 5, 7], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y x)) (f (f y y) (f z y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2309

/-!
## H2311
Law as stored: x = (((y*y)*(x*z))*((y*y)*x))*y
Program (stored text, orientation law): S(x,z,h1) => C(<<<y,y>,h1>,<<y,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2328 (id H2311, kind mask)
-/
namespace Cert_H2311

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.node (.node (.var 1) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 2))) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 2))) (.free (.free (.var 1) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .nobr, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 5], .clashSub [0, 2, 3, 7], .clashSub [0, 1, 2, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f x z)) (f (f y y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2311

/-!
## H2314
Law as stored: x = y*((x*((x*z)*((y*y)*x)))*y)
Program (stored text, orientation law): S(x,z,h1) & S(<y,y>,x,h2) & S(h1,h2,h3) => C(y,<<x,h3>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2331 (id H2314, kind mask)
-/
namespace Cert_H2314

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.node (.var 1) (.var 1)), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.node (.node (.var 1) (.var 1)) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 0) (.var 2)) (.opq (.free (.var 1) (.var 1)) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.node (.node (.var 1) (.var 1)) (.var 0)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 5], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3, 5, 7], .clashSub [0, 1], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .split 4 [false], .split 4 [false], .clashSub [0, 1, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f x z) (f (f y y) x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2314

/-!
## H2322
Law as stored: x = ((((y*z)*(y*y))*x)*(y*w))*(y*z)
Program (stored text, orientation law): S(y,z,h1) & S(y,w,h2) & S(y,z,h3) => C(<<<h1,<y,y>>,x>,h2>,h3,x)
Provenance: runs8/sweep/clause.jsonl:2339 (id H2322, kind mask)
-/
namespace Cert_H2322

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 3), (.var 5)), ((.var 1), (.var 2), (.var 6))], head := ((.node (.node (.node (.var 4) (.node (.var 1) (.var 1))) (.var 0)) (.var 5)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 1))) (.var 0)) (.node (.var 1) (.var 3))) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.free (.var 1) (.var 1))) (.var 0)) (.opq (.var 1) (.var 3)))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 3)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 12], .br [false, true], .clashSub [0, 1, 8], .split 0 [false], .split 1 [true], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 10], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 15], .clashSub [0, 2, 3, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17], .clashSub [0, 2, 3, 5, 7, 9, 10, 11, 12, 13, 14, 16, 17, 19], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17], .clashSub [0, 2, 3, 7, 9, 10, 11, 12, 13, 14, 16, 17, 19], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 19], .clashSub [0, 2, 3, 5, 9, 11, 12, 13, 14, 15, 16, 18, 19, 21], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10, 12], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11, 12, 14], .br [false, true], .clashSub [0, 1, 10], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7, 8], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .br [true, false], .clashSub [0, 6, 7], .split 2 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 11, 12], .br [true, false], .clashSub [0, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) (f y y)) x) (f y w)) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2322

/-!
## H2335
Law as stored: x = ((y*z)*(((x*y)*x)*(y*(x*x))))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) & S(y,<x,x>,h3) => C(<h1,<<h2,x>,h3>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2351 (id H2335, kind mask)
-/
namespace Cert_H2335

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 1), (.node (.var 0) (.var 0)), (.var 5))], head := ((.node (.var 3) (.node (.node (.var 4) (.var 0)) (.var 5))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 0) (.var 0))))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.opq (.var 1) (.free (.var 0) (.var 0)))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 10], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 2, 3, 4, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 7, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 10], .clashSub [0, 2, 3, 4, 5, 6, 12], .split 0 [true], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 8, 9], .split 3 [true], .clashSub [0, 4, 6, 7, 8, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 7, 9, 10, 11, 14, 15], .clashSub [0, 2, 3, 4, 9, 11, 12, 13, 16, 17], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 10, 11], .clashSub [0, 2, 3, 4, 6, 7, 12, 13], .split 1 [false], .clashSub [0, 1, 3, 4, 9, 10], .clashSub [0, 2, 3, 5, 6, 11, 12], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 10, 11], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 2, 3, 4, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 8, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 12, 13], .split 0 [true], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 8, 9], .split 3 [true], .clashSub [0, 4, 6, 7, 8, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 7, 9, 10, 11, 14, 15], .clashSub [0, 2, 3, 4, 9, 11, 12, 13, 16, 17], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 10, 11], .clashSub [0, 2, 3, 4, 6, 7, 12, 13], .split 1 [false], .clashSub [0, 1, 3, 4, 9, 10], .clashSub [0, 2, 3, 5, 6, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f (f x y) x) (f y (f x x)))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2335

/-!
## H2345
Law as stored: x = y*(x*(y*((y*y)*((x*(z*y))*y))))
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) & S(h2,y,h3) => C(y,<x,<y,<<y,y>,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:2360 (id H2345, kind mask)
-/
namespace Cert_H2345

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.var 1))) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.free (.var 1) (.var 1)) (.opq (.opq (.var 0) (.opq (.var 2) (.var 1))) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.node (.var 0) (.node (.var 2) (.var 1))) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 5], .clashSub [1, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 8], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 11], .split 0 [false], .clashSub [0, 2, 8, 9, 10, 14], .clashSub [1, 2, 3, 4, 10, 11, 12, 16], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 6, 7, 8, 9], .split 5 [false], .split 2 [false], .clashSub [0, 1, 4, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 7, 10, 11], .split 0 [false], .clashSub [0, 2, 10, 13, 14], .clashSub [1, 2, 3, 4, 12, 15, 16], .clashSub [1, 2, 5, 8, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 7], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 4, 9], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6, 11], .br [false, false], .clashSub [0, 1, 2, 9], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7, 8, 10, 11], .clashSub [0, 1, 2, 4, 11], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f y y) (f (f x (f z y)) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2345

/-!
## H2347
Law as stored: x = ((((y*z)*y)*x)*(y*w))*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,w,h2) => C(<<<h1,y>,x>,h2>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2362 (id H2347, kind mask)
-/
namespace Cert_H2347

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 3), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 0)) (.var 5)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 0)) (.node (.var 1) (.var 3))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 0)) (.opq (.var 1) (.var 3)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.br [false, false], .clash, .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6], .br [false, false], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 11], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) y) x) (f y w)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2347

#print axioms Cert_H2253.model
#print axioms Cert_H2257.model
#print axioms Cert_H2259.model
#print axioms Cert_H2260.model
#print axioms Cert_H2281.model
#print axioms Cert_H2287.model
#print axioms Cert_H2293.model
#print axioms Cert_H2296.model
#print axioms Cert_H2303.model
#print axioms Cert_H2304.model
#print axioms Cert_H2309.model
#print axioms Cert_H2311.model
#print axioms Cert_H2314.model
#print axioms Cert_H2322.model
#print axioms Cert_H2335.model
#print axioms Cert_H2345.model
#print axioms Cert_H2347.model

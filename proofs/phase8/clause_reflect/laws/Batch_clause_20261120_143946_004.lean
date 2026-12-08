import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_143946_004
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0225
Law as stored: x = y*((x*((z*y)*x))*(y*(y*y)))
Program (stored text, orientation law): S(z,y,h1) & S(h1,x,h2) => C(y,<<x,h2>,<y,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:273 (id H0225, kind mask)
-/
namespace Cert_H0225

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.var 0))) (.node (.var 1) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 1)) (.var 0))) (.free (.var 1) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [1, 2, 7], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [1, 2, 9], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z y) x)) (f y (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0225

/-!
## H0228
Law as stored: x = ((y*(((x*y)*(x*(z*w)))*x))*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(z,w,h2) & S(x,h2,h3) => C(<<y,<<h1,h3>,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:278 (id H0228, kind mask)
-/
namespace Cert_H0228

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 4)), ((.var 2), (.var 3), (.var 5)), ((.var 0), (.var 5), (.var 6))], head := ((.node (.node (.var 1) (.node (.node (.var 4) (.var 6)) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.node (.var 2) (.var 3)))) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.opq (.var 0) (.var 1)) (.opq (.var 0) (.opq (.var 2) (.var 3)))) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 3)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 2, 3, 4, 7], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 2, 3, 4, 7], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 9], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 2, 3, 7], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 2, 3, 10], .clashSub [0, 2, 3, 4, 11], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 8, 9], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 2, 3, 10, 11], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 2, 3, 10, 11], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [0, 1, 2, 11, 12], .clashSub [0, 2, 3, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f (f (f x y) (f x (f z w))) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0228

/-!
## H0232
Law as stored: x = y*((x*(z*(((x*y)*y)*x)))*y)
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) => C(y,<<x,<z,<h2,x>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:280 (id H0232, kind mask)
-/
namespace Cert_H0232

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 2) (.node (.var 4) (.var 0)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 2) (.free (.opq (.opq (.var 0) (.var 1)) (.var 1)) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clash, .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [1, 2, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .clash, .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f z (f (f (f x y) y) x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0232

/-!
## H0238
Law as stored: x = y*(x*(y*((z*y)*(x*(z*y)))))
Program (stored text, orientation law): S(z,y,h1) & S(z,y,h2) & S(x,h2,h3) => C(y,<x,<y,<h1,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:285 (id H0238, kind mask)
-/
namespace Cert_H0238

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 3) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.node (.var 2) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.opq (.var 2) (.var 1)) (.opq (.var 0) (.opq (.var 2) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 9], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 7, 8, 9, 11], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 8, 10], .clashSub [1, 2, 3, 4, 5, 6, 10, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 9, 11], .clashSub [0, 1, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f z y) (f x (f z y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0238

/-!
## H0241
Law as stored: x = (y*((((x*y)*x)*((y*y)*z))*x))*y
Program (stored text, orientation law): S(x,y,h1) & S(h1,x,h2) => C(<y,<<h2,<<y,y>,z>>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:288 (id H0241, kind mask)
-/
namespace Cert_H0241

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 4) (.node (.node (.var 1) (.var 1)) (.var 2))) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.node (.node (.var 1) (.var 1)) (.var 2))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.opq (.var 0) (.var 1)) (.var 0)) (.free (.free (.var 1) (.var 1)) (.var 2))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 3, 4, 6, 8], .clashSub [0, 1, 2, 7, 9], .br [false, true], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 8, 9], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f x y) x) (f (f y y) z)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0241

/-!
## H0248
Law as stored: x = (y*z)*((z*w)*((x*(w*x))*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(z,w,h2) & S(w,x,h3) => C(h1,<h2,<<x,h3>,<z,z>>>,x)
Provenance: runs8/sweep/clause.jsonl:296 (id H0248, kind mask)
-/
namespace Cert_H0248

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 2), (.var 3), (.var 5)), ((.var 3), (.var 0), (.var 6))], head := ((.var 4), (.node (.var 5) (.node (.node (.var 0) (.var 6)) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.node (.var 2) (.var 3)) (.node (.node (.var 0) (.node (.var 3) (.var 0))) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.opq (.var 2) (.var 3)) (.free (.free (.var 0) (.opq (.var 3) (.var 0))) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 3) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .split 1 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 3, 4, 6, 8, 9], .split 1 [true], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 7, 8, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .split 1 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 3, 4, 6, 8, 9], .split 1 [true], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 7, 8, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .split 1 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 3, 4, 6, 8, 9], .split 1 [true], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 7, 8, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 5 [false], .clashSub [0, 2, 3, 9], .clashSub [1, 2, 4, 5, 11], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 8 [false], .clashSub [0, 2, 3, 11], .clashSub [1, 2, 4, 5, 13], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 8 [false], .clashSub [0, 2, 3, 11], .clashSub [1, 2, 4, 5, 13], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 11 [false], .clashSub [0, 2, 3, 13], .clashSub [1, 2, 4, 5, 15], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y z) (f (f z w) (f (f x (f w x)) (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0248

/-!
## H0256
Law as stored: x = (y*y)*((x*(y*(y*x)))*(z*z))
Program (stored text, orientation law): S(y,x,h1) & S(y,h1,h2) => C(<y,y>,<<x,h2>,<z,z>>,x)
Provenance: runs8/sweep/clause.jsonl:303 (id H0256, kind mask)
-/
namespace Cert_H0256

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.var 4)) (.node (.var 2) (.var 2))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 0)))) (.node (.var 2) (.var 2))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.opq (.var 1) (.var 0)))) (.free (.var 2) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.split 1 [true], .clash, .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 8, 10, 11], .clashSub [1, 2, 4, 5, 6, 7], .br [false, false], .br [false, true], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 4, 5, 6, 7, 8, 9], .split 1 [true], .clashSub [0, 1, 2], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 8, 10, 11], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13], .clashSub [1, 2, 4, 5, 10, 15], .split 0 [false], .split 1 [false], .clashSub [0, 1, 5, 6, 7, 9, 10], .clashSub [0, 3, 5, 6, 8, 9, 11], .clashSub [1, 2, 4, 5, 7, 8, 10], .split 1 [true], .clashSub [0, 1, 2], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 8, 10, 11], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 4, 7, 8, 9, 11], .clashSub [0, 3, 6, 7, 8, 10], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6, 8], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 11], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 9, 12, 13, 14, 15, 16], .split 0 [false], .clashSub [0, 2, 4, 5, 16, 17], .clashSub [1, 2, 4, 5, 14, 21], .clashSub [1, 3, 5, 6, 8, 9, 11, 12], .split 0 [false], .split 1 [false], .clashSub [0, 1, 11, 14, 15, 16, 17, 18], .split 0 [false], .clashSub [0, 2, 4, 5, 9, 10, 12, 13, 15, 16, 18, 19], .clashSub [1, 2, 4, 5, 16, 23], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 13, 16, 17, 18, 19, 20], .split 0 [false], .clashSub [0, 2, 5, 6, 8, 9, 20, 21], .clashSub [1, 2, 4, 5, 18, 25], .split 1 [true], .clashSub [0, 1, 2], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 8, 10, 11], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f y (f y x))) (f z z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0256

/-!
## H0262
Law as stored: x = (y*(((y*(y*z))*(y*w))*(x*x)))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(y,w,h3) => C(<y,<<h2,h3>,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:309 (id H0262, kind mask)
-/
namespace Cert_H0262

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 1), (.var 3), (.var 6))], head := ((.node (.var 1) (.node (.node (.var 5) (.var 6)) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.var 1) (.var 3))) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.opq (.var 1) (.var 3))) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 2, 4, 8], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 7, 8, 9], .clashSub [0, 1, 2, 4, 8], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 1, 2, 4, 8, 9, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f (f y (f y z)) (f y w)) (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0262

/-!
## H0267
Law as stored: x = y*((x*((y*x)*x))*(z*(y*y)))
Program (stored text, orientation law): S(y,x,h1) & S(h1,x,h2) => C(y,<<x,h2>,<z,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:314 (id H0267, kind mask)
-/
namespace Cert_H0267

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 2) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 0)) (.var 0))) (.node (.var 2) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 1) (.var 0)) (.var 0))) (.free (.var 2) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 2 [false], .split 2 [false], .split 2 [false], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 2, 3, 9, 10], .clashSub [0, 1, 2, 3, 4, 5, 11, 12], .clashSub [1, 2, 4, 12, 15], .clashSub [0, 1, 10, 11, 12, 14], .clashSub [0, 1, 3], .clashSub [0, 1, 8, 9, 10, 12], .clashSub [0, 1, 2, 3, 4, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y x) x)) (f z (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0267

/-!
## H0269
Law as stored: x = ((y*(y*(z*x)))*((y*y)*(x*x)))*y
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<h3,<<y,y>,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:316 (id H0269, kind mask)
-/
namespace Cert_H0269

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 5) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 0)))) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 0)))) (.free (.free (.var 1) (.var 1)) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 0))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y (f z x))) (f (f y y) (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0269

/-!
## H0277
Law as stored: x = ((((y*y)*x)*(y*y))*(x*z))*y
Program (stored text, orientation law): S(x,z,h1) => C(<<<<y,y>,x>,<y,y>>,h1>,y,x)
Provenance: runs8/sweep/clause.jsonl:324 (id H0277, kind mask)
-/
namespace Cert_H0277

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.node (.var 1) (.var 1))) (.var 3)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.node (.var 1) (.var 1))) (.node (.var 0) (.var 2))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 0)) (.free (.var 1) (.var 1))) (.opq (.var 0) (.var 2)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 3, 4], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) x) (f y y)) (f x z)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0277

/-!
## H0284
Law as stored: x = ((y*y)*((x*((z*w)*(z*w)))*x))*y
Program (stored text, orientation law): S(z,w,h1) & S(z,w,h2) & S(x,<h1,h2>,h3) => C(<<y,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:331 (id H0284, kind mask)
-/
namespace Cert_H0284

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 2), (.var 3), (.var 5)), ((.var 0), (.node (.var 4) (.var 5)), (.var 6))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 2) (.var 3)) (.node (.var 2) (.var 3)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.free (.opq (.var 2) (.var 3)) (.opq (.var 2) (.var 3)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.node (.var 2) (.var 3)) (.node (.var 2) (.var 3))))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 8], .clashSub [0, 2, 3, 10], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 10], .clashSub [0, 2, 3, 12], .clashSub [0, 1, 3], .br [true, false], .clashSub [0, 1, 2], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 12], .clashSub [0, 2, 3, 14], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 14], .clashSub [0, 2, 3, 16]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y y) (f (f x (f (f z w) (f z w))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0284

/-!
## H0286
Law as stored: x = (((y*y)*z)*(y*((x*y)*x)))*y
Program (stored text, orientation law): S(x,y,h1) => C(<<<y,y>,z>,<y,<h1,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:333 (id H0286, kind mask)
-/
namespace Cert_H0286

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.node (.var 3) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .clashSub [0, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) z) (f y (f (f x y) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0286

/-!
## H0288
Law as stored: x = y*(x*(y*(y*((x*(z*y))*y))))
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) & S(h2,y,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:335 (id H0288, kind mask)
-/
namespace Cert_H0288

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 1))) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 0) (.opq (.var 2) (.var 1))) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.node (.var 0) (.node (.var 2) (.var 1))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 6, 7, 8], .split 5 [false], .split 2 [false], .clashSub [0, 1, 4, 7, 8], .clashSub [1, 2, 3, 6, 9, 10], .clashSub [1, 2, 5, 8, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 6, 7, 9], .clashSub [1, 2, 3, 4, 5, 7, 8, 10], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f x (f z y)) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0288

/-!
## H0289
Law as stored: x = ((((y*(x*z))*(y*x))*y)*x)*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(y,x,h3) => C(<<<h2,h3>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:336 (id H0289, kind mask)
-/
namespace Cert_H0289

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 5)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.node (.var 1) (.var 0))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.opq (.var 1) (.var 0))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7], .split 4 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 6, 9, 10, 11, 12], .clashSub [0, 2, 3, 4, 5, 6, 8, 11, 13], .clashSub [0, 2, 3, 7, 10, 12], .clashSub [0, 1, 3, 5, 6, 9, 11], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 10], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 8, 9, 10, 11, 12], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 8, 9, 10, 11, 12], .clashSub [0, 2, 3, 5, 6, 7, 10, 11, 12, 13, 14], .split 4 [false], .clashSub [0, 1, 3, 4, 7, 9], .split 1 [false], .clashSub [0, 1, 2, 7, 10, 12], .clashSub [0, 2, 3, 4, 9, 12, 14], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 10], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f x z)) (f y x)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0289

/-!
## H0290
Law as stored: x = ((y*(y*z))*(((y*x)*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(y,x,h3) => C(<h2,<<h3,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:337 (id H0290, kind mask)
-/
namespace Cert_H0290

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.node (.var 4) (.node (.node (.var 5) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3], .split 2 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .split 2 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 7, 8, 9], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y z)) (f (f (f y x) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0290

/-!
## H0293
Law as stored: x = y*((x*(((z*(y*w))*y)*(y*y)))*y)
Program (stored text, orientation law): S(y,w,h1) & S(z,h1,h2) & S(h2,y,h3) => C(y,<<x,<h3,<y,y>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:340 (id H0293, kind mask)
-/
namespace Cert_H0293

def P : Program := [{ prem := [((.var 1), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 6) (.node (.var 1) (.var 1)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.node (.var 1) (.var 3))) (.var 1)) (.node (.var 1) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.opq (.var 2) (.opq (.var 1) (.var 3))) (.var 1)) (.free (.var 1) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 3)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 3))))), (.var (.opq (.node (.node (.var 2) (.node (.var 1) (.var 3))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f (f z (f y w)) y) (f y y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0293

/-!
## H0294
Law as stored: x = ((((y*z)*y)*((x*x)*w))*(y*y))*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,y>,<<x,x>,w>>,<y,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:341 (id H0294, kind mask)
-/
namespace Cert_H0294

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.node (.var 1) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.node (.var 1) (.var 1))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.free (.var 0) (.var 0)) (.var 3))) (.free (.var 1) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 2], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) y) (f (f x x) w)) (f y y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0294

/-!
## H0299
Law as stored: x = y*((x*(((z*((x*y)*y))*y)*y))*y)
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) & S(z,h2,h3) => C(y,<<x,<<h3,y>,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:346 (id H0299, kind mask)
-/
namespace Cert_H0299

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 5) (.var 1)) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.node (.node (.var 0) (.var 1)) (.var 1))) (.var 1)) (.var 1))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.opq (.var 2) (.opq (.opq (.var 0) (.var 1)) (.var 1))) (.var 1)) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.node (.var 0) (.var 1)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 8, 9], .clashSub [2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 10, 11], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z (f (f x y) y)) y) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0299

#print axioms Cert_H0225.model
#print axioms Cert_H0228.model
#print axioms Cert_H0232.model
#print axioms Cert_H0238.model
#print axioms Cert_H0241.model
#print axioms Cert_H0248.model
#print axioms Cert_H0256.model
#print axioms Cert_H0262.model
#print axioms Cert_H0267.model
#print axioms Cert_H0269.model
#print axioms Cert_H0277.model
#print axioms Cert_H0284.model
#print axioms Cert_H0286.model
#print axioms Cert_H0288.model
#print axioms Cert_H0289.model
#print axioms Cert_H0290.model
#print axioms Cert_H0293.model
#print axioms Cert_H0294.model
#print axioms Cert_H0299.model

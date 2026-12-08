import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145225_037
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H2976
Law as stored: x = (y*y)*((y*z)*((x*(w*x))*(y*y)))
Program (stored text, orientation law): S(y,z,h1) & S(w,x,h2) => C(<y,y>,<h1,<<x,h2>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2981 (id H2976, kind mask)
-/
namespace Cert_H2976

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 3), (.var 0), (.var 5))], head := ((.node (.var 1) (.var 1)), (.node (.var 4) (.node (.node (.var 0) (.var 5)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.node (.var 3) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 0) (.opq (.var 3) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 3) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 3, 4], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 3, 4, 6], .clashSub [0, 1, 2, 8, 9], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 3, 4], .split 1 [false], .clashSub [0, 2, 3, 10], .clashSub [1, 2, 4, 5, 12], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 3, 4, 6], .split 1 [false], .clashSub [0, 2, 3, 12], .clashSub [1, 2, 4, 5, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y y) (f (f y z) (f (f x (f w x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2976

/-!
## H2980
Law as stored: x = ((y*((x*x)*((z*w)*(y*z))))*y)*y
Program (stored text, orientation law): S(z,w,h1) & S(y,z,h2) & S(h1,h2,h3) => C(<<y,<<x,x>,h3>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2985 (id H2980, kind mask)
-/
namespace Cert_H2980

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 2), (.var 5)), ((.var 4), (.var 5), (.var 6))], head := ((.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 6))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.node (.var 2) (.var 3)) (.node (.var 1) (.var 2))))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.var 0) (.var 0)) (.opq (.opq (.var 2) (.var 3)) (.opq (.var 1) (.var 2))))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 7], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2], .clashSub [0, 9], .clashSub [0, 1, 2, 3, 4, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], .br [false, false], .br [false, true], .clashSub [0, 7], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 9], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 10], .clashSub [0, 2, 3, 6, 7, 9, 11], .clashSub [0, 11], .clashSub [0, 1, 2, 3, 4, 7, 8, 9, 10, 12], .clashSub [0, 2, 3, 8, 9, 11, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f (f x x) (f (f z w) (f y z)))) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2980

/-!
## H2985
Law as stored: x = y*(((x*z)*y)*(x*(y*(w*y))))
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) & S(w,y,h3) => C(y,<h2,<x,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:2990 (id H2985, kind mask)
-/
namespace Cert_H2985

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 4)), ((.var 4), (.var 1), (.var 5)), ((.var 3), (.var 1), (.var 6))], head := ((.var 1), (.node (.var 5) (.node (.var 0) (.node (.var 1) (.var 6)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 2)) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 3) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.opq (.var 0) (.var 2)) (.var 1)) (.free (.var 0) (.free (.var 1) (.opq (.var 3) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [1, 2, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f (f x z) y) (f x (f y (f w y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2985

/-!
## H2988
Law as stored: x = y*(y*((x*(y*y))*(x*(z*y))))
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) => C(y,<y,<<x,<y,y>>,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:2993 (id H2988, kind mask)
-/
namespace Cert_H2988

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 0) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.free (.var 1) (.var 1))) (.opq (.var 0) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.clash, .clashSub [1, 2], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [1, 2, 3, 7], .clashSub [0, 1, 2, 4, 5, 7, 8, 9], .clashSub [1, 2, 3, 5, 6, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x (f y y)) (f x (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2988

/-!
## H2989
Law as stored: x = (y*y)*(x*((y*(z*x))*(y*y)))
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) => C(<y,y>,<x,<h2,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2994 (id H2989, kind mask)
-/
namespace Cert_H2989

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 0) (.node (.var 4) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 1) (.opq (.var 2) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 3, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 10], .clashSub [1, 2, 4, 5, 7, 8, 10, 12], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 9], .clashSub [0, 1, 3, 5, 11], .split 0 [false], .clashSub [0, 2, 3, 5, 11], .clashSub [1, 2, 4, 5, 7, 13], .clashSub [0, 1, 2, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 3, 7], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 10], .clashSub [0, 1, 3, 5, 12], .split 1 [false], .clashSub [0, 2, 3, 5, 12], .clashSub [1, 2, 4, 5, 7, 14], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 12], .clashSub [1, 2, 4, 5, 7, 8, 10, 14], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 11], .clashSub [0, 1, 3, 5, 13], .split 0 [false], .clashSub [0, 2, 3, 5, 13], .clashSub [1, 2, 4, 5, 7, 15], .clashSub [0, 1, 2, 5, 6, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f x (f (f y (f z x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2989

/-!
## H2998
Law as stored: x = y*((x*(((y*z)*w)*x))*(y*y))
Program (stored text, orientation law): S(y,z,h1) & S(h1,w,h2) & S(h2,x,h3) => C(y,<<x,h3>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3003 (id H2998, kind mask)
-/
namespace Cert_H2998

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 5), (.var 0), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 6)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 1) (.var 2)) (.var 3)) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.opq (.var 1) (.var 2)) (.var 3)) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 3)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 3)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clash, .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f (f y z) w) x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2998

/-!
## H3007
Law as stored: x = y*((x*x)*((((y*z)*x)*y)*(y*y)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) & S(h2,y,h3) => C(y,<<x,x>,<h3,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:3012 (id H3007, kind mask)
-/
namespace Cert_H3007

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 5) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.var 1)) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.opq (.opq (.opq (.var 1) (.var 2)) (.var 0)) (.var 1)) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 6, 7, 8, 9], .clashSub [0, 1], .split 2 [false], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 8, 9, 10, 11], .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 9], .clashSub [0, 1], .split 2 [false], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5, 6, 7, 11], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 7, 11], .clashSub [0, 1], .split 2 [false], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x x) (f (f (f (f y z) x) y) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3007

/-!
## H3009
Law as stored: x = y*((x*((y*z)*x))*(y*(x*y)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) & S(x,y,h3) => C(y,<<x,h2>,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:3014 (id H3009, kind mask)
-/
namespace Cert_H3009

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.var 0))) (.node (.var 1) (.node (.var 0) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 1) (.var 2)) (.var 0))) (.free (.var 1) (.opq (.var 0) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y z) x)) (f y (f x y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3009

/-!
## H3013
Law as stored: x = ((((y*(z*y))*y)*x)*y)*y
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<<<h2,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3018 (id H3013, kind mask)
-/
namespace Cert_H3013

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 2, 3], .clashSub [0, 2, 3], .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z y)) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3013

/-!
## H3014
Law as stored: x = ((((y*z)*y)*((y*(y*y))*x))*x)*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,y>,<<y,<y,y>>,x>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3019 (id H3014, kind mask)
-/
namespace Cert_H3014

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.var 0))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.var 0))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.free (.var 1) (.free (.var 1) (.var 1))) (.var 0))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 2, 6], .clashSub [0, 5, 6, 7], .clashSub [0, 2, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f (f y (f y y)) x)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3014

/-!
## H3016
Law as stored: x = ((y*z)*((x*(y*(y*y)))*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,<y,<y,y>>,h2) => C(<h1,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3021 (id H3016, kind mask)
-/
namespace Cert_H3016

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.node (.var 1) (.node (.var 1) (.var 1))), (.var 4))], head := ((.node (.var 3) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 1)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 0) (.free (.var 1) (.free (.var 1) (.var 1)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 1))))))]
def I : List Ins := [.br [false, false], .split 1 [true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .split 0 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7, 8], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 7], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 9, 10, 11], .clashSub [0, 2, 3, 4, 6, 7, 11, 12, 13], .split 0 [true], .clashSub [0, 1, 3, 4, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 11, 12, 13], .clashSub [0, 2, 3, 4, 6, 8, 9, 13, 14, 15], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 10], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12], .split 2 [true], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 12], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 11, 12, 13, 15], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 13, 14, 15, 17], .split 1 [true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .split 0 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7, 8], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [true], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13], .split 2 [true], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 11, 12, 13, 15, 16], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f x (f y (f y y))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3016

/-!
## H3018
Law as stored: x = ((((y*y)*(y*z))*x)*(y*y))*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<<y,y>,h1>,x>,<y,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3023 (id H3018, kind mask)
-/
namespace Cert_H3018

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 0)) (.node (.var 1) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))) (.var 0)) (.node (.var 1) (.var 1))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 2))) (.var 0)) (.free (.var 1) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 1, 3, 4], .clashSub [0, 5], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1], .clashSub [0, 3, 4, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f y z)) x) (f y y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3018

/-!
## H3022
Law as stored: x = y*((x*((z*y)*x))*(y*(z*y)))
Program (stored text, orientation law): S(z,y,h1) & S(h1,x,h2) & S(z,y,h3) => C(y,<<x,h2>,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:3027 (id H3022, kind mask)
-/
namespace Cert_H3022

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 2), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.var 0))) (.node (.var 1) (.node (.var 2) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 1)) (.var 0))) (.free (.var 1) (.opq (.var 2) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 1, 5], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 5], .clashSub [0, 1, 2, 4], .br [false, true], .clashSub [0, 1, 7], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [0, 2, 7], .br [false, false], .clashSub [0, 1, 2], .br [true, false], .clashSub [0, 3, 5], .clashSub [0, 1, 7, 9], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 4], .br [true, false], .clashSub [0, 5, 7], .clashSub [0, 1, 9, 11], .clashSub [0, 1, 2, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z y) x)) (f y (f z y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3022

/-!
## H3023
Law as stored: x = ((((y*y)*y)*y)*x)*((y*y)*(z*y))
Program (stored text, orientation law): S(z,y,h1) & S(<y,y>,h1,h2) => C(<<<<y,y>,y>,y>,x>,h2,x)
Provenance: runs8/sweep/clause.jsonl:3028 (id H3023, kind mask)
-/
namespace Cert_H3023

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.node (.var 1) (.var 1)), (.var 3), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 0)) (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 1))))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) y) y) x) (f (f y y) (f z y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3023

/-!
## H3030
Law as stored: x = (y*y)*((x*x)*(y*((z*x)*y)))
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) => C(<y,y>,<<x,x>,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:3035 (id H3030, kind mask)
-/
namespace Cert_H3030

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.var 1) (.opq (.opq (.var 2) (.var 0)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.clash, .clashSub [0, 1], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x x) (f y (f (f z x) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3030

/-!
## H3054
Law as stored: x = ((((y*z)*((y*x)*y))*y)*(x*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<<<h1,<h2,y>>,y>,<x,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3058 (id H3054, kind mask)
-/
namespace Cert_H3054

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 3) (.node (.var 4) (.var 1))) (.var 1)) (.node (.var 0) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 1) (.var 0)) (.var 1))) (.var 1)) (.free (.var 0) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 3, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 3, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 3, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f (f y x) y)) y) (f x x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3054

/-!
## H3065
Law as stored: x = ((((y*(z*y))*y)*y)*(x*x))*y
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<<<h2,y>,y>,<x,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3069 (id H3065, kind mask)
-/
namespace Cert_H3065

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 1)) (.node (.var 0) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.var 1)) (.var 1)) (.free (.var 0) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 4], .clashSub [0, 1], .clashSub [0, 3, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z y)) y) y) (f x x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3065

#print axioms Cert_H2976.model
#print axioms Cert_H2980.model
#print axioms Cert_H2985.model
#print axioms Cert_H2988.model
#print axioms Cert_H2989.model
#print axioms Cert_H2998.model
#print axioms Cert_H3007.model
#print axioms Cert_H3009.model
#print axioms Cert_H3013.model
#print axioms Cert_H3014.model
#print axioms Cert_H3016.model
#print axioms Cert_H3018.model
#print axioms Cert_H3022.model
#print axioms Cert_H3023.model
#print axioms Cert_H3030.model
#print axioms Cert_H3054.model
#print axioms Cert_H3065.model

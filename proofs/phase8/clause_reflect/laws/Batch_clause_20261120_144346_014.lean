import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144346_014
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H1043
Law as stored: x = y*(x*(y*(y*((x*z)*y))))
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) => C(y,<x,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:1084 (id H1043, kind mask)
-/
namespace Cert_H1043

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 0) (.var 2)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clash, .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f x z) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1043

/-!
## H1045
Law as stored: x = (y*(((y*x)*(y*(y*z)))*x))*(y*y)
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) & S(y,h2,h3) => C(<y,<<h1,h3>,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:1086 (id H1045, kind mask)
-/
namespace Cert_H1045

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 5)) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 2)))) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 1) (.var 0)) (.opq (.var 1) (.opq (.var 1) (.var 2)))) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 5], .clashSub [1, 2, 3, 6], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 7], .clashSub [1, 2, 3, 8], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2, 9], .clashSub [1, 2, 3, 10], .clashSub [1, 6, 7, 8, 9], .br [false, false], .br [false, true], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 9, 10], .clashSub [1, 2, 3, 4, 7, 8], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 11, 12], .clashSub [1, 2, 3, 4, 9, 10], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 9, 10], .clashSub [0, 1, 2, 3, 7, 8, 9, 11, 12], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10, 11], .clashSub [1, 2, 3, 5, 6, 7, 8, 10, 11, 12], .clashSub [1, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y x) (f y (f y z))) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1045

/-!
## H1054
Law as stored: x = (((y*z)*(y*y))*((x*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<<h1,<y,y>>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1095 (id H1054, kind mask)
-/
namespace Cert_H1054

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.var 3) (.node (.var 1) (.var 1))) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.free (.var 1) (.var 1))) (.free (.opq (.var 0) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clash, .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 7, 8], .clashSub [0, 2, 3, 9, 10], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) (f y y)) (f (f x y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1054

/-!
## H1083
Law as stored: x = y*((x*(y*(y*y)))*((z*x)*y))
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) => C(y,<<x,<y,<y,y>>>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:1124 (id H1083, kind mask)
-/
namespace Cert_H1083

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 1)))) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 1)))) (.node (.node (.var 2) (.var 0)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 1) (.free (.var 1) (.var 1)))) (.opq (.opq (.var 2) (.var 0)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.clash, .clash, .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y (f y y))) (f (f z x) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1083

/-!
## H1085
Law as stored: x = ((y*(z*y))*y)*(x*(y*(y*(w*y))))
Program (stored text, orientation law): S(z,y,h1) & S(w,y,h2) => C(<<y,h1>,y>,<x,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:1126 (id H1085, kind mask)
-/
namespace Cert_H1085

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 1), (.var 5))], head := ((.node (.node (.var 1) (.var 4)) (.var 1)), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.var 3) (.var 1))))))
def m0 : MTm := (.free (.free (.var 1) (.opq (.var 2) (.var 1))) (.var 1))
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.var 3) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f z y)) y) (f x (f y (f y (f w y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1085

/-!
## H1086
Law as stored: x = ((y*z)*(((y*x)*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) => C(<h1,<<h2,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1127 (id H1086, kind mask)
-/
namespace Cert_H1086

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.var 3) (.node (.node (.var 4) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 8], .clashSub [0, 2, 3, 7, 8, 9, 10], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 2, 3, 4, 5, 8, 9, 10], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f (f y x) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1086

/-!
## H1091
Law as stored: x = y*(x*(y*(y*((z*x)*y))))
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) => C(y,<x,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:1132 (id H1091, kind mask)
-/
namespace Cert_H1091

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 2) (.var 0)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clash, .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f z x) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1091

/-!
## H1093
Law as stored: x = (((y*(y*(z*w)))*y)*(x*x))*y
Program (stored text, orientation law): S(z,w,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<<h3,y>,<x,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1134 (id H1093, kind mask)
-/
namespace Cert_H1093

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.var 6) (.var 1)) (.node (.var 0) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 3)))) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 3)))) (.var 1)) (.free (.var 0) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 3))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 3))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 5 [false], .clashSub [0, 1, 4, 6], .clashSub [0, 2, 3, 6, 8], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 5 [false], .clashSub [0, 1, 4, 6], .clashSub [0, 2, 3, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y (f y (f z w))) y) (f x x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1093

/-!
## H1101
Law as stored: x = ((((y*(z*y))*y)*((x*x)*w))*y)*y
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<<<h2,y>,<<x,x>,w>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1142 (id H1101, kind mask)
-/
namespace Cert_H1101

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.var 1)) (.free (.free (.var 0) (.var 0)) (.var 3))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 2, 3], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 2, 3, 4, 5, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 1, 2, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f z y)) y) (f (f x x) w)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1101

/-!
## H1103
Law as stored: x = y*((x*((y*((x*y)*x))*x))*(z*y))
Program (stored text, orientation law): S(x,y,h1) & S(h1,x,h2) & S(z,y,h3) => C(y,<<x,<<y,h2>,x>>,h3>,x)
Provenance: runs8/sweep/clause.jsonl:1144 (id H1103, kind mask)
-/
namespace Cert_H1103

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 2), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 1) (.var 4)) (.var 0))) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 0))) (.node (.var 2) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.var 1) (.opq (.opq (.var 0) (.var 1)) (.var 0))) (.var 0))) (.opq (.var 2) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clash, .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 4, 5, 6, 7, 8], .br [false, false], .split 2 [true], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 2, 4, 7, 8], .clashSub [1, 2, 4, 6, 9, 10], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [1, 2, 3, 4, 6, 7], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 11, 12], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 3, 4, 6, 8, 9], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 13, 14], .clashSub [0, 1, 2, 4, 5, 9, 10, 11, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y (f (f x y) x)) x)) (f z y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1103

/-!
## H1104
Law as stored: x = ((((y*y)*x)*((y*y)*y))*(x*z))*y
Program (stored text, orientation law): S(x,z,h1) => C(<<<<y,y>,x>,<<y,y>,y>>,h1>,y,x)
Provenance: runs8/sweep/clause.jsonl:1145 (id H1104, kind mask)
-/
namespace Cert_H1104

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.node (.node (.var 1) (.var 1)) (.var 1))) (.var 3)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.node (.node (.var 1) (.var 1)) (.var 1))) (.node (.var 0) (.var 2))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 0)) (.free (.free (.var 1) (.var 1)) (.var 1))) (.opq (.var 0) (.var 2)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 1, 4], .clashSub [0, 1, 2, 4], .nobr, .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 2, 3, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) x) (f (f y y) y)) (f x z)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1104

/-!
## H1106
Law as stored: x = y*(x*(y*(y*((x*z)*(x*y)))))
Program (stored text, orientation law): S(x,z,h1) & S(x,y,h2) & S(h1,h2,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:1147 (id H1106, kind mask)
-/
namespace Cert_H1106

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 0) (.var 2)) (.opq (.var 0) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 6], .clash, .clash, .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 4, 6, 7, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [true], .clashSub [0, 1, 3, 4, 5, 6], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [1, 2, 3, 5, 7, 8, 9, 10], .clashSub [0, 1, 4, 6, 7, 8, 9], .clashSub [0, 1, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 4, 5, 6], .split 4 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 4 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f x z) (f x y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1106

/-!
## H1110
Law as stored: x = y*(y*((((z*y)*(y*y))*(x*x))*y))
Program (stored text, orientation law): S(z,y,h1) => C(y,<y,<<<h1,<y,y>>,<x,x>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1150 (id H1110, kind mask)
-/
namespace Cert_H1110

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.node (.node (.var 3) (.node (.var 1) (.var 1))) (.node (.var 0) (.var 0))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.var 1))) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.free (.opq (.var 2) (.var 1)) (.free (.var 1) (.var 1))) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.nobr, .clash, .clashSub [1, 2], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f (f z y) (f y y)) (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1110

#print axioms Cert_H1043.model
#print axioms Cert_H1045.model
#print axioms Cert_H1054.model
#print axioms Cert_H1083.model
#print axioms Cert_H1085.model
#print axioms Cert_H1086.model
#print axioms Cert_H1091.model
#print axioms Cert_H1093.model
#print axioms Cert_H1101.model
#print axioms Cert_H1103.model
#print axioms Cert_H1104.model
#print axioms Cert_H1106.model
#print axioms Cert_H1110.model

import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144356_015
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H1126
Law as stored: x = ((y*((x*((x*z)*y))*x))*y)*y
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) & S(x,h2,h3) => C(<<y,<h3,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1166 (id H1126, kind mask)
-/
namespace Cert_H1126

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.var 1) (.node (.var 5) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.var 1))) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.opq (.var 0) (.opq (.opq (.var 0) (.var 2)) (.var 1))) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8], .clashSub [1, 2, 3, 4, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8, 9, 10], .clashSub [0, 2, 3, 8, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f x (f (f x z) y)) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1126

/-!
## H1129
Law as stored: x = ((((y*(z*x))*y)*y)*((x*y)*x))*y
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) & S(x,y,h3) => C(<<<h2,y>,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1169 (id H1129, kind mask)
-/
namespace Cert_H1129

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 1)) (.var 1)) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 0))) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 4, 5, 6, 7], .clashSub [1, 2, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z x)) y) y) (f (f x y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1129

/-!
## H1136
Law as stored: x = (y*y)*((x*((z*y)*y))*y)
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(<y,y>,<<x,h2>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1176 (id H1136, kind mask)
-/
namespace Cert_H1136

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.var 4)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.var 1))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 1)) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.split 1 [false], .clash, .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 6, 7], .br [false, false], .br [false, true], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13], .clashSub [0, 1, 2, 3, 4, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f (f z y) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1136

/-!
## H1139
Law as stored: x = ((((y*z)*y)*y)*((x*(y*w))*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,w,h2) & S(x,h2,h3) => C(<<<h1,y>,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1179 (id H1139, kind mask)
-/
namespace Cert_H1139

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 3), (.var 5)), ((.var 0), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 1)) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.node (.node (.var 0) (.node (.var 1) (.var 3))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.opq (.var 1) (.var 3))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 3)))))]
def I : List Ins := [.br [false, false], .clash, .clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 8, 9, 10], .clashSub [0, 2, 3, 10, 11, 12], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 10, 11, 12], .clashSub [0, 2, 3, 12, 13, 14], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 5, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 7, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 7, 8, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 9, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) y) y) (f (f x (f y w)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1139

/-!
## H1140
Law as stored: x = y*(y*((((z*x)*(y*y))*(x*x))*y))
Program (stored text, orientation law): S(z,x,h1) => C(y,<y,<<<h1,<y,y>>,<x,x>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1180 (id H1140, kind mask)
-/
namespace Cert_H1140

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.node (.node (.var 3) (.node (.var 1) (.var 1))) (.node (.var 0) (.var 0))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.node (.var 2) (.var 0)) (.node (.var 1) (.var 1))) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.free (.opq (.var 2) (.var 0)) (.free (.var 1) (.var 1))) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.nobr, .clash, .clashSub [1, 2], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f (f z x) (f y y)) (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1140

/-!
## H1144
Law as stored: x = ((y*((((x*y)*x)*(x*x))*z))*y)*y
Program (stored text, orientation law): S(x,y,h1) => C(<<y,<<<h1,x>,<x,x>>,z>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1184 (id H1144, kind mask)
-/
namespace Cert_H1144

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.node (.node (.var 1) (.node (.node (.node (.var 3) (.var 0)) (.node (.var 0) (.var 0))) (.var 2))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.node (.var 0) (.var 0))) (.var 2))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.free (.var 0) (.var 0))) (.var 2))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 1, 3, 5, 7, 8], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [0, 2, 3, 4, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f (f x y) x) (f x x)) z)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1144

/-!
## H1148
Law as stored: x = y*(((x*x)*(y*x))*(z*(y*y)))
Program (stored text, orientation law): S(y,x,h1) & S(z,<y,y>,h2) => C(y,<<<x,x>,h1>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:1188 (id H1148, kind mask)
-/
namespace Cert_H1148

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.node (.var 1) (.var 1)), (.var 4))], head := ((.var 1), (.node (.node (.node (.var 0) (.var 0)) (.var 3)) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.var 0))) (.node (.var 2) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.free (.var 0) (.var 0)) (.opq (.var 1) (.var 0))) (.opq (.var 2) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 1)))))]
def I : List Ins := [.split 0 [false], .clash, .split 0 [false], .clashSub [0, 4, 5], .clashSub [1, 4, 5, 6, 7], .br [false, false], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 4, 5], .clashSub [1, 4, 5, 6, 7], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 6, 7, 8, 9, 10, 11], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 6, 10, 11, 12], .split 1 [true], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 6, 12, 13, 14], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .split 0 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 4, 5], .clashSub [1, 4, 5, 6, 7], .br [false, false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14], .split 1 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14], .split 4 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14], .clashSub [1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x x) (f y x)) (f z (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1148

/-!
## H1150
Law as stored: x = ((((y*z)*y)*x)*((x*x)*y))*y
Program (stored text, orientation law): S(y,z,h1) & S(<h1,y>,x,h2) => C(<h2,<<x,x>,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1190 (id H1150, kind mask)
-/
namespace Cert_H1150

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.node (.var 3) (.var 1)), (.var 0), (.var 4))], head := ((.node (.var 4) (.node (.node (.var 0) (.var 0)) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 0)) (.node (.node (.var 0) (.var 0)) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 0)) (.free (.free (.var 0) (.var 0)) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3], .br [false, true], .clashSub [0, 1], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 5, 7, 9], .clashSub [0, 2, 3, 4, 7, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) x) (f (f x x) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1150

/-!
## H1169
Law as stored: x = y*((x*x)*(y*(y*((x*z)*(x*y)))))
Program (stored text, orientation law): S(x,z,h1) & S(x,y,h2) & S(h1,h2,h3) => C(y,<<x,x>,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:1209 (id H1169, kind mask)
-/
namespace Cert_H1169

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 0) (.var 2)) (.opq (.var 0) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 3, 5, 6, 7], .clashSub [1, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 5, 6], .clashSub [1, 2, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 6], .clashSub [1, 2, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 8], .clashSub [1, 2, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [1, 3, 4, 5, 6], .clashSub [1, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 3, 5, 6, 7], .clashSub [1, 4, 5, 6], .split 4 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [1, 2, 5, 6], .clashSub [1, 2, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 6], .clashSub [1, 2, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 8], .clashSub [1, 2, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x x) (f y (f y (f (f x z) (f x y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1169

/-!
## H1175
Law as stored: x = (y*z)*((x*z)*(x*(z*(w*z))))
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) & S(w,z,h3) => C(h1,<h2,<x,<z,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:1215 (id H1175, kind mask)
-/
namespace Cert_H1175

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 0), (.var 2), (.var 5)), ((.var 3), (.var 2), (.var 6))], head := ((.var 4), (.node (.var 5) (.node (.var 0) (.node (.var 2) (.var 6)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.var 3) (.var 2))))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.opq (.var 0) (.var 2)) (.free (.var 0) (.free (.var 2) (.opq (.var 3) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 3) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 9], .clashSub [1, 2, 4, 5, 6, 7, 8, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 1 [false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 11, 12], .clashSub [1, 2, 3, 5, 6, 7, 10, 11], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 11, 12], .clashSub [1, 2, 3, 5, 6, 8, 9, 10, 11, 13, 14], .split 0 [false], .clashSub [0, 2, 3, 7, 8, 9, 10, 11, 12, 14], .clashSub [1, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 11], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10, 12], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 9], .clashSub [1, 2, 4, 5, 6, 7, 8, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 1 [false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 11, 12], .clashSub [1, 2, 3, 5, 6, 7, 10, 11], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 11, 12], .clashSub [1, 2, 3, 5, 6, 8, 9, 10, 11, 13, 14], .split 0 [false], .clashSub [0, 2, 3, 7, 8, 9, 10, 11, 12, 14], .clashSub [1, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 11], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y z) (f (f x z) (f x (f z (f w z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1175

/-!
## H1176
Law as stored: x = (((y*z)*((x*y)*x))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<<h1,<h2,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1216 (id H1176, kind mask)
-/
namespace Cert_H1176

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.var 3) (.node (.var 4) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 0) (.var 1)) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clash, .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 5, 6], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) (f (f x y) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1176

/-!
## H1186
Law as stored: x = y*(x*(y*((z*(y*x))*y)))
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) & S(h2,y,h3) => C(y,<x,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:1226 (id H1186, kind mask)
-/
namespace Cert_H1186

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 2) (.opq (.var 1) (.var 0))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clash, .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 8, 9], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f z (f y x)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1186

/-!
## H1192
Law as stored: x = (y*((y*(y*z))*(x*x)))*(y*y)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<y,<h2,<x,x>>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:1232 (id H1192, kind mask)
-/
namespace Cert_H1192

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.var 4) (.node (.var 0) (.var 0)))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.var 0) (.var 0)))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.var 0) (.var 0))))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 1 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 4, 5], .clashSub [0, 2, 3, 6, 7], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 2, 3, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 4, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [1, 6, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f y z)) (f x x))) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1192

/-!
## H1201
Law as stored: x = (y*y)*(((x*z)*(x*(z*z)))*(y*z))
Program (stored text, orientation law): S(x,z,h1) & S(y,z,h2) => C(<y,y>,<<h1,<x,<z,z>>>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:1241 (id H1201, kind mask)
-/
namespace Cert_H1201

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 3) (.node (.var 0) (.node (.var 2) (.var 2)))) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.node (.var 2) (.var 2)))) (.node (.var 1) (.var 2))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.opq (.var 0) (.var 2)) (.free (.var 0) (.free (.var 2) (.var 2)))) (.opq (.var 1) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .br [false, false], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 2, 4, 5, 8], .br [false, false], .clashSub [0, 3, 4, 5, 6, 8], .clashSub [0, 5, 6, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f (f x z) (f x (f z z))) (f y z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1201

/-!
## H1202
Law as stored: x = y*(y*((x*((z*x)*x))*(y*y)))
Program (stored text, orientation law): S(z,x,h1) & S(h1,x,h2) => C(y,<y,<<x,h2>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:1242 (id H1202, kind mask)
-/
namespace Cert_H1202

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 0)) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .clashSub [1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x (f (f z x) x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1202

/-!
## H1204
Law as stored: x = (((((y*z)*y)*z)*x)*x)*(z*z)
Program (stored text, orientation law): S(y,z,h1) => C(<<<<h1,y>,z>,x>,x>,<z,z>,x)
Provenance: runs8/sweep/clause.jsonl:1244 (id H1204, kind mask)
-/
namespace Cert_H1204

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 3) (.var 1)) (.var 2)) (.var 0)) (.var 0)), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 2)) (.var 0)) (.var 0)) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 2)) (.var 0)) (.var 0))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .split 0 [false], .clash, .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 3, 4, 5, 6, 7, 8], .clashSub [0, 1], .clashSub [1, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y z) y) z) x) x) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1204

/-!
## H1210
Law as stored: x = y*((x*(((x*z)*(y*y))*(w*y)))*y)
Program (stored text, orientation law): S(x,z,h1) & S(w,y,h2) => C(y,<<x,<<h1,<y,y>>,h2>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1250 (id H1210, kind mask)
-/
namespace Cert_H1210

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 4)), ((.var 3), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 4) (.node (.var 1) (.var 1))) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 1))) (.node (.var 3) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.opq (.var 0) (.var 2)) (.free (.var 1) (.var 1))) (.opq (.var 3) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [1, 2], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 3, 7, 8], .clashSub [1, 2, 4, 5, 9, 10], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1], .clashSub [1, 2], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 3, 7, 8], .clashSub [1, 2, 4, 5, 9, 10], .clashSub [0, 1, 2, 3, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f (f x z) (f y y)) (f w y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1210

/-!
## H1211
Law as stored: x = y*((x*((z*(x*y))*x))*((y*y)*y))
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) & S(h2,x,h3) => C(y,<<x,h3>,<<y,y>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1251 (id H1211, kind mask)
-/
namespace Cert_H1211

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.node (.node (.var 1) (.var 1)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.var 0))) (.node (.node (.var 1) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.opq (.var 0) (.var 1))) (.var 0))) (.free (.free (.var 1) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 2, 4, 6, 7, 8, 10, 11], .clashSub [1, 2, 4, 6, 8, 9, 10, 12, 13], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 11], .clashSub [1, 2, 3, 5, 6, 8, 9, 10, 12, 13], .clashSub [1, 2, 3, 4, 7, 8, 9, 11, 12], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 8, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [1, 2, 6, 7, 8, 9, 10, 11], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 10, 11], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [1, 2, 6, 7, 8, 10, 11, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z (f x y)) x)) (f (f y y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1211

/-!
## H1217
Law as stored: x = (y*(z*y))*((((x*x)*(x*y))*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(x,y,h2) => C(<y,h1>,<<<<x,x>,h2>,x>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1256 (id H1217, kind mask)
-/
namespace Cert_H1217

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.var 1) (.var 3)), (.node (.node (.node (.node (.var 0) (.var 0)) (.var 4)) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.node (.node (.var 0) (.var 0)) (.node (.var 0) (.var 1))) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.free (.free (.free (.var 0) (.var 0)) (.opq (.var 0) (.var 1))) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 4], .clashSub [1, 2, 3, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 6], .clashSub [1, 2, 3, 8], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 4], .clashSub [1, 2, 3, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 6], .clashSub [1, 2, 3, 8], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z y)) (f (f (f (f x x) (f x y)) x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1217

#print axioms Cert_H1126.model
#print axioms Cert_H1129.model
#print axioms Cert_H1136.model
#print axioms Cert_H1139.model
#print axioms Cert_H1140.model
#print axioms Cert_H1144.model
#print axioms Cert_H1148.model
#print axioms Cert_H1150.model
#print axioms Cert_H1169.model
#print axioms Cert_H1175.model
#print axioms Cert_H1176.model
#print axioms Cert_H1186.model
#print axioms Cert_H1192.model
#print axioms Cert_H1201.model
#print axioms Cert_H1202.model
#print axioms Cert_H1204.model
#print axioms Cert_H1210.model
#print axioms Cert_H1211.model
#print axioms Cert_H1217.model

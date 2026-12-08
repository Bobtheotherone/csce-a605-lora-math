import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144414_016
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H1222
Law as stored: x = y*((x*(y*(x*y)))*((z*(x*x))*y))
Program (stored text, orientation law): S(x,y,h1) & S(<z,<x,x>>,y,h2) => C(y,<<x,<y,h1>>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:1261 (id H1222, kind mask)
-/
namespace Cert_H1222

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.node (.var 2) (.node (.var 0) (.var 0))), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 1) (.var 3))) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.node (.var 0) (.var 1)))) (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 1) (.opq (.var 0) (.var 1)))) (.opq (.free (.var 2) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 7, 8], .clashSub [0, 1, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y (f x y))) (f (f z (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1222

/-!
## H1223
Law as stored: x = y*(x*(y*(((z*x)*(w*x))*(y*y))))
Program (stored text, orientation law): S(z,x,h1) & S(w,x,h2) => C(y,<x,<y,<<h1,h2>,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1262 (id H1223, kind mask)
-/
namespace Cert_H1223

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 4)), ((.var 3), (.var 0), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.node (.var 4) (.var 5)) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.node (.var 2) (.var 0)) (.node (.var 3) (.var 0))) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.free (.opq (.var 2) (.var 0)) (.opq (.var 3) (.var 0))) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 3) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 3, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 5, 9], .br [false, false], .split 2 [true], .clashSub [0, 2, 3, 6], .split 0 [false], .clashSub [0, 2, 5, 6, 9], .clashSub [1, 2, 4, 7, 8, 11], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 3, 4, 5, 6, 7, 8, 10], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 4, 5, 6, 7, 8, 9, 11, 12, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f y (f (f (f z x) (f w x)) (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1223

/-!
## H1227
Law as stored: x = ((((y*((z*y)*w))*y)*x)*y)*y
Program (stored text, orientation law): S(z,y,h1) & S(h1,w,h2) & S(y,h2,h3) => C(<<<h3,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1266 (id H1227, kind mask)
-/
namespace Cert_H1227

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 6) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 3))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.opq (.var 2) (.var 1)) (.var 3))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 3)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f (f z y) w)) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1227

/-!
## H1233
Law as stored: x = y*((x*(((z*(y*y))*y)*(y*x)))*y)
Program (stored text, orientation law): S(y,x,h1) & S(<<z,<y,y>>,y>,h1,h2) => C(y,<<x,h2>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1272 (id H1233, kind mask)
-/
namespace Cert_H1233

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.node (.node (.var 2) (.node (.var 1) (.var 1))) (.var 1)), (.var 3), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.var 1)) (.node (.var 1) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.free (.free (.var 2) (.free (.var 1) (.var 1))) (.var 1)) (.opq (.var 1) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.var 1)) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.clash, .split 0 [false], .split 0 [false], .clashSub [0, 3, 4], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 1, 4, 5], .clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z (f y y)) y) (f y x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1233

/-!
## H1234
Law as stored: x = y*(((x*x)*y)*(x*(y*(z*y))))
Program (stored text, orientation law): S(<x,x>,y,h1) & S(z,y,h2) => C(y,<h1,<x,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:1273 (id H1234, kind mask)
-/
namespace Cert_H1234

def P : Program := [{ prem := [((.node (.var 0) (.var 0)), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.free (.var 0) (.var 0)) (.var 1)) (.free (.var 0) (.free (.var 1) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 7, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 8, 10], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x x) y) (f x (f y (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1234

/-!
## H1241
Law as stored: x = (((y*z)*w)*((x*(z*z))*x))*(z*z)
Program (stored text, orientation law): S(y,z,h1) & S(h1,w,h2) & S(x,<z,z>,h3) => C(<h2,<h3,x>>,<z,z>,x)
Provenance: runs8/sweep/clause.jsonl:1280 (id H1241, kind mask)
-/
namespace Cert_H1241

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 0), (.node (.var 2) (.var 2)), (.var 6))], head := ((.node (.var 5) (.node (.var 6) (.var 0))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 3)) (.node (.node (.var 0) (.node (.var 2) (.var 2))) (.var 0))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.opq (.opq (.var 1) (.var 2)) (.var 3)) (.free (.opq (.var 0) (.free (.var 2) (.var 2))) (.var 0)))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 4, 5], .clashSub [0, 2, 4, 6, 7], .br [false, false], .split 2 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 4, 5], .clashSub [0, 2, 4, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 4 [false], .clashSub [0, 2, 5, 7], .clashSub [0, 2, 4, 7, 9], .clashSub [1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 4, 5], .clashSub [0, 2, 4, 6, 7], .split 5 [false], .clashSub [0, 2, 4, 6], .clashSub [0, 2, 4, 6, 8], .br [false, false], .split 2 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 3], .split 5 [false], .clashSub [0, 2, 8, 10], .clashSub [0, 2, 4, 10, 12], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 4 [false], .clashSub [0, 2, 5, 7], .clashSub [0, 2, 4, 7, 9], .clashSub [1, 2, 3, 4], .split 8 [false], .clashSub [0, 2, 10, 12], .clashSub [0, 2, 4, 12, 14], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 4, 5], .clashSub [0, 2, 4, 6, 7], .br [false, false], .split 2 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 4, 5], .clashSub [0, 2, 4, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 4 [false], .clashSub [0, 2, 5, 7], .clashSub [0, 2, 4, 7, 9], .clashSub [1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 4, 5], .clashSub [0, 2, 4, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 4, 5], .clashSub [0, 2, 4, 6, 7], .br [false, false], .split 2 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 4, 5], .clashSub [0, 2, 4, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 4 [false], .clashSub [0, 2, 5, 7], .clashSub [0, 2, 4, 7, 9], .clashSub [1, 2, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 4, 5], .clashSub [0, 2, 4, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y z) w) (f (f x (f z z)) x)) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1241

/-!
## H1242
Law as stored: x = y*(y*(((x*x)*(z*(y*x)))*y))
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) => C(y,<y,<<<x,x>,h2>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1281 (id H1242, kind mask)
-/
namespace Cert_H1242

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.var 4)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.node (.var 2) (.node (.var 1) (.var 0)))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.free (.var 0) (.var 0)) (.opq (.var 2) (.opq (.var 1) (.var 0)))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clash, .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3, 6, 7, 8], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [0, 1, 2, 7, 8, 9], .clashSub [1, 2, 3, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f x x) (f z (f y x))) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1242

/-!
## H1245
Law as stored: x = ((y*(((x*y)*(x*(z*y)))*x))*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(z,y,h2) & S(x,h2,h3) => C(<<y,<<h1,h3>,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1284 (id H1245, kind mask)
-/
namespace Cert_H1245

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.var 1) (.node (.node (.var 3) (.var 5)) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.node (.var 2) (.var 1)))) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.opq (.var 0) (.var 1)) (.opq (.var 0) (.opq (.var 2) (.var 1)))) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 2, 3, 4, 7], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 7], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 2, 3, 7], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 2, 3, 10], .clashSub [0, 2, 3, 4, 11], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 2, 3, 8, 9], .clashSub [1, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 2, 3, 10, 11], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [0, 1, 2, 11, 12], .clashSub [0, 2, 3, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f x y) (f x (f z y))) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1245

/-!
## H1246
Law as stored: x = y*((x*(z*x))*(y*y))
Program (stored text, orientation law): S(z,x,h1) => C(y,<<x,h1>,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1285 (id H1246, kind mask)
-/
namespace Cert_H1246

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f z x)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1246

/-!
## H1250
Law as stored: x = (((((y*y)*(z*y))*(y*y))*y)*x)*y
Program (stored text, orientation law): S(z,y,h1) & S(<y,y>,h1,h2) => C(<<<h2,<y,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1289 (id H1250, kind mask)
-/
namespace Cert_H1250

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.node (.var 1) (.var 1)), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 1))) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 1))) (.free (.var 1) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 3, 5], .clashSub [0, 2, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1], .clashSub [0, 3, 7], .clashSub [0, 1, 2, 4, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 3, 5, 6, 12], .clashSub [0, 1], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 2, 4, 5, 10], .clashSub [0, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) (f z y)) (f y y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1250

/-!
## H1252
Law as stored: x = ((((y*(x*z))*y)*x)*y)*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) => C(<<<h2,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1291 (id H1252, kind mask)
-/
namespace Cert_H1252

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f x z)) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1252

/-!
## H1257
Law as stored: x = y*(x*(y*(y*((x*(y*z))*y))))
Program (stored text, orientation law): S(y,z,h1) & S(x,h1,h2) & S(h2,y,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:1296 (id H1257, kind mask)
-/
namespace Cert_H1257

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 2))) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 0) (.opq (.var 1) (.var 2))) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.node (.var 0) (.node (.var 1) (.var 2))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 6, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f x (f y z)) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1257

/-!
## H1262
Law as stored: x = y*(y*((((x*z)*y)*(x*(y*x)))*y))
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) & S(y,x,h3) => C(y,<y,<<h2,<x,h3>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:1301 (id H1262, kind mask)
-/
namespace Cert_H1262

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 1), (.var 0), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 4) (.node (.var 0) (.var 5))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 2)) (.var 1)) (.node (.var 0) (.node (.var 1) (.var 0)))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.opq (.var 0) (.var 2)) (.var 1)) (.free (.var 0) (.opq (.var 1) (.var 0)))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 5], .clashSub [1, 2, 3, 6], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 7], .clashSub [1, 2, 3, 8], .br [false, true], .clashSub [1, 2, 4, 5, 6], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11], .clashSub [1, 2, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 6, 8], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 5], .clashSub [1, 2, 3, 6], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 7], .clashSub [1, 2, 3, 8], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 10], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 12], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 6, 8], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f (f x z) y) (f x (f y x))) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1262

/-!
## H1266
Law as stored: x = y*(x*((z*w)*(w*(y*(x*(w*w))))))
Program (stored text, orientation law): S(z,w,h1) => C(y,<x,<h1,<w,<y,<x,<w,w>>>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1305 (id H1266, kind mask)
-/
namespace Cert_H1266

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 4) (.node (.var 3) (.node (.var 1) (.node (.var 0) (.node (.var 3) (.var 3))))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.var 3)) (.node (.var 3) (.node (.var 1) (.node (.var 0) (.node (.var 3) (.var 3))))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 2) (.var 3)) (.free (.var 3) (.free (.var 1) (.free (.var 0) (.free (.var 3) (.var 3)))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [1, 2], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 6], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f (f z w) (f w (f y (f x (f w w)))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1266

/-!
## H1270
Law as stored: x = (y*(x*x))*(((y*y)*(z*z))*(y*z))
Program (stored text, orientation law): S(y,z,h1) => C(<y,<x,x>>,<<<y,y>,<z,z>>,h1>,x)
Provenance: runs8/sweep/clause.jsonl:1309 (id H1270, kind mask)
-/
namespace Cert_H1270

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 2))) (.var 3)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 2))) (.node (.var 1) (.var 2))))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.free (.var 2) (.var 2))) (.opq (.var 1) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .clashSub [0, 1], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f (f y y) (f z z)) (f y z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1270

/-!
## H1307
Law as stored: x = ((((y*z)*(x*y))*x)*(y*y))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) & S(h1,h2,h3) => C(<<h3,x>,<y,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1345 (id H1307, kind mask)
-/
namespace Cert_H1307

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.var 0)) (.node (.var 1) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 1))) (.var 0)) (.node (.var 1) (.var 1))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.var 2)) (.opq (.var 0) (.var 1))) (.var 0)) (.free (.var 1) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 8, 9, 10], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 12], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .split 1 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 6, 7, 9, 10, 11], .clashSub [0, 2, 3, 5, 8, 9, 11, 12, 13], .split 0 [false], .clashSub [0, 1, 3, 5, 8, 9, 11, 12, 13], .clashSub [0, 2, 3, 5, 7, 10, 11, 13, 14, 15], .clashSub [0, 1, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 1], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 10, 11, 12], .split 0 [false], .clashSub [0, 1, 3, 5, 8, 9, 10, 13, 14, 15], .clashSub [0, 2, 3, 5, 7, 10, 11, 12, 15, 16, 17], .clashSub [0, 1, 3, 6, 7, 8, 11, 12, 13], .br [false, false], .br [false, true], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 4, 5, 6, 7], .split 1 [false], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 2, 3, 4, 6, 7, 9], .clashSub [0, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14], .clashSub [0, 2, 4, 6, 8, 10, 11, 12, 13], .clashSub [0, 1, 4, 5, 6, 7, 9, 10, 11, 12], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10, 11], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13], .clashSub [1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 8, 9, 10, 11], .split 0 [false], .clashSub [0, 1, 3, 5, 8, 9, 11, 12, 13, 14], .clashSub [0, 2, 3, 5, 7, 10, 11, 13, 14, 15, 16], .clashSub [0, 1, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 3, 6, 7, 8, 9], .clashSub [0, 1], .clashSub [0, 3, 5, 6, 7, 8, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f x y)) x) (f y y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1307

/-!
## H1308
Law as stored: x = ((((y*y)*(z*z))*x)*(z*x))*z
Program (stored text, orientation law): S(z,x,h1) => C(<<<<y,y>,<z,z>>,x>,h1>,z,x)
Provenance: runs8/sweep/clause.jsonl:1346 (id H1308, kind mask)
-/
namespace Cert_H1308

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 2))) (.var 0)) (.var 3)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 2))) (.var 0)) (.node (.var 2) (.var 0))) (.var 2))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.free (.var 2) (.var 2))) (.var 0)) (.opq (.var 2) (.var 0)))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 7], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f z z)) x) (f z x)) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1308

/-!
## H1314
Law as stored: x = (y*((((y*y)*x)*(y*(x*z)))*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) => C(<y,<<<<y,y>,x>,h2>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1352 (id H1314, kind mask)
-/
namespace Cert_H1314

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.var 4)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 0) (.var 2)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.free (.var 1) (.var 1)) (.var 0)) (.opq (.var 1) (.opq (.var 0) (.var 2)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.clash, .clashSub [0, 2], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 3, 8, 9], .br [false, false], .clashSub [0, 4, 6], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 6, 8], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [0, 1, 2, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f y y) x) (f y (f x z))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1314

/-!
## H1317
Law as stored: x = (y*z)*(x*(z*((w*z)*(x*z))))
Program (stored text, orientation law): S(y,z,h1) & S(w,z,h2) & S(x,z,h3) => C(h1,<x,<z,<h2,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:1355 (id H1317, kind mask)
-/
namespace Cert_H1317

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 3), (.var 2), (.var 5)), ((.var 0), (.var 2), (.var 6))], head := ((.var 4), (.node (.var 0) (.node (.var 2) (.node (.var 5) (.var 6)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.node (.var 3) (.var 2)) (.node (.var 0) (.var 2))))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.opq (.var 3) (.var 2)) (.opq (.var 0) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 3) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 4, 5, 6, 7, 8, 9], .split 2 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .split 1 [true], .clashSub [0, 3, 4, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 9, 10, 11, 12], .clashSub [1, 2, 3, 4, 8, 9, 11, 12, 13, 14, 15], .clashSub [1, 2, 3, 4, 7, 8, 9, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .split 2 [true], .clashSub [0, 2, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 4, 7, 8, 9, 11, 12], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .split 1 [false], .clashSub [0, 5, 6, 7, 8, 10], .split 0 [true], .split 0 [false], .clashSub [0, 1, 8, 9, 10, 11, 13, 14, 15], .clashSub [1, 2, 3, 10, 11, 12, 13, 15, 16, 17], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], .split 0 [false], .split 1 [false], .clashSub [0, 1, 8, 17, 18, 19, 22, 23], .clashSub [1, 2, 3, 5, 6, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], .split 0 [false], .clashSub [0, 2, 3, 7, 10, 19, 20, 21, 24, 25], .clashSub [1, 2, 4, 5, 7, 8, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], .split 1 [false], .clashSub [0, 2, 3, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], .clashSub [1, 2, 4, 5, 8, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], .split 0 [false], .split 1 [false], .clashSub [0, 1, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], .split 0 [false], .split 1 [false], .clashSub [0, 1, 10, 19, 20, 21, 24, 25], .clashSub [1, 2, 3, 5, 6, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], .split 0 [false], .clashSub [0, 2, 3, 7, 12, 21, 22, 23, 26, 27], .clashSub [1, 2, 4, 5, 7, 8, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], .split 1 [false], .clashSub [0, 2, 3, 8, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], .clashSub [1, 2, 4, 5, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 4, 5, 6, 7, 8, 9], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7, 8, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 7, 8, 10], .split 0 [false], .split 1 [false], .clashSub [0, 3, 4, 5, 7, 8, 10], .split 3 [true], .clashSub [0, 4, 5, 6, 7, 8, 10], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 13], .clashSub [1, 2, 3, 4, 9, 10, 11, 12, 13, 15], .clashSub [1, 2, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7, 8, 10], .split 1 [true], .clashSub [0, 5, 6, 7, 8, 10], .split 0 [false], .split 1 [false], .clashSub [0, 3, 4, 9, 10, 11, 12, 14, 15, 17], .split 4 [false], .clashSub [0, 4, 5, 6, 12, 13, 14, 17, 18, 20], .split 6 [false], .clashSub [0, 7, 8, 9, 15, 16, 17, 21, 23], .split 1 [false], .split 1 [false], .clashSub [0, 1, 11, 12, 13, 18, 19, 20, 23, 24], .clashSub [1, 2, 3, 13, 14, 15, 20, 21, 22, 25, 26], .split 1 [false], .clashSub [0, 2, 3, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 29], .clashSub [1, 2, 4, 5, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 31], .clashSub [1, 2, 3, 4, 10, 11, 12, 16, 18], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 4, 5, 6, 7, 8, 9], .split 2 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .split 1 [true], .clashSub [0, 3, 4, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 9, 10, 11, 12], .clashSub [1, 2, 3, 4, 8, 9, 11, 12, 13, 14, 15], .clashSub [1, 2, 3, 4, 7, 8, 9, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .split 2 [true], .clashSub [0, 2, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 4, 7, 8, 9, 11, 12], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .split 1 [false], .clashSub [0, 5, 6, 7, 8, 10], .split 0 [true], .split 0 [false], .clashSub [0, 1, 8, 9, 10, 11, 13, 14, 15], .clashSub [1, 2, 3, 10, 11, 12, 13, 15, 16, 17], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], .split 0 [false], .split 1 [false], .clashSub [0, 1, 8, 17, 18, 19, 22, 23], .clashSub [1, 2, 3, 5, 6, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], .split 0 [false], .clashSub [0, 2, 3, 7, 10, 19, 20, 21, 24, 25], .clashSub [1, 2, 4, 5, 7, 8, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], .split 1 [false], .clashSub [0, 2, 3, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], .clashSub [1, 2, 4, 5, 8, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], .split 0 [false], .split 1 [false], .clashSub [0, 1, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], .split 0 [false], .split 1 [false], .clashSub [0, 1, 10, 19, 20, 21, 24, 25], .clashSub [1, 2, 3, 5, 6, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], .split 0 [false], .clashSub [0, 2, 3, 7, 12, 21, 22, 23, 26, 27], .clashSub [1, 2, 4, 5, 7, 8, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], .split 1 [false], .clashSub [0, 2, 3, 8, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], .clashSub [1, 2, 4, 5, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 4, 5, 6, 7, 8, 9], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7, 8, 10], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 7, 8, 10], .split 0 [false], .split 1 [false], .clashSub [0, 3, 4, 5, 7, 8, 10], .split 3 [true], .clashSub [0, 4, 5, 6, 7, 8, 10], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 13], .clashSub [1, 2, 3, 4, 9, 10, 11, 12, 13, 15], .clashSub [1, 2, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7, 8, 10], .split 1 [true], .clashSub [0, 5, 6, 7, 8, 10], .split 0 [false], .split 1 [false], .clashSub [0, 3, 4, 9, 10, 11, 12, 14, 15, 17], .split 4 [false], .clashSub [0, 4, 5, 6, 12, 13, 14, 17, 18, 20], .split 6 [false], .clashSub [0, 7, 8, 9, 15, 16, 17, 21, 23], .split 8 [true], .clashSub [0, 10, 11, 12, 18, 19, 20, 24, 26, 29], .split 0 [false], .clashSub [0, 1, 2, 13, 14, 15, 21, 22, 23, 27, 29, 32], .clashSub [1, 2, 3, 4, 15, 16, 17, 23, 24, 25, 29, 31, 34], .clashSub [1, 2, 3, 4, 10, 11, 12, 16, 18]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y z) (f x (f z (f (f w z) (f x z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1317

#print axioms Cert_H1222.model
#print axioms Cert_H1223.model
#print axioms Cert_H1227.model
#print axioms Cert_H1233.model
#print axioms Cert_H1234.model
#print axioms Cert_H1241.model
#print axioms Cert_H1242.model
#print axioms Cert_H1245.model
#print axioms Cert_H1246.model
#print axioms Cert_H1250.model
#print axioms Cert_H1252.model
#print axioms Cert_H1257.model
#print axioms Cert_H1262.model
#print axioms Cert_H1266.model
#print axioms Cert_H1270.model
#print axioms Cert_H1307.model
#print axioms Cert_H1308.model
#print axioms Cert_H1314.model
#print axioms Cert_H1317.model

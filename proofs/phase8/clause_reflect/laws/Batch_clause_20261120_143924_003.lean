import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_143924_003
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0176
Law as stored: x = ((y*z)*z)*(z*((x*(w*x))*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,z,h2) & S(w,x,h3) => C(h2,<z,<<x,h3>,<z,z>>>,x)
Provenance: runs8/sweep/clause.jsonl:224 (id H0176, kind mask)
-/
namespace Cert_H0176

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 2), (.var 5)), ((.var 3), (.var 0), (.var 6))], head := ((.var 5), (.node (.var 2) (.node (.node (.var 0) (.var 6)) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.node (.var 2) (.node (.node (.var 0) (.node (.var 3) (.var 0))) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.opq (.var 1) (.var 2)) (.var 2))
def m1 : MTm := (.free (.var 2) (.free (.free (.var 0) (.opq (.var 3) (.var 0))) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2)))), (.var (.opq (.node (.var 3) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 4, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 4, 5, 6, 7, 8, 10], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .clashSub [1, 2, 3, 9], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .clashSub [1, 2, 3, 11], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .clashSub [1, 2, 3, 11], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2], .clashSub [1, 2, 3, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y z) z) (f z (f (f x (f w x)) (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0176

/-!
## H0180
Law as stored: x = (((y*((x*y)*z))*x)*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(h1,z,h2) & S(y,h2,h3) => C(<<h3,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:228 (id H0180, kind mask)
-/
namespace Cert_H0180

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 2))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.opq (.var 0) (.var 1)) (.var 2))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clash, .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 8 [false], .clashSub [0, 1, 2, 3, 4, 7, 9], .clashSub [0, 2, 3, 4, 5, 6, 9, 11], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 2, 8, 9], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f x y) z)) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0180

/-!
## H0183
Law as stored: x = y*((x*((y*(x*x))*x))*((z*y)*y))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(y,<<x,<<y,<x,x>>,x>>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:231 (id H0183, kind mask)
-/
namespace Cert_H0183

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.var 0))) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.var 0))) (.node (.node (.var 2) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.var 1) (.free (.var 0) (.var 0))) (.var 0))) (.opq (.opq (.var 2) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.clash, .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 4, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y (f x x)) x)) (f (f z y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0183

/-!
## H0184
Law as stored: x = (y*z)*(x*(z*((z*z)*(x*z))))
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) => C(h1,<x,<z,<<z,z>,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:232 (id H0184, kind mask)
-/
namespace Cert_H0184

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 3), (.node (.var 0) (.node (.var 2) (.node (.node (.var 2) (.var 2)) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.node (.var 2) (.var 2)) (.node (.var 0) (.var 2))))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.free (.var 2) (.var 2)) (.opq (.var 0) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .split 1 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 7, 8, 9, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .split 1 [true], .clashSub [0, 2, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 4, 7, 8, 9, 11, 12], .clashSub [1, 2, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .split 1 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 7, 8, 9, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .split 1 [true], .clashSub [0, 2, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 4, 7, 8, 9, 11, 12], .clashSub [1, 2, 3, 4, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f z (f (f z z) (f x z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0184

/-!
## H0186
Law as stored: x = (y*z)*(x*((y*z)*(z*(x*z))))
Program (stored text, orientation law): S(y,z,h1) & S(y,z,h2) & S(x,z,h3) => C(h1,<x,<h2,<z,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:234 (id H0186, kind mask)
-/
namespace Cert_H0186

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 0), (.var 2), (.var 5))], head := ((.var 3), (.node (.var 0) (.node (.var 4) (.node (.var 2) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.node (.var 0) (.var 2))))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 1) (.var 2)) (.free (.var 2) (.opq (.var 0) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 11], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 8], .clashSub [1, 2, 3, 4, 5, 6, 8, 10], .split 2 [true], .clashSub [0, 2, 3, 4, 5, 7, 9], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 10, 12], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 12, 14], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 8, 10], .clashSub [1, 2, 3, 4, 5, 6, 10, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 11], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 10, 12], .clashSub [1, 2, 3, 4, 5, 6, 8, 12, 14], .split 2 [true], .clashSub [0, 2, 3, 4, 5, 7, 11, 13], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 6, 7, 8, 9, 11, 15, 17], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 9, 10, 11, 12, 14, 18, 20], .clashSub [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 14, 16, 20, 22], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 12, 16, 18]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f (f y z) (f z (f x z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0186

/-!
## H0191
Law as stored: x = y*((x*((z*(x*((y*x)*y)))*y))*y)
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) => C(y,<<x,<<z,<x,h2>>,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:239 (id H0191, kind mask)
-/
namespace Cert_H0191

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 0) (.var 4))) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 0) (.node (.node (.var 1) (.var 0)) (.var 1)))) (.var 1))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.var 2) (.free (.var 0) (.opq (.opq (.var 1) (.var 0)) (.var 1)))) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clash, .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 8], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z (f x (f (f y x) y))) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0191

/-!
## H0195
Law as stored: x = y*((x*((z*y)*x))*((y*y)*y))
Program (stored text, orientation law): S(z,y,h1) & S(h1,x,h2) => C(y,<<x,h2>,<<y,y>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:243 (id H0195, kind mask)
-/
namespace Cert_H0195

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.node (.var 1) (.var 1)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.var 0))) (.node (.node (.var 1) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 1)) (.var 0))) (.free (.free (.var 1) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 6, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z y) x)) (f (f y y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0195

/-!
## H0199
Law as stored: x = (((y*(z*y))*y)*((x*w)*x))*(y*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) & S(x,w,h3) => C(<<h2,y>,<h3,x>>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:247 (id H0199, kind mask)
-/
namespace Cert_H0199

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 0), (.var 3), (.var 6))], head := ((.node (.node (.var 5) (.var 1)) (.node (.var 6) (.var 0))), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.node (.node (.var 0) (.var 3)) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.var 1)) (.free (.opq (.var 0) (.var 3)) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 0) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .clashSub [0, 1, 3, 6], .clashSub [0, 2, 3, 5, 8], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y (f z y)) y) (f (f x w) x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0199

/-!
## H0202
Law as stored: x = y*(x*(y*((y*x)*(z*(x*y)))))
Program (stored text, orientation law): S(y,x,h1) & S(x,y,h2) & S(z,h2,h3) => C(y,<x,<y,<h1,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:250 (id H0202, kind mask)
-/
namespace Cert_H0202

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 3) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.node (.var 0) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.opq (.var 1) (.var 0)) (.opq (.var 2) (.opq (.var 0) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clash, .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clash, .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 3, 10], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3, 4, 6], .split 0 [false], .clash, .clashSub [1, 2, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 3, 6, 8], .split 0 [false], .clashSub [0, 3, 4, 6, 7], .clashSub [0, 1, 5, 6, 8, 9], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f y x) (f z (f x y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0202

/-!
## H0205
Law as stored: x = (((y*y)*z)*(((x*y)*x)*y))*y
Program (stored text, orientation law): S(x,y,h1) => C(<<<y,y>,z>,<<h1,x>,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:253 (id H0205, kind mask)
-/
namespace Cert_H0205

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.var 3) (.var 0)) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.var 1))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) z) (f (f (f x y) x) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0205

/-!
## H0207
Law as stored: x = (y*(((x*(y*y))*(z*x))*x))*y
Program (stored text, orientation law): S(x,<y,y>,h1) & S(z,x,h2) & S(h1,h2,h3) => C(<y,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:255 (id H0207, kind mask)
-/
namespace Cert_H0207

def P : Program := [{ prem := [((.var 0), (.node (.var 1) (.var 1)), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 2) (.var 0))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.opq (.var 0) (.free (.var 1) (.var 1))) (.opq (.var 2) (.var 0))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 1))))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3, 7, 8], .split 3 [false], .split 4 [false], .clashSub [0, 1, 5, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 12, 13], .clashSub [0, 1, 3, 4, 5, 6, 11], .clashSub [0, 1, 2, 3, 4, 9, 10], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 8, 9, 10], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f x (f y y)) (f z x)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0207

/-!
## H0208
Law as stored: x = y*(y*(x*(((y*z)*(y*x))*y)))
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) & S(h1,h2,h3) & S(h3,y,h4) => C(y,<y,<x,h4>>,x)
Provenance: runs8/sweep/clause.jsonl:256 (id H0208, kind mask)
-/
namespace Cert_H0208

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.var 6))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 0))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.opq (.opq (.opq (.var 1) (.var 2)) (.opq (.var 1) (.var 0))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3, 4], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 6, 7], .clashSub [1, 2, 3, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 4, 9, 10], .clashSub [0, 1, 2, 10, 11], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .split 11 [false], .clashSub [0, 1, 2, 3, 5, 8, 9], .clashSub [1, 2, 3, 4, 5, 7, 10, 11], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 4, 7, 8], .clashSub [0, 1, 2, 8, 9], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 4, 9, 10], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f (f y z) (f y x)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0208

/-!
## H0210
Law as stored: x = ((((y*z)*y)*y)*((x*(y*x))*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) & S(x,h2,h3) => C(<<<h1,y>,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:258 (id H0210, kind mask)
-/
namespace Cert_H0210

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.opq (.var 1) (.var 0))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .clash, .clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 7, 8, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 5, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 7, 8, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 9, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) y) (f (f x (f y x)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0210

/-!
## H0214
Law as stored: x = ((((y*(z*w))*y)*x)*y)*y
Program (stored text, orientation law): S(z,w,h1) & S(y,h1,h2) => C(<<<h2,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:263 (id H0214, kind mask)
-/
namespace Cert_H0214

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 3))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 3))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 3)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f z w)) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0214

/-!
## H0217
Law as stored: x = ((y*y)*((x*(((z*w)*z)*y))*x))*y
Program (stored text, orientation law): S(z,w,h1) & S(x,<<h1,z>,y>,h2) => C(<<y,y>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:265 (id H0217, kind mask)
-/
namespace Cert_H0217

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.node (.node (.var 4) (.var 2)) (.var 1)), (.var 5))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 3)) (.var 2)) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.free (.free (.opq (.var 2) (.var 3)) (.var 2)) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.node (.node (.var 2) (.var 3)) (.var 2)) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 9], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 8], .clashSub [0, 2, 3, 4, 6, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y y) (f (f x (f (f (f z w) z) y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0217

/-!
## H0219
Law as stored: x = ((((y*z)*y)*(y*y))*((x*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<<<h1,y>,<y,y>>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:267 (id H0219, kind mask)
-/
namespace Cert_H0219

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 1)) (.node (.var 1) (.var 1))) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 1) (.var 1))) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.var 1) (.var 1))) (.free (.opq (.var 0) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 4, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 6, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f y y)) (f (f x y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0219

/-!
## H0220
Law as stored: x = y*((x*((x*z)*x))*(y*(x*y)))
Program (stored text, orientation law): S(x,z,h1) & S(h1,x,h2) & S(x,y,h3) => C(y,<<x,h2>,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:268 (id H0220, kind mask)
-/
namespace Cert_H0220

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.var 0))) (.node (.var 1) (.node (.var 0) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 0) (.var 2)) (.var 0))) (.free (.var 1) (.opq (.var 0) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f x z) x)) (f y (f x y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0220

/-!
## H0224
Law as stored: x = (((((y*y)*z)*x)*y)*(y*x))*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<<<y,y>,z>,x>,y>,h1>,y,x)
Provenance: runs8/sweep/clause.jsonl:272 (id H0224, kind mask)
-/
namespace Cert_H0224

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 1)) (.var 3)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 1)) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.var 0)) (.var 1)) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 2, 3], .clash, .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 3, 4, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) z) x) y) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0224

#print axioms Cert_H0176.model
#print axioms Cert_H0180.model
#print axioms Cert_H0183.model
#print axioms Cert_H0184.model
#print axioms Cert_H0186.model
#print axioms Cert_H0191.model
#print axioms Cert_H0195.model
#print axioms Cert_H0199.model
#print axioms Cert_H0202.model
#print axioms Cert_H0205.model
#print axioms Cert_H0207.model
#print axioms Cert_H0208.model
#print axioms Cert_H0210.model
#print axioms Cert_H0214.model
#print axioms Cert_H0217.model
#print axioms Cert_H0219.model
#print axioms Cert_H0220.model
#print axioms Cert_H0224.model

import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145253_040
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H3198
Law as stored: x = (y*((z*w)*w))*(x*(w*(w*w)))
Program (stored text, orientation law): S(z,w,h1) & S(h1,w,h2) & S(y,h2,h3) => C(h3,<x,<w,<w,w>>>,x)
Provenance: runs8/sweep/clause.jsonl:3200 (id H3198, kind mask)
-/
namespace Cert_H3198

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.var 6), (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 3))) (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))))
def m0 : MTm := (.opq (.var 1) (.opq (.opq (.var 2) (.var 3)) (.var 3)))
def m1 : MTm := (.free (.var 0) (.free (.var 3) (.free (.var 3) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 3)))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [1, 3, 5], .split 0 [false], .clashSub [0, 2, 3, 7, 8], .clashSub [1, 2, 4, 5, 9, 10], .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 3, 5], .split 0 [false], .clashSub [0, 2, 3, 7, 8, 9], .clashSub [1, 2, 4, 5, 9, 10, 11], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f z w) w)) (f x (f w (f w w))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3198

/-!
## H3203
Law as stored: x = (y*((y*(x*x))*x))*((y*(z*x))*y)
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) => C(<y,<<y,<x,x>>,x>>,<h2,y>,x)
Provenance: runs8/sweep/clause.jsonl:3205 (id H3203, kind mask)
-/
namespace Cert_H3203

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.var 0))), (.node (.var 4) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.var 0))) (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 1) (.free (.var 0) (.var 0))) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 2) (.var 0))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.clash, .split 1 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 4, 5, 6, 7], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f x x)) x)) (f (f y (f z x)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3203

/-!
## H3210
Law as stored: x = (y*y)*(y*((x*(z*x))*(y*(y*y))))
Program (stored text, orientation law): S(z,x,h1) => C(<y,y>,<y,<<x,h1>,<y,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3212 (id H3210, kind mask)
-/
namespace Cert_H3210

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.node (.var 1) (.var 1)), (.node (.var 1) (.node (.node (.var 0) (.var 3)) (.node (.var 1) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.var 1) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [1, 5], .clashSub [1, 2, 6], .clashSub [1, 2, 3, 7], .clashSub [0, 4], .clashSub [0, 1], .clashSub [1, 7], .clashSub [1, 2, 8], .clashSub [1, 2, 3, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f y (f (f x (f z x)) (f y (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3210

/-!
## H3215
Law as stored: x = ((y*z)*(((x*y)*(x*x))*y))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<h1,<<h2,<x,x>>,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3217 (id H3215, kind mask)
-/
namespace Cert_H3215

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.var 3) (.node (.node (.var 4) (.node (.var 0) (.var 0))) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.opq (.var 0) (.var 1)) (.free (.var 0) (.var 0))) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 2, 3, 4, 5, 9], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 2, 3, 4, 5, 11], .br [false, false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f (f x y) (f x x)) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3215

/-!
## H3217
Law as stored: x = (((y*y)*((y*x)*x))*x)*(z*z)
Program (stored text, orientation law): S(y,x,h1) & S(h1,x,h2) => C(<<<y,y>,h2>,x>,<z,z>,x)
Provenance: runs8/sweep/clause.jsonl:3219 (id H3217, kind mask)
-/
namespace Cert_H3217

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 4)) (.var 0)), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 1) (.var 0)) (.var 0))) (.var 0)) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.opq (.var 1) (.var 0)) (.var 0))) (.var 0))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 0))))]
def I : List Ins := [.split 1 [false], .clash, .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .br [false, false], .br [false, false], .clashSub [1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [1, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 10], .clashSub [0, 2, 3, 4, 5, 6, 12], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15], .clashSub [0, 2, 3, 5, 10, 12, 14, 16, 17], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 11], .clashSub [0, 2, 3, 5, 6, 8, 13], .split 1 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .br [false, false], .split 1 [false], .clashSub [0, 1, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 10], .clashSub [0, 2, 3, 4, 5, 6, 12], .split 3 [false], .clashSub [0, 1, 3, 6, 8], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 9, 11], .clashSub [0, 2, 3, 4, 5, 6, 8, 11, 13], .split 1 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 9], .split 0 [false], .clashSub [0, 1, 3, 4, 12], .clashSub [0, 2, 3, 4, 5, 6, 14], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 11, 13], .clashSub [0, 2, 3, 5, 6, 8, 15], .split 1 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f (f y x) x)) x) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3217

/-!
## H3232
Law as stored: x = ((y*(y*((y*x)*z)))*x)*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) & S(y,h2,h3) => C(<<y,h3>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3234 (id H3232, kind mask)
-/
namespace Cert_H3232

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 1) (.var 5)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.var 2)))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.opq (.var 1) (.opq (.opq (.var 1) (.var 0)) (.var 2)))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [0, 1, 3, 5, 6], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [0, 1, 3, 5, 6], .split 3 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 9, 11], .clashSub [0, 2, 3, 4, 5, 8, 11, 13], .clashSub [0, 1, 3, 4], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 8, 11, 13], .clashSub [0, 2, 3, 4, 6, 7, 10, 13, 15], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 10, 13, 15], .split 0 [false], .clashSub [0, 1, 2, 11], .clashSub [0, 2, 3, 4, 13, 15, 16, 17, 18, 20], .split 3 [false], .clashSub [0, 1, 2, 6, 9, 11], .split 2 [false], .clashSub [0, 1, 2, 7], .clashSub [0, 2, 3, 4, 9, 11, 12, 13, 14, 16], .clashSub [0, 1, 4, 5, 6, 7, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 8, 9], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y (f (f y x) z))) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3232

/-!
## H3233
Law as stored: x = (((y*(x*(z*y)))*((x*x)*y))*x)*y
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) & S(y,h2,h3) => C(<<h3,<<x,x>,y>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3235 (id H3233, kind mask)
-/
namespace Cert_H3233

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.var 5) (.node (.node (.var 0) (.var 0)) (.var 1))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 1)))) (.node (.node (.var 0) (.var 0)) (.var 1))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 0) (.opq (.var 2) (.var 1)))) (.free (.free (.var 0) (.var 0)) (.var 1))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 5, 6], .br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f x (f z y))) (f (f x x) y)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3233

/-!
## H3240
Law as stored: x = y*(y*((x*(z*x))*(y*(y*y))))
Program (stored text, orientation law): S(z,x,h1) => C(y,<y,<<x,h1>,<y,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:3242 (id H3240, kind mask)
-/
namespace Cert_H3240

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.var 3)) (.node (.var 1) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.var 1) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.var 1) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x (f z x)) (f y (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3240

/-!
## H3241
Law as stored: x = y*(y*(x*((z*(y*x))*y)))
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) & S(h2,y,h3) => C(y,<y,<x,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:3243 (id H3241, kind mask)
-/
namespace Cert_H3241

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.opq (.opq (.var 2) (.opq (.var 1) (.var 0))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clash, .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .split 8 [false], .clashSub [0, 1, 2, 3, 5, 8, 9], .clashSub [1, 2, 3, 4, 5, 7, 10, 11], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 4, 7, 8], .clashSub [0, 1, 2, 8, 9], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 4, 9, 10], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f z (f y x)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3241

/-!
## H3243
Law as stored: x = (((y*z)*((y*y)*x))*((x*x)*y))*y
Program (stored text, orientation law): S(y,z,h1) => C(<<h1,<<y,y>,x>>,<<x,x>,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3245 (id H3243, kind mask)
-/
namespace Cert_H3243

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.var 3) (.node (.node (.var 1) (.var 1)) (.var 0))) (.node (.node (.var 0) (.var 0)) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.var 1)) (.var 0))) (.node (.node (.var 0) (.var 0)) (.var 1))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 1) (.var 1)) (.var 0))) (.free (.free (.var 0) (.var 0)) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clash, .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) (f (f y y) x)) (f (f x x) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3243

/-!
## H3244
Law as stored: x = y*((x*((z*z)*((y*y)*x)))*y)
Program (stored text, orientation law): S(<y,y>,x,h1) & S(<z,z>,h1,h2) => C(y,<<x,h2>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3246 (id H3244, kind mask)
-/
namespace Cert_H3244

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 0), (.var 3)), ((.node (.var 2) (.var 2)), (.var 3), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 2)) (.node (.node (.var 1) (.var 1)) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.free (.var 2) (.var 2)) (.opq (.free (.var 1) (.var 1)) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 2)) (.node (.node (.var 1) (.var 1)) (.var 0)))))]
def I : List Ins := [.clash, .clashSub [0, 1], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .split 2 [false], .split 2 [false], .clashSub [0, 1, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z z) (f (f y y) x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3244

/-!
## H3246
Law as stored: x = ((y*y)*((x*(z*(y*y)))*x))*y
Program (stored text, orientation law): S(z,<y,y>,h1) & S(x,h1,h2) => C(<<y,y>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3248 (id H3246, kind mask)
-/
namespace Cert_H3246

def P : Program := [{ prem := [((.var 2), (.node (.var 1) (.var 1)), (.var 3)), ((.var 0), (.var 3), (.var 4))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.node (.var 1) (.var 1)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.opq (.var 2) (.free (.var 1) (.var 1)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 1))))), (.var (.opq (.node (.var 0) (.node (.var 2) (.node (.var 1) (.var 1))))))]
def I : List Ins := [.clash, .clashSub [0, 1], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 9], .clashSub [0, 2, 3, 11], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 11], .clashSub [0, 2, 3, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f x (f z (f y y))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3246

/-!
## H3247
Law as stored: x = ((y*(((x*y)*(x*x))*z))*y)*y
Program (stored text, orientation law): S(x,y,h1) => C(<<y,<<h1,<x,x>>,z>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3249 (id H3247, kind mask)
-/
namespace Cert_H3247

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.node (.node (.var 1) (.node (.node (.var 3) (.node (.var 0) (.var 0))) (.var 2))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.var 0))) (.var 2))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.opq (.var 0) (.var 1)) (.free (.var 0) (.var 0))) (.var 2))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clash, .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f x y) (f x x)) z)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3247

/-!
## H3258
Law as stored: x = (((((y*x)*z)*y)*((x*y)*x))*y)*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) & S(x,y,h3) => C(<<<h2,y>,<h3,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3259 (id H3258, kind mask)
-/
namespace Cert_H3258

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.node (.var 5) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 1)) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.var 1)) (.free (.opq (.var 0) (.var 1)) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5], .br [false, true], .clashSub [0, 2, 5, 7], .clashSub [0, 4, 5, 6, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 5, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4], .br [false, true], .clashSub [0, 2, 6, 7], .clashSub [0, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 6, 7], .clashSub [0, 1, 2, 3, 5, 6], .br [false, true], .clashSub [0, 2, 8, 9], .clashSub [0, 4, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) z) y) (f (f x y) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3258

/-!
## H3263
Law as stored: x = y*(y*((x*(((z*y)*y)*x))*y))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) & S(h2,x,h3) => C(y,<y,<<x,h3>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3264 (id H3263, kind mask)
-/
namespace Cert_H3263

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.var 5)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.opq (.opq (.var 2) (.var 1)) (.var 1)) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 6, 7, 8, 10], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 11], .clashSub [0, 1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x (f (f (f z y) y) x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3263

/-!
## H3264
Law as stored: x = y*((x*((z*x)*((y*y)*(y*x))))*y)
Program (stored text, orientation law): S(z,x,h1) & S(y,x,h2) & S(<y,y>,h2,h3) => C(y,<<x,<h1,h3>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3265 (id H3264, kind mask)
-/
namespace Cert_H3264

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.node (.var 1) (.var 1)), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 3) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 0))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.var 0)) (.opq (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 0))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 5], .clashSub [1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 6], .split 1 [false], .split 1 [false], .clashSub [0, 3, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5, 7], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 4, 5, 7, 9], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 6], .split 1 [false], .split 1 [false], .clashSub [0, 3, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 7], .br [false, false], .split 0 [false], .clashSub [0, 2, 3, 7], .clashSub [1, 2, 4, 5, 9], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 4, 5, 7, 9, 11], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z x) (f (f y y) (f y x)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3264

/-!
## H3267
Law as stored: x = ((((y*((z*w)*z))*y)*x)*y)*y
Program (stored text, orientation law): S(z,w,h1) & S(y,<h1,z>,h2) => C(<<<h2,y>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:3268 (id H3267, kind mask)
-/
namespace Cert_H3267

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.node (.var 4) (.var 2)), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 2))) (.var 1)) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.free (.opq (.var 2) (.var 3)) (.var 2))) (.var 1)) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 2)))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 3, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f (f z w) z)) y) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3267

/-!
## H3269
Law as stored: x = y*((x*((y*y)*x))*(z*(y*y)))
Program (stored text, orientation law): S(<y,y>,x,h1) & S(z,<y,y>,h2) => C(y,<<x,h1>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:3270 (id H3269, kind mask)
-/
namespace Cert_H3269

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 0), (.var 3)), ((.var 2), (.node (.var 1) (.var 1)), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.var 0))) (.node (.var 2) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.free (.var 1) (.var 1)) (.var 0))) (.opq (.var 2) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 1)))))]
def I : List Ins := [.split 0 [true], .clash, .split 1 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6, 7], .br [false, false], .split 0 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6, 7], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 6, 10, 11], .split 0 [true], .clashSub [0, 1, 2, 3, 5, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 10, 11], .clashSub [1, 2, 3, 4, 6, 7, 8, 10, 12, 13], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6, 7], .br [false, false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 8, 10, 11, 12], .split 1 [true], .clashSub [0, 2, 3, 4, 5, 6, 8, 10, 11], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 11, 13, 14], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 11, 13, 15, 16], .split 1 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 8, 10, 11], .clashSub [1, 2, 3, 4, 5, 6, 8, 10, 12, 13], .split 4 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 10, 12, 13], .clashSub [1, 2, 4, 5, 6, 7, 8, 10, 12, 14, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y y) x)) (f z (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3269

/-!
## H3273
Law as stored: x = ((((y*(z*(w*y)))*y)*y)*x)*(y*y)
Program (stored text, orientation law): S(w,y,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<<<h3,y>,y>,x>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:3274 (id H3273, kind mask)
-/
namespace Cert_H3273

def P : Program := [{ prem := [((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 6) (.var 1)) (.var 1)) (.var 0)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 1)))) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.opq (.var 3) (.var 1)))) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .br [false, false], .br [false, false], .clashSub [0, 2, 6], .split 2 [false], .clashSub [0, 1, 3, 4, 8], .clashSub [0, 2, 3, 5, 6, 10], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .br [false, false], .clashSub [0, 2, 8], .split 2 [false], .clashSub [0, 1, 3, 4, 10], .clashSub [0, 2, 3, 5, 6, 12], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f z (f w y))) y) y) x) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3273

#print axioms Cert_H3198.model
#print axioms Cert_H3203.model
#print axioms Cert_H3210.model
#print axioms Cert_H3215.model
#print axioms Cert_H3217.model
#print axioms Cert_H3232.model
#print axioms Cert_H3233.model
#print axioms Cert_H3240.model
#print axioms Cert_H3241.model
#print axioms Cert_H3243.model
#print axioms Cert_H3244.model
#print axioms Cert_H3246.model
#print axioms Cert_H3247.model
#print axioms Cert_H3258.model
#print axioms Cert_H3263.model
#print axioms Cert_H3264.model
#print axioms Cert_H3267.model
#print axioms Cert_H3269.model
#print axioms Cert_H3273.model

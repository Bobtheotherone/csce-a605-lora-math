import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_143841_002
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0111
Law as stored: x = ((((y*(z*y))*(x*y))*x)*y)*y
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) & S(x,y,h3) & S(h2,h3,h4) => C(<<h4,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:160 (id H0111, kind mask)
-/
namespace Cert_H0111

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5)), ((.var 4), (.var 5), (.var 6))], head := ((.node (.node (.var 6) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.var 0) (.var 1))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.opq (.var 2) (.var 1))) (.opq (.var 0) (.var 1))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 9], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11], .split 2 [false], .split 2 [false], .clashSub [0, 1, 3, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 6, 9, 10], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 7, 8], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6], .split 2 [false], .split 2 [false], .clashSub [0, 1, 3, 8, 9], .split 1 [false], .clashSub [0, 1, 3, 6, 11, 12], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 9, 10], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 9], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 11], .split 2 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 3, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 1, 2, 7, 8], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .split 10 [false], .split 0 [false], .split 0 [false], .split 1 [true], .clashSub [0, 1, 4, 5, 6, 7, 9, 10], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 5, 6], .split 1 [false], .clashSub [0, 1, 3, 5, 8, 9], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3, 6, 7], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 2, 7, 8, 9, 10, 12, 13], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 11, 12, 13, 14, 16, 17], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 8, 9], .clashSub [0, 2, 3, 5, 7, 8, 10, 11, 16, 17, 18, 19, 20], .clashSub [0, 1, 4, 5, 6, 12, 14, 15, 16, 17, 18], .split 0 [true], .clashSub [0, 4, 9, 10, 11, 12, 14, 15], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 8, 13, 14, 15, 16, 18, 19], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7, 8, 10, 11, 16, 17, 18, 19, 20, 21, 22], .clashSub [0, 2, 3, 5, 7, 8, 9, 10, 12, 13, 18, 19, 20, 21, 22, 23, 24], .clashSub [0, 1, 3, 4, 6, 8, 9, 14, 16, 17, 18], .split 1 [false], .clashSub [0, 1, 3, 8, 9, 10, 11, 13, 14], .clashSub [0, 2, 3, 5, 10, 11, 12, 13, 15, 16], .clashSub [0, 1, 9, 10, 11, 13], .clashSub [1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z y)) (f x y)) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0111

/-!
## H0114
Law as stored: x = y*((x*x)*((y*y)*(y*(z*(x*y)))))
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) => C(y,<<x,x>,<<y,y>,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:163 (id H0114, kind mask)
-/
namespace Cert_H0114

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.free (.var 1) (.var 1)) (.free (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.clash, .clashSub [0, 1], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 4, 5, 6, 9], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 2 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 6, 7, 9], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 6, 7, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x x) (f (f y y) (f y (f z (f x y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0114

/-!
## H0117
Law as stored: x = (((y*(y*z))*y)*((x*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(x,y,h3) => C(<<h2,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:166 (id H0117, kind mask)
-/
namespace Cert_H0117

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.var 4) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1)) (.free (.opq (.var 0) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clash, .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10, 11], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y z)) y) (f (f x y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0117

/-!
## H0119
Law as stored: x = (((y*(z*y))*((x*y)*x))*y)*y
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) & S(x,y,h3) => C(<<h2,<h3,x>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:168 (id H0119, kind mask)
-/
namespace Cert_H0119

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.var 4) (.node (.var 5) (.var 0))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.var 0) (.var 1)) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.free (.opq (.var 0) (.var 1)) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 1, 3, 7, 8], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 5, 6], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f z y)) (f (f x y) x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0119

/-!
## H0128
Law as stored: x = ((((y*y)*y)*y)*x)*(y*(y*z))
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<<<<y,y>,y>,y>,x>,h2,x)
Provenance: runs8/sweep/clause.jsonl:177 (id H0128, kind mask)
-/
namespace Cert_H0128

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 2))))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.var 1) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4], .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) y) y) x) (f y (f y z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0128

/-!
## H0130
Law as stored: x = y*((y*z)*((x*(z*(w*x)))*(y*y)))
Program (stored text, orientation law): S(y,z,h1) & S(w,x,h2) & S(z,h2,h3) => C(y,<h1,<<x,h3>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:180 (id H0130, kind mask)
-/
namespace Cert_H0130

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 3), (.var 0), (.var 5)), ((.var 2), (.var 5), (.var 6))], head := ((.var 1), (.node (.var 4) (.node (.node (.var 0) (.var 6)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.node (.var 2) (.node (.var 3) (.var 0)))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.var 0) (.opq (.var 2) (.opq (.var 3) (.var 0)))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 3) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12], .split 1 [false], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 7, 8, 10, 11], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 3, 4, 6, 8, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 7, 8, 10, 11], .clashSub [0, 1, 2, 3, 9], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14], .split 1 [false], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 7, 8, 10, 11], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 3, 4, 6, 8, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 7, 8, 10, 11], .clashSub [0, 1, 2, 3, 11], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 7, 8], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 10], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 9, 10], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 11, 12], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f y z) (f (f x (f z (f w x))) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0130

/-!
## H0137
Law as stored: x = (((y*z)*y)*(y*((x*y)*x)))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<<h1,y>,<y,<h2,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:186 (id H0137, kind mask)
-/
namespace Cert_H0137

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.node (.var 3) (.var 1)) (.node (.var 1) (.node (.var 4) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) y) (f y (f (f x y) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0137

/-!
## H0144
Law as stored: x = (((((y*y)*z)*(x*y))*x)*y)*y
Program (stored text, orientation law): S(x,y,h1) => C(<<<<<y,y>,z>,h1>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:192 (id H0144, kind mask)
-/
namespace Cert_H0144

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 3)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 0) (.var 1))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.opq (.var 0) (.var 1))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .clashSub [0, 2], .br [false, false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 6, 7], .clashSub [0, 1, 3, 8, 9], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 2, 3, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) z) (f x y)) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0144

/-!
## H0145
Law as stored: x = ((y*(y*z))*(((y*y)*x)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<h2,<<<y,y>,x>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:193 (id H0145, kind mask)
-/
namespace Cert_H0145

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 4) (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.free (.free (.var 1) (.var 1)) (.var 0)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2], .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y z)) (f (f (f y y) x) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0145

/-!
## H0149
Law as stored: x = ((((y*z)*(y*y))*x)*(y*w))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,w,h2) => C(<<<h1,<y,y>>,x>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:197 (id H0149, kind mask)
-/
namespace Cert_H0149

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 3), (.var 5))], head := ((.node (.node (.node (.var 4) (.node (.var 1) (.var 1))) (.var 0)) (.var 5)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 1))) (.var 0)) (.node (.var 1) (.var 3))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.free (.var 1) (.var 1))) (.var 0)) (.opq (.var 1) (.var 3)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clash, .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 11], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 5, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) (f y y)) x) (f y w)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0149

/-!
## H0150
Law as stored: x = (y*(((x*(y*y))*(z*y))*x))*y
Program (stored text, orientation law): S(x,<y,y>,h1) & S(z,y,h2) & S(h1,h2,h3) => C(<y,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:198 (id H0150, kind mask)
-/
namespace Cert_H0150

def P : Program := [{ prem := [((.var 0), (.node (.var 1) (.var 1)), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 2) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.opq (.var 0) (.free (.var 1) (.var 1))) (.opq (.var 2) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 1))))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 6, 7], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 4, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3, 7, 8], .split 3 [false], .split 4 [false], .clashSub [0, 1, 5, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 12, 13], .clashSub [0, 1, 3, 4, 5, 6, 11], .clashSub [0, 1, 2, 3, 4, 9, 10], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 8, 9, 10], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f x (f y y)) (f z y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0150

/-!
## H0163
Law as stored: x = y*(x*(y*(((y*z)*x)*y)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) & S(h2,y,h3) => C(y,<x,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:211 (id H0163, kind mask)
-/
namespace Cert_H0163

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.opq (.var 1) (.var 2)) (.var 0)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 7, 8, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 4, 5, 7, 8, 9, 11], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 4, 5, 7, 8, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f (f y z) x) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0163

/-!
## H0165
Law as stored: x = y*((z*y)*(x*(x*(y*y))))
Program (stored text, orientation law): S(z,y,h1) => C(y,<h1,<x,<x,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:213 (id H0165, kind mask)
-/
namespace Cert_H0165

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 2) (.var 1)) (.free (.var 0) (.free (.var 0) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3], .clash, .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f z y) (f x (f x (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0165

/-!
## H0168
Law as stored: x = ((((y*(z*w))*y)*((x*x)*z))*y)*y
Program (stored text, orientation law): S(z,w,h1) & S(y,h1,h2) => C(<<<h2,y>,<<x,x>,z>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:216 (id H0168, kind mask)
-/
namespace Cert_H0168

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 2))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 3))) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 2))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.var 3))) (.var 1)) (.free (.free (.var 0) (.var 0)) (.var 2))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 3)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 3, 5, 6, 8, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 1, 2, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 1, 2, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f z w)) y) (f (f x x) z)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0168

/-!
## H0170
Law as stored: x = y*(x*(y*((y*(y*y))*(z*y))))
Program (stored text, orientation law): S(z,y,h1) => C(y,<x,<y,<<y,<y,y>>,h1>>>,x)
Provenance: runs8/sweep/clause.jsonl:218 (id H0170, kind mask)
-/
namespace Cert_H0170

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.free (.var 1) (.free (.var 1) (.var 1))) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .clash, .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f y (f y y)) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0170

/-!
## H0171
Law as stored: x = y*(y*((((z*x)*y)*(x*x))*y))
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) => C(y,<y,<<h2,<x,x>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:219 (id H0171, kind mask)
-/
namespace Cert_H0171

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 4) (.node (.var 0) (.var 0))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.node (.node (.var 2) (.var 0)) (.var 1)) (.node (.var 0) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.opq (.var 2) (.var 0)) (.var 1)) (.free (.var 0) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 5, 7], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 5, 6, 7, 9], .clashSub [1, 2, 3, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f (f (f z x) y) (f x x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0171

/-!
## H0172
Law as stored: x = ((y*(y*(z*y)))*((y*y)*(x*x)))*y
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<h3,<<y,y>,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:220 (id H0172, kind mask)
-/
namespace Cert_H0172

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 5) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 1)))) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 1)))) (.free (.free (.var 1) (.var 1)) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y (f z y))) (f (f y y) (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0172

#print axioms Cert_H0111.model
#print axioms Cert_H0114.model
#print axioms Cert_H0117.model
#print axioms Cert_H0119.model
#print axioms Cert_H0128.model
#print axioms Cert_H0130.model
#print axioms Cert_H0137.model
#print axioms Cert_H0144.model
#print axioms Cert_H0145.model
#print axioms Cert_H0149.model
#print axioms Cert_H0150.model
#print axioms Cert_H0163.model
#print axioms Cert_H0165.model
#print axioms Cert_H0168.model
#print axioms Cert_H0170.model
#print axioms Cert_H0171.model
#print axioms Cert_H0172.model

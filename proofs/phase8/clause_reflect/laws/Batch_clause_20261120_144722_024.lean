import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144722_024
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H1906
Law as stored: x = (y*((y*(y*z))*((x*x)*(x*y))))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(x,y,h3) => C(<y,<h2,<<x,x>,h3>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1929 (id H1906, kind mask)
-/
namespace Cert_H1906

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.var 1) (.node (.var 4) (.node (.node (.var 0) (.var 0)) (.var 5)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.node (.var 0) (.var 0)) (.node (.var 0) (.var 1))))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.free (.var 0) (.var 0)) (.opq (.var 0) (.var 1)))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 8], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 6, 7, 8, 9, 10], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 8, 9, 10, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f y (f y z)) (f (f x x) (f x y)))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1906

/-!
## H1909
Law as stored: x = ((((y*y)*y)*(x*y))*x)*(y*z)
Program (stored text, orientation law): S(x,y,h1) & S(y,z,h2) => C(<<<<y,y>,y>,h1>,x>,h2,x)
Provenance: runs8/sweep/clause.jsonl:1932 (id H1909, kind mask)
-/
namespace Cert_H1909

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 3)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.var 0) (.var 1))) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.opq (.var 0) (.var 1))) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 3], .clashSub [0, 3, 5], .nobr, .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 2, 3, 4], .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) y) (f x y)) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1909

/-!
## H1914
Law as stored: x = ((y*((y*y)*((y*(x*z))*w)))*x)*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(h2,w,h3) => C(<<y,<<y,y>,h3>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1937 (id H1914, kind mask)
-/
namespace Cert_H1914

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 5), (.var 3), (.var 6))], head := ((.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 6))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.var 3)))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.var 1) (.var 1)) (.opq (.opq (.var 1) (.opq (.var 0) (.var 2))) (.var 3)))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.var 3))))]
def I : List Ins := [.clash, .nobr, .nobr, .nobr, .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 1, 3, 4, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 3, 5, 6, 8], .clash, .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 3, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f (f y y) (f (f y (f x z)) w))) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1914

/-!
## H1916
Law as stored: x = y*(y*(x*(((y*z)*x)*(y*y))))
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) => C(y,<y,<x,<h2,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1939 (id H1916, kind mask)
-/
namespace Cert_H1916

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 4) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 1) (.var 2)) (.var 0)) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.opq (.var 1) (.var 2)) (.var 0)) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0))))]
def I : List Ins := [.nobr, .nobr, .clash, .clashSub [1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f (f y z) x) (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1916

/-!
## H1925
Law as stored: x = y*((x*(y*x))*((x*(z*x))*y))
Program (stored text, orientation law): S(y,x,h1) & S(z,x,h2) & S(<x,h2>,y,h3) => C(y,<<x,h1>,h3>,x)
Provenance: runs8/sweep/clause.jsonl:1948 (id H1925, kind mask)
-/
namespace Cert_H1925

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.node (.var 0) (.var 4)), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.opq (.free (.var 0) (.opq (.var 2) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .br [false, false], .split 2 [true], .clashSub [0, 1, 2, 3, 6, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 9, 10], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 11, 12], .split 2 [true], .clashSub [0, 1, 2, 3, 5, 8, 9], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 11, 12], .clashSub [1, 2, 3, 4, 6, 7, 8, 10, 13, 14], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .br [false, false], .split 2 [true], .clashSub [0, 1, 2, 3, 8, 9], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 11, 12], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 13, 14], .split 2 [true], .clashSub [0, 1, 2, 3, 5, 10, 11], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 13, 14], .clashSub [1, 2, 3, 4, 6, 7, 8, 10, 15, 16], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .br [false, true], .split 0 [false], .split 1 [true], .split 3 [false], .clashSub [0, 1, 4, 5, 6, 10, 11], .clashSub [1, 2, 3, 6, 7, 8, 12, 13], .split 2 [false], .clashSub [0, 2, 5, 10, 11, 13], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 12, 13, 15], .clashSub [1, 2, 4, 5, 6, 7], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 9, 10], .split 3 [true], .clashSub [0, 4, 6, 7, 8, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 7, 9, 10, 11, 15, 16], .clashSub [1, 2, 4, 9, 12, 17], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 9, 13, 14], .split 1 [true], .clashSub [0, 4, 10, 11, 12, 16, 17], .split 2 [false], .clashSub [0, 1, 2, 7, 13, 14, 15, 19, 20], .clashSub [1, 2, 3, 4, 9, 15, 16, 17, 21, 22], .split 0 [true], .clashSub [0, 2, 3, 9, 10, 11, 15, 16], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 12, 13, 14, 18, 19], .split 1 [true], .clashSub [0, 4, 5, 8, 9, 15, 16, 17, 21, 22], .split 2 [false], .clashSub [0, 1, 2, 7, 9, 11, 12, 18, 19, 20, 24, 25], .clashSub [1, 2, 3, 4, 9, 11, 13, 14, 20, 21, 22, 26, 27], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9, 10, 11, 15, 16], .split 1 [true], .clashSub [0, 4, 12, 13, 14, 18, 19], .split 2 [false], .clashSub [0, 1, 2, 7, 15, 16, 17, 21, 22], .clashSub [1, 2, 3, 4, 9, 17, 18, 19, 23, 24], .split 0 [true], .clashSub [0, 2, 3, 11, 12, 13, 17, 18], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 14, 15, 16, 20, 21], .split 1 [true], .clashSub [0, 4, 5, 8, 9, 17, 18, 19, 23, 24], .split 2 [false], .clashSub [0, 1, 2, 7, 9, 11, 12, 20, 21, 22, 26, 27], .clashSub [1, 2, 3, 4, 9, 11, 13, 14, 22, 23, 24, 28, 29], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7], .split 1 [true], .split 6 [false], .clashSub [0, 1, 6, 7, 8, 14, 15], .clashSub [1, 2, 3, 8, 9, 10, 16, 17], .split 2 [false], .clashSub [0, 2, 7, 14, 15, 17], .clashSub [1, 2, 3, 4, 9, 10, 11, 12, 16, 17, 19], .split 1 [false], .split 1 [true], .split 6 [true], .clashSub [0, 1, 4, 5, 6, 12, 13], .split 2 [false], .clashSub [0, 1, 2, 4, 7, 8, 9, 15, 16], .clashSub [1, 2, 3, 4, 6, 9, 10, 11, 17, 18], .split 2 [true], .clashSub [0, 2, 6, 8, 9, 11], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 14], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 16], .split 1 [true], .split 6 [true], .clashSub [0, 1, 6, 7, 8, 14, 15], .split 2 [false], .clashSub [0, 1, 2, 4, 9, 10, 11, 17, 18], .clashSub [1, 2, 3, 4, 6, 11, 12, 13, 19, 20], .split 2 [true], .clashSub [0, 2, 8, 10, 11, 13], .split 2 [false], .clashSub [0, 2, 4, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 15, 16, 18]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y x)) (f (f x (f z x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1925

/-!
## H1930
Law as stored: x = (y*(z*(y*(x*y))))*((x*x)*y)
Program (stored text, orientation law): S(x,y,h1) & S(z,<y,h1>,h2) => C(<y,h2>,<<x,x>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1953 (id H1930, kind mask)
-/
namespace Cert_H1930

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.node (.var 1) (.var 3)), (.var 4))], head := ((.node (.var 1) (.var 4)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.node (.var 1) (.node (.var 0) (.var 1))))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.free (.var 1) (.opq (.var 0) (.var 1)))))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.node (.var 0) (.var 1))))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z (f y (f x y)))) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1930

/-!
## H1931
Law as stored: x = y*(y*(x*((x*y)*((z*x)*y))))
Program (stored text, orientation law): S(x,y,h1) & S(z,x,h2) & S(h2,y,h3) => C(y,<y,<x,<h1,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:1954 (id H1931, kind mask)
-/
namespace Cert_H1931

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 3) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 2) (.var 0)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.var 0) (.var 1)) (.opq (.opq (.var 2) (.var 0)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 4, 5, 6, 11], .clashSub [0, 1, 2, 4, 8], .clashSub [0, 1, 2, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 11], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [1, 2, 3, 4, 5, 7, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 3, 5, 6], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [1, 2, 3, 4, 5, 9, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [1, 2, 3, 4, 5, 6, 11, 12], .clashSub [0, 1, 2, 9, 10], .clashSub [1, 2, 3, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f x y) (f (f z x) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1931

/-!
## H1932
Law as stored: x = y*((x*x)*(y*((z*((x*w)*z))*y)))
Program (stored text, orientation law): S(x,w,h1) & S(h1,z,h2) & S(<z,h2>,y,h3) => C(y,<<x,x>,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:1955 (id H1932, kind mask)
-/
namespace Cert_H1932

def P : Program := [{ prem := [((.var 0), (.var 3), (.var 4)), ((.var 4), (.var 2), (.var 5)), ((.node (.var 2) (.var 5)), (.var 1), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.var 6))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.node (.var 2) (.node (.node (.var 0) (.var 3)) (.var 2))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.var 1) (.opq (.free (.var 2) (.opq (.opq (.var 0) (.var 3)) (.var 2))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 3)))), (.var (.opq (.node (.node (.var 0) (.var 3)) (.var 2)))), (.var (.opq (.node (.node (.var 2) (.node (.node (.var 0) (.var 3)) (.var 2))) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .split 5 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 2, 4, 5, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5, 9], .clashSub [0, 1, 2, 4], .split 5 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 2, 4, 5, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4, 5, 7, 11], .clashSub [0, 1, 2, 4], .split 5 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 2, 4, 5, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x x) (f y (f (f z (f (f x w) z)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1932

/-!
## H1934
Law as stored: x = y*(y*(x*(y*(z*y))))
Program (stored text, orientation law): S(z,y,h1) => C(y,<y,<x,<y,h1>>>,x)
Provenance: runs8/sweep/clause.jsonl:1957 (id H1934, kind mask)
-/
namespace Cert_H1934

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 1) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.var 1) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [1, 2, 3], .split 0 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f y (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1934

/-!
## H1937
Law as stored: x = ((((y*z)*(x*y))*((x*x)*w))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) & S(h1,h2,h3) => C(<<h3,<<x,x>,w>>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1960 (id H1937, kind mask)
-/
namespace Cert_H1937

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 0), (.var 1), (.var 5)), ((.var 4), (.var 5), (.var 6))], head := ((.node (.node (.var 6) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 3))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.var 2)) (.opq (.var 0) (.var 1))) (.free (.free (.var 0) (.var 0)) (.var 3))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 4], .split 1 [false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 7, 9], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 9], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 14], .clashSub [0, 2, 4, 6, 8, 10], .clashSub [0, 1, 4, 5, 6, 7, 9], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 7, 9], .clashSub [0, 2, 3, 4, 5, 6, 9, 11], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 9, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 11, 13], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4], .split 0 [false], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 3, 5, 7, 9, 12], .split 3 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 14, 16, 19], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11, 12, 14, 16, 18, 21], .clashSub [0, 2, 3, 5, 7, 8, 10, 12, 14, 17], .clashSub [0, 1, 3, 4, 6, 8, 10, 13], .clashSub [0, 2, 3, 5, 7, 9], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4], .split 0 [false], .split 4 [false], .split 4 [true], .clashSub [0, 1, 2, 3, 5, 7, 9, 14], .split 6 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 14, 16, 21], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11, 12, 14, 16, 18, 23], .clashSub [0, 2, 3, 5, 7, 8, 10, 12, 14, 19], .clashSub [0, 1, 3, 4, 6, 8, 10, 15], .clashSub [0, 2, 3, 5, 7, 9], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 3, 4, 5, 8, 9, 10], .clashSub [0, 1, 2, 3, 4, 9, 10], .br [false, false], .br [false, true], .clashSub [0, 1], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 4], .split 1 [false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 7, 9], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 9], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 14], .clashSub [0, 2, 4, 6, 8, 10], .clashSub [0, 1, 4, 5, 6, 7, 9], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 7, 9, 10], .split 0 [false], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15], .split 3 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 19, 21, 22], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 18, 21, 23, 24], .clashSub [0, 2, 3, 5, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 20], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 13, 15, 16], .clashSub [0, 2, 3, 5, 7, 8, 9, 12, 14, 15], .clashSub [0, 1, 3, 5, 6, 7, 8, 9], .clashSub [1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 4], .split 1 [false], .split 1 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 8, 10, 13], .clashSub [0, 2, 6, 8, 10, 12], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 5, 7, 9, 11, 14], .clashSub [0, 2, 7, 9, 11, 13], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 6, 8, 10, 12, 15], .clashSub [0, 2, 4, 5, 7, 8, 10, 12, 14, 17], .clashSub [0, 1, 3, 7, 9, 11, 13, 16], .clashSub [0, 2, 6, 8, 10, 12], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 4], .split 1 [false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 7, 9, 11, 12, 13, 14, 15, 16, 17], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 9], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 14], .clashSub [0, 2, 4, 6, 8, 10], .clashSub [0, 1, 4, 5, 6, 7, 9], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 3, 4, 5, 8, 9, 10, 11], .clashSub [0, 1, 2, 3, 4, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) (f x y)) (f (f x x) w)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1937

/-!
## H1938
Law as stored: x = (y*y)*((x*(((z*w)*(y*x))*y))*y)
Program (stored text, orientation law): S(z,w,h1) & S(y,x,h2) & S(h1,h2,h3) => C(<y,y>,<<x,<h3,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1961 (id H1938, kind mask)
-/
namespace Cert_H1938

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 0), (.var 5)), ((.var 4), (.var 5), (.var 6))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.node (.var 6) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 3)) (.node (.var 1) (.var 0))) (.var 1))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.opq (.var 2) (.var 3)) (.opq (.var 1) (.var 0))) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 2, 3, 6, 7], .br [false, false], .clashSub [1, 4], .clashSub [0, 6], .clashSub [1, 6], .clashSub [1, 6], .clashSub [0, 8], .clashSub [1, 8], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 2, 3, 6, 7], .br [false, false], .clashSub [1, 4], .clashSub [0, 6], .clashSub [1, 6], .clashSub [1, 6], .clashSub [0, 8], .clashSub [1, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y y) (f (f x (f (f (f z w) (f y x)) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1938

/-!
## H1950
Law as stored: x = y*((x*(((z*y)*(y*y))*(y*y)))*y)
Program (stored text, orientation law): S(z,y,h1) => C(y,<<x,<<h1,<y,y>>,<y,y>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1973 (id H1950, kind mask)
-/
namespace Cert_H1950

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 3) (.node (.var 1) (.var 1))) (.node (.var 1) (.var 1)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.var 1))) (.node (.var 1) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.opq (.var 2) (.var 1)) (.free (.var 1) (.var 1))) (.free (.var 1) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.nobr, .clash, .clashSub [1, 2], .clashSub [0, 1], .clashSub [1, 4], .clashSub [1, 2, 4], .clashSub [0, 1, 2, 3, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f z y) (f y y)) (f y y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1950

/-!
## H1952
Law as stored: x = y*(x*(y*(((z*y)*(w*x))*y)))
Program (stored text, orientation law): S(z,y,h1) & S(w,x,h2) & S(h1,h2,h3) & S(h3,y,h4) => C(y,<x,<y,h4>>,x)
Provenance: runs8/sweep/clause.jsonl:1975 (id H1952, kind mask)
-/
namespace Cert_H1952

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 0), (.var 5)), ((.var 4), (.var 5), (.var 6)), ((.var 6), (.var 1), (.var 7))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 7))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.node (.var 2) (.var 1)) (.node (.var 3) (.var 0))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.opq (.var 2) (.var 1)) (.opq (.var 3) (.var 0))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 3) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.node (.var 3) (.var 0))))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.node (.var 3) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10, 11], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 7, 8, 9, 10], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 9], .clashSub [1, 2, 4, 5, 6, 7, 11], .clashSub [1, 2, 3, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 7, 8, 9, 11, 12], .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 9], .clashSub [0, 1, 3, 5], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 11], .clashSub [1, 2, 3, 4, 6, 7, 9, 10, 11, 13], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 7, 8, 9, 11], .clashSub [0, 1, 3, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 13], .clashSub [1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 15], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 7, 8, 9, 11], .clashSub [0, 1, 3, 4, 9, 10, 11, 13], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 12], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 9, 10, 11, 13], .clashSub [0, 1, 3, 5, 6, 11, 12, 13, 15], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 13, 15], .clashSub [1, 2, 3, 4, 7, 8, 10, 11, 13, 14, 15, 17], .br [false, false], .clashSub [0, 1, 2], .split 3 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 11, 12, 13, 14, 16], .clashSub [1, 2, 4, 5, 7, 9, 10, 11], .split 1 [true], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15], .split 4 [false], .split 3 [false], .split 6 [false], .clashSub [0, 1, 2, 4, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20], .clashSub [1, 2, 3, 4, 6, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22], .clashSub [1, 2, 3, 5, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21], .clashSub [1, 2, 4, 5, 9, 11, 12, 13], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 7, 8, 9, 10, 12], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 3 [false], .split 10 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 12], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14], .clashSub [1, 2, 4, 5, 6, 7, 11, 13], .clashSub [0, 1, 2, 4], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 9], .clashSub [0, 1, 3, 5], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 11], .clashSub [1, 2, 3, 4, 6, 7, 9, 10, 11, 13], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 7, 8, 9, 11], .clashSub [0, 1, 3, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 13], .clashSub [1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 15], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 7, 8, 9, 11], .clashSub [0, 1, 3, 4, 9, 10, 11, 13], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 12], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 9, 10, 11, 13], .clashSub [0, 1, 3, 5, 6, 11, 12, 13, 15], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 13, 15], .clashSub [1, 2, 3, 4, 7, 8, 10, 11, 13, 14, 15, 17], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 7, 8, 9, 11, 12, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f y (f (f (f z y) (f w x)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1952

/-!
## H1958
Law as stored: x = ((y*z)*(((x*y)*x)*((y*y)*x)))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(<h1,<<h2,x>,<<y,y>,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1981 (id H1958, kind mask)
-/
namespace Cert_H1958

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.node (.var 3) (.node (.node (.var 4) (.var 0)) (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.node (.node (.var 1) (.var 1)) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.free (.free (.var 1) (.var 1)) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 0 [true], .clashSub [0, 1, 2, 3, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 7, 8, 9, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 8, 9, 10], .clashSub [0, 4, 5, 6, 7, 10, 11], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3, 7], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 5, 7, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f (f x y) x) (f (f y y) x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1958

/-!
## H1962
Law as stored: x = y*(x*(y*(y*((y*z)*y))))
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) => C(y,<x,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:1985 (id H1962, kind mask)
-/
namespace Cert_H1962

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f y z) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1962

/-!
## H1966
Law as stored: x = y*((x*((z*((w*y)*y))*y))*y)
Program (stored text, orientation law): S(w,y,h1) & S(h1,y,h2) & S(z,h2,h3) => C(y,<<x,<h3,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1989 (id H1966, kind mask)
-/
namespace Cert_H1966

def P : Program := [{ prem := [((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5)), ((.var 2), (.var 5), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 6) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.node (.var 3) (.var 1)) (.var 1))) (.var 1))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.opq (.opq (.var 3) (.var 1)) (.var 1))) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 1)))), (.var (.opq (.node (.node (.var 3) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.node (.var 3) (.var 1)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [1, 3, 4], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 8, 9, 10], .clashSub [1, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 8, 9, 10, 11, 12], .clashSub [1, 2, 4, 5, 10, 11, 12, 13, 14], .clashSub [0, 1, 2, 3], .clashSub [2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 8, 10], .clashSub [1, 3, 4], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 8, 9, 10, 12], .clashSub [1, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 8, 9, 10, 11, 12, 14], .clashSub [1, 2, 4, 5, 10, 11, 12, 13, 14, 16], .clashSub [0, 1, 2, 3], .clashSub [2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f z (f (f w y) y)) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1966

/-!
## H1967
Law as stored: x = y*((x*(y*x))*(z*(y*(y*y))))
Program (stored text, orientation law): S(y,x,h1) & S(z,<y,<y,y>>,h2) => C(y,<<x,h1>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:1990 (id H1967, kind mask)
-/
namespace Cert_H1967

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.node (.var 1) (.node (.var 1) (.var 1))), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 2) (.node (.var 1) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.opq (.var 2) (.free (.var 1) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.node (.var 1) (.var 1))))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .br [false, false], .split 1 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 6, 11, 12], .split 1 [true], .clashSub [0, 1, 2, 3, 5, 6, 8, 9], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 6, 7, 9, 10, 12, 13], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 4, 6, 13, 14], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [true], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .br [false, false], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14], .split 1 [false], .split 4 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 11, 12], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14], .split 4 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14], .clashSub [1, 2, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y x)) (f z (f y (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1967

/-!
## H1977
Law as stored: x = y*((x*((z*w)*x))*((y*y)*y))
Program (stored text, orientation law): S(z,w,h1) & S(h1,x,h2) => C(y,<<x,h2>,<<y,y>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2000 (id H1977, kind mask)
-/
namespace Cert_H1977

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.node (.node (.var 1) (.var 1)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 3)) (.var 0))) (.node (.node (.var 1) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 3)) (.var 0))) (.free (.free (.var 1) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8, 10], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6, 7, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f z w) x)) (f (f y y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1977

/-!
## H1981
Law as stored: x = ((((y*z)*y)*x)*(y*w))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,w,h2) => C(<<<h1,y>,x>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:2004 (id H1981, kind mask)
-/
namespace Cert_H1981

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 3), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 0)) (.var 5)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 0)) (.node (.var 1) (.var 3))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 0)) (.opq (.var 1) (.var 3)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.br [false, false], .clash, .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6], .br [false, false], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) y) x) (f y w)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1981

#print axioms Cert_H1906.model
#print axioms Cert_H1909.model
#print axioms Cert_H1914.model
#print axioms Cert_H1916.model
#print axioms Cert_H1925.model
#print axioms Cert_H1930.model
#print axioms Cert_H1931.model
#print axioms Cert_H1932.model
#print axioms Cert_H1934.model
#print axioms Cert_H1937.model
#print axioms Cert_H1938.model
#print axioms Cert_H1950.model
#print axioms Cert_H1952.model
#print axioms Cert_H1958.model
#print axioms Cert_H1962.model
#print axioms Cert_H1966.model
#print axioms Cert_H1967.model
#print axioms Cert_H1977.model
#print axioms Cert_H1981.model

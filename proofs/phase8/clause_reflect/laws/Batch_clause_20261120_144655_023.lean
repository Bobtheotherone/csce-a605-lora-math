import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144655_023
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H1861
Law as stored: x = y*(y*(x*((((y*y)*x)*y)*(z*y))))
Program (stored text, orientation law): S(<y,y>,x,h1) & S(h1,y,h2) & S(z,y,h3) => C(y,<y,<x,<h2,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:1884 (id H1861, kind mask)
-/
namespace Cert_H1861

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 4) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.var 1)) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.opq (.free (.var 1) (.var 1)) (.var 0)) (.var 1)) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var (.opq (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 2, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 3, 4], .br [false, false], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 7, 8, 9], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 6, 7, 8, 9, 10], .clashSub [0, 1, 2, 9, 10, 11], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 4, 6, 8, 9, 10], .clashSub [0, 1, 2, 9, 10, 11], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 6, 8, 10, 11, 12], .clashSub [0, 1, 2, 11, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f (f (f y y) x) y) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1861

/-!
## H1868
Law as stored: x = y*((z*y)*(x*((w*y)*(y*y))))
Program (stored text, orientation law): S(z,y,h1) & S(w,y,h2) => C(y,<h1,<x,<h2,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1891 (id H1868, kind mask)
-/
namespace Cert_H1868

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 4) (.node (.var 0) (.node (.var 5) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.node (.node (.var 3) (.var 1)) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 2) (.var 1)) (.free (.var 0) (.free (.opq (.var 3) (.var 1)) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [1, 2, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 3, 4, 8], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3, 4, 6, 8], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [1, 2, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 3, 4, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f z y) (f x (f (f w y) (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1868

/-!
## H1869
Law as stored: x = (y*y)*((x*((z*y)*(y*x)))*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) & S(h1,h2,h3) => C(<y,y>,<<x,h3>,y>,x)
Provenance: runs8/sweep/clause.jsonl:1892 (id H1869, kind mask)
-/
namespace Cert_H1869

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.var 0)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 1)) (.opq (.var 1) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.split 1 [false], .split 1 [false], .clash, .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 4], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9], .clashSub [1, 2, 3, 4, 6, 8, 9, 10, 11], .clashSub [0, 1, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 8], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .split 0 [false], .split 0 [false], .split 0 [false], .split 1 [false], .split 1 [true], .clashSub [0, 1, 2, 3, 7, 8, 11], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7, 10, 11, 12, 13, 15], .split 0 [false], .clashSub [0, 2, 3, 6, 8, 9, 10, 14, 15, 18], .clashSub [1, 2, 4, 5, 8, 9, 10, 11, 12, 16, 17, 20], .split 1 [false], .clashSub [0, 2, 3, 5, 7, 8, 9, 12, 13, 14, 15, 17], .split 0 [false], .clashSub [0, 2, 3, 8, 10, 11, 12, 16, 17, 20], .clashSub [1, 2, 4, 5, 10, 11, 12, 13, 14, 18, 19, 22], .clashSub [0, 3, 4, 5, 7, 8, 9, 10, 12], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 11], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 8, 9, 10, 11, 13], .clashSub [1, 2, 3, 4, 5, 6, 8, 11, 12, 15], .clashSub [0, 3, 5, 6, 7, 9, 10, 11, 12, 14], .clashSub [0, 1, 4, 5, 6, 8, 9, 10, 11, 13], .split 0 [false], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 9, 10, 13], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 8, 9, 11, 12, 13, 14, 16], .clashSub [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16, 18], .clashSub [0, 3, 4, 6, 7, 10, 11, 14], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 11, 13], .split 0 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 10, 11, 12, 13, 15], .clashSub [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 17], .clashSub [0, 3, 5, 6, 8, 9, 11, 12, 13, 14, 16], .clashSub [0, 1, 3, 4, 5, 7, 8, 10, 11, 12, 13, 15], .split 4 [false], .split 4 [false], .clashSub [0, 1, 3, 7], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 10], .clashSub [1, 2, 3, 4, 6, 8, 12], .clashSub [0, 1, 4, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f (f z y) (f y x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1869

/-!
## H1870
Law as stored: x = ((((y*z)*(y*(y*x)))*y)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) & S(y,h2,h3) => C(<<<h1,h3>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1893 (id H1870, kind mask)
-/
namespace Cert_H1870

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 3) (.var 5)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.node (.var 1) (.var 0)))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.opq (.var 1) (.opq (.var 1) (.var 0)))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4], .split 1 [false], .split 1 [false], .clashSub [0, 2, 3, 4, 7], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6], .split 1 [false], .split 1 [false], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 2, 3, 4, 6, 7], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7, 9], .clashSub [0, 2, 3, 6, 7, 8, 9, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 10], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 10, 12], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 13], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 9, 10], .split 1 [false], .split 1 [false], .clashSub [0, 2, 4, 5, 6, 7, 12, 13], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f y (f y x))) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1870

/-!
## H1874
Law as stored: x = y*((x*x)*(y*((z*((w*x)*z))*y)))
Program (stored text, orientation law): S(w,x,h1) & S(h1,z,h2) & S(<z,h2>,y,h3) => C(y,<<x,x>,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:1897 (id H1874, kind mask)
-/
namespace Cert_H1874

def P : Program := [{ prem := [((.var 3), (.var 0), (.var 4)), ((.var 4), (.var 2), (.var 5)), ((.node (.var 2) (.var 5)), (.var 1), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.var 6))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.node (.var 2) (.node (.node (.var 3) (.var 0)) (.var 2))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.var 1) (.opq (.free (.var 2) (.opq (.opq (.var 3) (.var 0)) (.var 2))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 0)))), (.var (.opq (.node (.node (.var 3) (.var 0)) (.var 2)))), (.var (.opq (.node (.node (.var 2) (.node (.node (.var 3) (.var 0)) (.var 2))) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .split 5 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 2, 4, 5, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5, 9], .clashSub [0, 1, 2, 4], .split 5 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 2, 4, 5, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4, 5, 7, 11], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x x) (f y (f (f z (f (f w x) z)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1874

/-!
## H1879
Law as stored: x = ((((y*y)*x)*x)*(((y*z)*y)*w))*y
Program (stored text, orientation law): S(<y,y>,x,h1) & S(y,z,h2) => C(<<h1,x>,<<h2,y>,w>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1902 (id H1879, kind mask)
-/
namespace Cert_H1879

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 0), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.node (.var 4) (.var 0)) (.node (.node (.var 5) (.var 1)) (.var 3))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.var 0)) (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 3))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.free (.var 1) (.var 1)) (.var 0)) (.var 0)) (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 3)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 6, 7, 8], .clashSub [0, 1, 3, 8, 9], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 2, 3, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 8, 9, 10], .clashSub [0, 1, 3, 10, 11], .split 2 [false], .clash, .clashSub [0, 2, 6, 8], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 5, 7, 8, 9], .split 2 [false], .split 0 [false], .clashSub [0, 1, 3, 7, 9], .clashSub [0, 2, 3, 5, 9, 11], .clashSub [0, 2, 8, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y y) x) x) (f (f (f y z) y) w)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1879

/-!
## H1880
Law as stored: x = ((((y*y)*y)*(y*(x*x)))*x)*(y*z)
Program (stored text, orientation law): S(y,<x,x>,h1) & S(y,z,h2) => C(<<<<y,y>,y>,h1>,x>,h2,x)
Provenance: runs8/sweep/clause.jsonl:1903 (id H1880, kind mask)
-/
namespace Cert_H1880

def P : Program := [{ prem := [((.var 1), (.node (.var 0) (.var 0)), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 3)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.var 1) (.node (.var 0) (.var 0)))) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.opq (.var 1) (.free (.var 0) (.var 0)))) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0))))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .nobr, .split 0 [false], .clashSub [0, 1, 4, 5], .clashSub [0, 2, 3, 6, 7], .clashSub [0, 2, 4, 5], .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) y) (f y (f x x))) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1880

/-!
## H1881
Law as stored: x = ((((y*y)*x)*(x*z))*y)*y
Program (stored text, orientation law): S(x,z,h1) => C(<<<<y,y>,x>,h1>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1904 (id H1881, kind mask)
-/
namespace Cert_H1881

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.var 3)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.node (.var 0) (.var 2))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 0)) (.opq (.var 0) (.var 2))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .clashSub [0, 2], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) x) (f x z)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1881

/-!
## H1885
Law as stored: x = ((((y*x)*y)*z)*x)*z
Program (stored text, orientation law): S(y,x,h1) => C(<<<h1,y>,z>,x>,z,x)
Provenance: runs8/sweep/clause.jsonl:1908 (id H1885, kind mask)
-/
namespace Cert_H1885

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 2)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 2)) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.var 2)) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 1, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y x) y) z) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1885

/-!
## H1889
Law as stored: x = (y*(((x*y)*(x*z))*x))*y
Program (stored text, orientation law): S(x,y,h1) & S(x,z,h2) => C(<y,<<h1,h2>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1912 (id H1889, kind mask)
-/
namespace Cert_H1889

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 4)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.var 2))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 0) (.var 1)) (.opq (.var 0) (.var 2))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f x y) (f x z)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1889

/-!
## H1891
Law as stored: x = y*(y*(x*((z*(w*y))*(y*y))))
Program (stored text, orientation law): S(w,y,h1) & S(z,h1,h2) => C(y,<y,<x,<h2,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1914 (id H1891, kind mask)
-/
namespace Cert_H1891

def P : Program := [{ prem := [((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 5) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.node (.var 3) (.var 1))) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.var 2) (.opq (.var 3) (.var 1))) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 5, 6, 7, 8, 10, 11], .clashSub [1, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 6, 7, 9], .clashSub [1, 2, 3, 4, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f y (f x (f (f z (f w y)) (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1891

/-!
## H1892
Law as stored: x = y*((x*(y*y))*(y*((z*y)*y)))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(y,<<x,<y,y>>,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:1915 (id H1892, kind mask)
-/
namespace Cert_H1892

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 1) (.var 1))) (.free (.var 1) (.opq (.opq (.var 2) (.var 1)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.clash, .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 4, 5], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y y)) (f y (f (f z y) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1892

/-!
## H1895
Law as stored: x = y*(x*(y*(y*(((x*z)*y)*y))))
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) & S(h2,y,h3) => C(y,<x,<y,<y,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:1918 (id H1895, kind mask)
-/
namespace Cert_H1895

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 0) (.var 2)) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.opq (.opq (.opq (.var 0) (.var 2)) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 0) (.var 2)) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f y (f (f (f x z) y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1895

/-!
## H1896
Law as stored: x = ((((y*(x*z))*y)*y)*x)*y
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) => C(<<<h2,y>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:1919 (id H1896, kind mask)
-/
namespace Cert_H1896

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 2))) (.var 1)) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 0) (.var 2))) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clash, .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f x z)) y) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1896

/-!
## H1898
Law as stored: x = ((((y*y)*y)*(y*z))*x)*(y*w)
Program (stored text, orientation law): S(y,z,h1) & S(y,w,h2) => C(<<<<y,y>,y>,h1>,x>,h2,x)
Provenance: runs8/sweep/clause.jsonl:1921 (id H1898, kind mask)
-/
namespace Cert_H1898

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 3), (.var 5))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 4)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.node (.var 1) (.var 2))) (.var 0)) (.node (.var 1) (.var 3)))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.opq (.var 1) (.var 2))) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 3))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 3))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .nobr, .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 2, 3, 4], .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y y) y) (f y z)) x) (f y w) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H1898

/-!
## H1900
Law as stored: x = y*(y*(x*(((x*y)*y)*(z*y))))
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) & S(z,y,h3) => C(y,<y,<x,<h2,h3>>>,x)
Provenance: runs8/sweep/clause.jsonl:1923 (id H1900, kind mask)
-/
namespace Cert_H1900

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 4) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.opq (.var 0) (.var 1)) (.var 1)) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .split 4 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 10], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 12], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 6, 8, 9], .clashSub [0, 1, 2, 9, 10], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 12], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 4, 5, 7], .split 1 [false], .clashSub [0, 2, 3, 4, 6, 7, 9], .split 0 [false], .clashSub [0, 1, 2], .split 0 [true], .clashSub [0, 8, 9, 10, 12, 13, 15], .split 2 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 11, 12, 13, 15, 16, 18], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 13, 14, 15, 17, 18, 20], .clashSub [0, 1, 2, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f (f x y) y) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1900

/-!
## H1902
Law as stored: x = y*((x*x)*(y*((z*x)*y)))
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) => C(y,<<x,x>,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:1925 (id H1902, kind mask)
-/
namespace Cert_H1902

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.var 1) (.opq (.opq (.var 2) (.var 0)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 1 [true], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 2, 4, 9], .clashSub [1, 2, 4, 6, 11], .clashSub [0, 1, 2, 4], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x x) (f y (f (f z x) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1902

/-!
## H1905
Law as stored: x = y*((x*((y*x)*y))*((z*x)*(y*y)))
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) & S(z,x,h3) => C(y,<<x,h2>,<h3,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:1928 (id H1905, kind mask)
-/
namespace Cert_H1905

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 0), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 5) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 0)) (.var 1))) (.node (.node (.var 2) (.var 0)) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 1) (.var 0)) (.var 1))) (.free (.opq (.var 2) (.var 0)) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 2, 3, 5, 8, 9], .clashSub [0, 1], .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 7, 10, 11], .clashSub [0, 1, 2, 4, 6, 7], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [0, 1, 2, 3, 5, 10, 11], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 5, 8, 9, 10, 12], .clashSub [0, 1, 2, 3, 7, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y x) y)) (f (f z x) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1905

#print axioms Cert_H1861.model
#print axioms Cert_H1868.model
#print axioms Cert_H1869.model
#print axioms Cert_H1870.model
#print axioms Cert_H1874.model
#print axioms Cert_H1879.model
#print axioms Cert_H1880.model
#print axioms Cert_H1881.model
#print axioms Cert_H1885.model
#print axioms Cert_H1889.model
#print axioms Cert_H1891.model
#print axioms Cert_H1892.model
#print axioms Cert_H1895.model
#print axioms Cert_H1896.model
#print axioms Cert_H1898.model
#print axioms Cert_H1900.model
#print axioms Cert_H1902.model
#print axioms Cert_H1905.model

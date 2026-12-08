import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144925_027
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H2154
Law as stored: x = (((y*y)*(y*x))*(x*x))*(z*z)
Program (stored text, orientation law): S(y,x,h1) => C(<<<y,y>,h1>,<x,x>>,<z,z>,x)
Provenance: runs8/sweep/clause.jsonl:2174 (id H2154, kind mask)
-/
namespace Cert_H2154

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.node (.var 0) (.var 0))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 0))) (.node (.var 0) (.var 0))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 0))) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [0, 2, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 4], .clashSub [0, 2, 3, 6], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 2, 3, 6, 8], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 6], .clashSub [0, 2, 3, 8], .split 0 [false], .clashSub [0, 1, 6], .clashSub [0, 2, 3, 8], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 8], .clashSub [0, 2, 3, 6, 10], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f y x)) (f x x)) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2154

/-!
## H2159
Law as stored: x = ((y*(((x*(x*y))*z)*x))*y)*(y*y)
Program (stored text, orientation law): S(x,y,h1) & S(x,h1,h2) => C(<<y,<<h2,z>,x>>,y>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2179 (id H2159, kind mask)
-/
namespace Cert_H2159

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4))], head := ((.node (.node (.var 1) (.node (.node (.var 4) (.var 2)) (.var 0))) (.var 1)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 2)) (.var 0))) (.var 1)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.opq (.var 0) (.opq (.var 0) (.var 1))) (.var 2)) (.var 0))) (.var 1))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 2, 3, 4], .clashSub [1, 5], .clashSub [1, 2, 3, 4], .clashSub [0, 2, 3, 7, 8], .clashSub [0, 9], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [1, 7], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 2, 3, 9, 10], .clashSub [0, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f x (f x y)) z) x)) y) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2159

/-!
## H2162
Law as stored: x = y*((x*((x*z)*(y*(x*(x*y)))))*y)
Program (stored text, orientation law): S(x,z,h1) & S(x,y,h2) & S(x,h2,h3) => C(y,<<x,<h1,<y,h3>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2182 (id H2162, kind mask)
-/
namespace Cert_H2162

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.var 0), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 3) (.node (.var 1) (.var 5)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.node (.var 0) (.node (.var 0) (.var 1)))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 0) (.var 2)) (.free (.var 1) (.opq (.var 0) (.opq (.var 0) (.var 1)))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8, 9], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 9, 10], .br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4, 5, 7], .split 1 [false], .split 1 [false], .clashSub [0, 3, 4, 10], .clashSub [1, 3, 5, 6, 12], .clashSub [0, 1, 4, 5, 11], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f x z) (f y (f x (f x y))))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2162

/-!
## H2164
Law as stored: x = y*((x*x)*(y*(y*((x*z)*y))))
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) => C(y,<<x,x>,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:2184 (id H2164, kind mask)
-/
namespace Cert_H2164

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 0) (.var 2)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 4, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 5], .clashSub [1, 2, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 4, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 5], .clashSub [1, 2, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x x) (f y (f y (f (f x z) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2164

/-!
## H2165
Law as stored: x = y*(y*((x*((z*y)*(x*y)))*(y*y)))
Program (stored text, orientation law): S(z,y,h1) & S(x,y,h2) => C(y,<y,<<x,<h1,h2>>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2185 (id H2165, kind mask)
-/
namespace Cert_H2165

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.node (.var 0) (.node (.var 3) (.var 4))) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.var 0) (.var 1)))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.free (.var 0) (.free (.opq (.var 2) (.var 1)) (.opq (.var 0) (.var 1)))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 6], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 9], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x (f (f z y) (f x y))) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2165

/-!
## H2173
Law as stored: x = y*(y*(x*(((z*y)*y)*(y*y))))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(y,<y,<x,<h2,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:2192 (id H2173, kind mask)
-/
namespace Cert_H2173

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 4) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.opq (.var 2) (.var 1)) (.var 1)) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 8], .clashSub [0, 1], .clashSub [1, 2], .clashSub [1, 2, 3, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f (f z y) y) (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2173

/-!
## H2184
Law as stored: x = (y*y)*((x*(y*x))*(z*(y*(y*y))))
Program (stored text, orientation law): S(y,x,h1) & S(z,<y,<y,y>>,h2) => C(<y,y>,<<x,h1>,h2>,x)
Provenance: runs8/sweep/clause.jsonl:2202 (id H2184, kind mask)
-/
namespace Cert_H2184

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.node (.var 1) (.node (.var 1) (.var 1))), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.var 3)) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 2) (.node (.var 1) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.opq (.var 2) (.free (.var 1) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.node (.var 1) (.var 1))))))]
def I : List Ins := [.split 0 [false], .clash, .clash, .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 6], .clashSub [1, 2, 3, 4, 8], .br [false, false], .clashSub [0, 5, 6], .clashSub [0, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 6, 8], .clashSub [1, 2, 4, 8, 10], .br [false, true], .clashSub [0, 5, 6, 8], .split 0 [false], .clashSub [0, 3, 4, 8], .clashSub [1, 2, 5, 6, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f y x)) (f z (f y (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2184

/-!
## H2189
Law as stored: x = (((y*((y*y)*z))*y)*x)*y
Program (stored text, orientation law): S(<y,y>,z,h1) => C(<<<y,h1>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:2207 (id H2189, kind mask)
-/
namespace Cert_H2189

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 3)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 2))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.opq (.free (.var 1) (.var 1)) (.var 2))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clash, .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f y y) z)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2189

/-!
## H2191
Law as stored: x = (((((y*y)*x)*y)*(z*y))*(y*x))*y
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) => C(<<<<<y,y>,x>,y>,h1>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:2209 (id H2191, kind mask)
-/
namespace Cert_H2191

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.var 1)) (.var 3)) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 0)) (.var 1)) (.node (.var 2) (.var 1))) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 0)) (.var 1)) (.opq (.var 2) (.var 1))) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .split 1 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clash, .br [false, false], .clashSub [0, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 3, 4, 5, 7, 8, 9], .clashSub [0, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 3, 4, 5, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) x) y) (f z y)) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2191

/-!
## H2201
Law as stored: x = ((((y*y)*(x*z))*x)*y)*(y*y)
Program (stored text, orientation law): S(x,z,h1) => C(<<<<y,y>,h1>,x>,y>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2219 (id H2201, kind mask)
-/
namespace Cert_H2201

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 3)) (.var 0)) (.var 1)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 2))) (.var 0)) (.var 1)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 2))) (.var 0)) (.var 1))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 3], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1], .clashSub [0, 5], .clashSub [1, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 10], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f x z)) x) y) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2201

/-!
## H2218
Law as stored: x = (y*(z*(y*y)))*((x*(w*x))*y)
Program (stored text, orientation law): S(z,<y,y>,h1) & S(w,x,h2) => C(<y,h1>,<<x,h2>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2236 (id H2218, kind mask)
-/
namespace Cert_H2218

def P : Program := [{ prem := [((.var 2), (.node (.var 1) (.var 1)), (.var 4)), ((.var 3), (.var 0), (.var 5))], head := ((.node (.var 1) (.var 4)), (.node (.node (.var 0) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 1)))) (.node (.node (.var 0) (.node (.var 3) (.var 0))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.free (.var 1) (.var 1))))
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 3) (.var 0))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 1))))), (.var (.opq (.node (.var 3) (.var 0))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [1, 2, 3, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f z (f y y))) (f (f x (f w x)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2218

/-!
## H2233
Law as stored: x = (((y*(y*((y*z)*x)))*x)*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) & S(y,h2,h3) => C(<<<y,h3>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2251 (id H2233, kind mask)
-/
namespace Cert_H2233

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 5)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 0)))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.opq (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 0)))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 6, 7, 8], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 5, 8, 10], .clashSub [0, 3, 7, 10, 12], .clashSub [0, 1, 3, 4], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 9, 11], .split 0 [false], .clashSub [0, 1, 9, 12, 14], .clashSub [0, 3, 5, 6, 7, 9, 11, 14, 16], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 7, 10, 12], .clashSub [0, 3, 9, 12, 14], .split 2 [false], .clashSub [0, 1, 2, 4, 9, 12, 14], .clashSub [0, 3, 4, 5, 6, 7, 9, 11, 14, 16], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 8, 11, 13], .split 0 [false], .clashSub [0, 1, 11, 14, 16], .clashSub [0, 2, 3, 5, 6, 7, 9, 11, 13, 16, 18], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 8, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y (f (f y z) x))) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2233

/-!
## H2241
Law as stored: x = y*((x*((z*(y*x))*(x*y)))*y)
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) & S(x,y,h3) => C(y,<<x,<h2,h3>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2259 (id H2241, kind mask)
-/
namespace Cert_H2241

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 4) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.node (.var 0) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.opq (.var 1) (.var 0))) (.opq (.var 0) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clash, .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [1, 2, 3, 4, 5, 9, 10], .clashSub [0, 1, 2, 5, 6], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .split 5 [false], .clashSub [0, 2, 3, 6, 7], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 9, 10], .clashSub [1, 2, 3, 4, 5, 7, 8, 11, 12], .br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .clashSub [1, 2, 5, 6], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 9, 10], .clashSub [1, 2, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z (f y x)) (f x y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2241

/-!
## H2245
Law as stored: x = y*((x*x)*(y*(y*((z*y)*y))))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) => C(y,<<x,x>,<y,<y,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:2263 (id H2245, kind mask)
-/
namespace Cert_H2245

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 2) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 6], .clashSub [1, 2, 7], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 8], .clashSub [1, 2, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x x) (f y (f y (f (f z y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2245

/-!
## H2249
Law as stored: x = (y*(z*y))*((((y*x)*y)*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) & S(h2,y,h3) => C(<y,h1>,<<h3,x>,y>,x)
Provenance: runs8/sweep/clause.jsonl:2267 (id H2249, kind mask)
-/
namespace Cert_H2249

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 3)), (.node (.node (.var 5) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 1)) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .br [false, true], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 6, 8], .split 2 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 10, 12], .clashSub [1, 2, 3, 5, 7, 8, 12, 14], .clashSub [1, 2, 4, 6, 7, 11, 13], .clashSub [0, 1, 3], .split 0 [false], .split 0 [true], .clashSub [0, 1, 8, 10], .split 2 [false], .clashSub [0, 2, 4, 6, 7, 11, 13], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 7, 9, 10, 11, 16, 18], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 10, 12], .clashSub [1, 2, 4, 5, 12, 14], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 8, 10], .split 2 [false], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 12, 14], .clashSub [1, 2, 3, 5, 7, 8, 14, 16], .clashSub [1, 2, 4, 6, 7, 13, 15], .clashSub [0, 1, 3], .split 0 [false], .split 0 [true], .clashSub [0, 1, 10, 12], .split 2 [false], .clashSub [0, 2, 4, 6, 7, 13, 15], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 7, 9, 10, 11, 18, 20], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 12, 14], .clashSub [1, 2, 4, 5, 14, 16], .clashSub [0, 1, 2, 4], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .split 0 [true], .split 4 [false], .clashSub [0, 1, 3, 8], .split 3 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 6, 8, 13], .split 7 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 9, 14], .clashSub [1, 2, 3, 6, 8, 11, 16], .clashSub [0, 1, 3], .split 0 [false], .split 3 [false], .clashSub [0, 1, 3, 4, 6, 8, 11, 16], .clashSub [1, 2, 3, 8, 10, 13, 18], .split 3 [false], .clashSub [0, 2, 3, 8, 10, 13, 18], .clashSub [0, 1, 3, 4, 7, 8, 12, 13, 15, 20], .split 0 [false], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 6, 8, 11, 16], .clashSub [1, 2, 3, 8, 10, 13, 18], .clashSub [0, 1, 3], .split 0 [false], .split 3 [false], .clashSub [0, 1, 3, 4, 8, 10, 13, 18], .clashSub [1, 2, 3, 10, 12, 15, 20], .split 3 [false], .clashSub [0, 2, 3, 10, 12, 15, 20], .clashSub [0, 1, 3, 4, 7, 8, 14, 15, 17, 22], .clashSub [1, 2, 4, 5, 7, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z y)) (f (f (f (f y x) y) x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2249

/-!
## H2252
Law as stored: x = (y*(((y*y)*(y*(y*z)))*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<y,<<<y,y>,h2>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2270 (id H2252, kind mask)
-/
namespace Cert_H2252

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.var 4)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.var 1) (.var 2)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.opq (.var 1) (.var 2)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .clashSub [0, 4], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 6], .clashSub [0, 2, 3, 7], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 8], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 2, 3, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y y) (f y (f y z))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2252

#print axioms Cert_H2154.model
#print axioms Cert_H2159.model
#print axioms Cert_H2162.model
#print axioms Cert_H2164.model
#print axioms Cert_H2165.model
#print axioms Cert_H2173.model
#print axioms Cert_H2184.model
#print axioms Cert_H2189.model
#print axioms Cert_H2191.model
#print axioms Cert_H2201.model
#print axioms Cert_H2218.model
#print axioms Cert_H2233.model
#print axioms Cert_H2241.model
#print axioms Cert_H2245.model
#print axioms Cert_H2249.model
#print axioms Cert_H2252.model

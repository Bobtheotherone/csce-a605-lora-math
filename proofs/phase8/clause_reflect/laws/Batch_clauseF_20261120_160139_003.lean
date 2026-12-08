import ClauseReflectF
open ClauseReflect

/-!
# clauseF batch Batch_clauseF_20261120_160139_003
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H2116
Law as stored: x = ((y*z)*((y*(x*x))*y))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,<x,x>,h2) => C(<h1,<h2,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2137 (id H2116, kind mask)
-/
namespace Cert_H2116

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.node (.var 0) (.var 0)), (.var 4))], head := ((.node (.var 3) (.node (.var 4) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 1) (.free (.var 0) (.var 0))) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 0 [true], .clashSub [0, 1, 2, 3, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 9], .clashSub [0, 1, 3, 5, 6, 7, 8, 11], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [true], .clashSub [0, 1, 2, 3, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 11], .clashSub [0, 1, 3, 5, 6, 7, 8, 13], .clashSub [0, 1], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 3 [false], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 1, 3, 4, 5, 8, 9], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 5 [false], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 3, 4, 5, 10, 11]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f y (f x x)) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2116

/-!
## H2147
Law as stored: x = ((((y*(z*y))*y)*y)*(y*x))*(y*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) => C(<<<<y,h1>,y>,y>,h2>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:2167 (id H2147, kind mask)
-/
namespace Cert_H2147

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 3)) (.var 1)) (.var 1)) (.var 4)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)) (.var 1)) (.node (.var 1) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.opq (.var 2) (.var 1))) (.var 1)) (.var 1)) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .br [false, false], .clashSub [0, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 5, 6, 7], .clashSub [0, 1], .split 1 [true], .clashSub [0, 1, 5], .split 1 [false], .clashSub [0, 1, 3, 4, 8], .clashSub [1, 5, 6, 10], .clashSub [0, 2, 5], .clashSub [0, 2, 3, 6], .br [false, true], .clashSub [0, 3, 4, 5], .clashSub [0, 1], .split 1 [true], .clashSub [0, 2, 9], .split 1 [false], .clashSub [0, 1, 3, 5, 12], .clashSub [1, 5, 7, 14]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z y)) y) y) (f y x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2147

/-!
## H2215
Law as stored: x = (((y*y)*z)*((y*x)*y))*y
Program (stored text, orientation law): S(<y,y>,z,h1) & S(y,x,h2) => C(<h1,<h2,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:2233 (id H2215, kind mask)
-/
namespace Cert_H2215

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.var 3) (.node (.var 4) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.free (.var 1) (.var 1)) (.var 2)) (.free (.opq (.var 1) (.var 0)) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 0 [true], .clashSub [0, 1, 2, 3, 5, 6], .split 1 [false], .split 0 [true], .clashSub [0, 1, 2, 4, 5, 6, 7, 9, 10], .split 1 [false], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 3, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 8, 10, 11], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [true], .clashSub [0, 1, 2, 3, 7, 8], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [0, 1, 3, 4, 8, 9, 10, 11], .clashSub [0, 1, 3, 5, 6, 7, 8, 12, 13], .br [false, true], .split 0 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .split 0 [true], .split 1 [true], .split 0 [true], .clashSub [0, 1, 2, 4, 7, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 10, 12], .clashSub [0, 1, 3, 5, 6, 7, 9, 12, 14], .split 1 [false], .clashSub [0, 1, 3, 9, 11], .clashSub [0, 1, 3, 5, 11, 13], .split 1 [false], .split 2 [true], .clashSub [0, 1, 2, 4, 6, 9, 11], .split 1 [false], .clashSub [0, 1, 3, 12, 14], .clashSub [0, 1, 3, 5, 14, 16], .split 2 [true], .clashSub [0, 1, 2, 4, 6, 8, 11, 13], .split 1 [false], .clashSub [0, 1, 3, 14, 16], .clashSub [0, 1, 3, 5, 16, 18]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) z) (f (f y x) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2215

/-!
## H2220
Law as stored: x = y*(y*((z*((x*x)*x))*y))
Program (stored text, orientation law): S(<z,<<x,x>,x>>,y,h1) => C(y,<y,h1>,x)
Provenance: runs8/sweep/clause.jsonl:2238 (id H2220, kind mask)
-/
namespace Cert_H2220

def P : Program := [{ prem := [((.node (.var 2) (.node (.node (.var 0) (.var 0)) (.var 0))), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 1) (.var 3)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 2) (.node (.node (.var 0) (.var 0)) (.var 0))) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.opq (.free (.var 2) (.free (.free (.var 0) (.var 0)) (.var 0))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 2) (.node (.node (.var 0) (.var 0)) (.var 0))) (.var 1))))]
def I : List Ins := [.clash, .clash, .split 0 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 5, 6, 7], .clashSub [0, 1, 4, 5, 7, 8, 9], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 1, 4, 5, 6, 7, 8], .split 1 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f z (f (f x x) x)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2220

/-!
## H2228
Law as stored: x = ((y*(((x*x)*(x*x))*(y*z)))*y)*y
Program (stored text, orientation law): S(y,z,h1) & S(y,<<<x,x>,<x,x>>,h1>,h2) => C(<h2,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2246 (id H2228, kind mask)
-/
namespace Cert_H2228

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.node (.node (.node (.var 0) (.var 0)) (.node (.var 0) (.var 0))) (.var 3)), (.var 4))], head := ((.node (.var 4) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.node (.var 0) (.var 0))) (.node (.var 1) (.var 2)))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.free (.free (.free (.var 0) (.var 0)) (.free (.var 0) (.var 0))) (.opq (.var 1) (.var 2)))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.node (.var 0) (.var 0))) (.node (.var 1) (.var 2))))))]
def I : List Ins := [.clash, .clashSub [0, 1], .clashSub [0, 1], .br [false, false], .split 1 [true], .clashSub [0, 1, 4], .split 1 [false], .clashSub [0, 1, 4, 7, 9], .clashSub [0, 1, 3, 5, 6, 9], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4], .split 1 [true], .clashSub [0, 1, 6], .split 1 [false], .clashSub [0, 1, 4, 9, 11], .clashSub [0, 1, 3, 5, 6, 11], .br [false, false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f (f x x) (f x x)) (f y z))) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2228

/-!
## H2270
Law as stored: x = (((y*y)*((z*z)*y))*(y*x))*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<y,y>,<<z,z>,y>>,h1>,y,x)
Provenance: runs8/sweep/clause.jsonl:2287 (id H2270, kind mask)
-/
namespace Cert_H2270

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.var 2)) (.var 1))) (.var 3)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.var 2)) (.var 1))) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.free (.free (.var 2) (.var 2)) (.var 1))) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 1], .split 0 [true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2, 3, 6], .split 1 [false], .clashSub [0, 1, 4, 6, 9], .clashSub [0, 1, 3, 4, 5, 6, 8, 11]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f (f z z) y)) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2270

/-!
## H2328
Law as stored: x = (((((y*y)*z)*(y*x))*y)*y)*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<<<y,y>,z>,h1>,y>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2344 (id H2328, kind mask)
-/
namespace Cert_H2328

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 3)) (.var 1)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 0))) (.var 1)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.opq (.var 1) (.var 0))) (.var 1)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 2], .nobr, .clashSub [0, 2, 3], .clash, .clashSub [0, 2, 3, 4, 5]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) z) (f y x)) y) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2328

/-!
## H2343
Law as stored: x = y*((x*y)*((z*x)*((y*y)*y)))
Program (stored text, orientation law): S(x,y,h1) & S(z,x,h2) => C(y,<h1,<h2,<<y,y>,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2358 (id H2343, kind mask)
-/
namespace Cert_H2343

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.var 4) (.node (.node (.var 1) (.var 1)) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 2) (.var 0)) (.node (.node (.var 1) (.var 1)) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.opq (.var 2) (.var 0)) (.free (.free (.var 1) (.var 1)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 8], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .split 0 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 5, 6, 11], .clashSub [0, 1, 4, 5, 7, 8, 9], .split 2 [false], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 3, 4, 5, 6, 9, 11], .clashSub [0, 1], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 7, 9, 10], .clashSub [0, 1, 3, 4, 5, 7, 9, 11, 12], .split 4 [false], .clashSub [0, 2, 3, 4, 11], .clashSub [0, 1, 3, 4, 5, 6, 11, 13]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f (f z x) (f (f y y) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2343

/-!
## H2359
Law as stored: x = y*(y*(y*((x*y)*(z*(w*(y*y))))))
Program (stored text, orientation law): S(x,y,h1) => C(y,<y,<y,<h1,<z,<w,<y,y>>>>>>,x)
Provenance: runs8/sweep/clause.jsonl:2374 (id H2359, kind mask)
-/
namespace Cert_H2359

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 1) (.node (.var 4) (.node (.var 2) (.node (.var 3) (.node (.var 1) (.var 1))))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.var 3) (.node (.var 1) (.var 1))))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.free (.var 2) (.free (.var 3) (.free (.var 1) (.var 1)))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.nobr, .clash, .clashSub [1, 2], .clashSub [1, 2, 3], .split 0 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 7, 8, 9, 10], .clash, .clashSub [1, 2, 3, 4, 5, 6]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f y (f y (f (f x y) (f z (f w (f y y)))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holdsF cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2359

/-!
## H2370
Law as stored: x = ((((y*x)*y)*y)*(z*w))*y
Program (stored text, orientation law): S(y,x,h1) & S(z,w,h2) => C(<<<h1,y>,y>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:2385 (id H2370, kind mask)
-/
namespace Cert_H2370

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 4)), ((.var 2), (.var 3), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 1)) (.var 5)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 1)) (.node (.var 2) (.var 3))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.var 1)) (.opq (.var 2) (.var 3)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 3))))]
def I : List Ins := [.br [false, false], .clash, .clash, .br [false, false], .split 0 [true], .clashSub [0, 1, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 7, 8, 9], .clashSub [0, 1, 3, 5, 6, 9, 10, 11], .split 0 [true], .clashSub [0, 1, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 9, 10, 11], .clashSub [0, 1, 3, 5, 6, 11, 12, 13], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .br [false, false], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 1, 3, 6, 7, 8, 9], .split 4 [false], .clashSub [0, 1, 6, 7, 8, 9], .clashSub [0, 1, 3, 8, 9, 10, 11]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y x) y) y) (f z w)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holdsF cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H2370

/-!
## H2373
Law as stored: x = (((y*((x*x)*z))*(y*x))*y)*y
Program (stored text, orientation law): S(y,<<x,x>,z>,h1) & S(y,x,h2) => C(<<h1,h2>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:2388 (id H2373, kind mask)
-/
namespace Cert_H2373

def P : Program := [{ prem := [((.var 1), (.node (.node (.var 0) (.var 0)) (.var 2)), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.var 3) (.var 4)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 2))) (.node (.var 1) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.free (.free (.var 0) (.var 0)) (.var 2))) (.opq (.var 1) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 2))))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 4, 6], .clashSub [0, 1, 3, 4], .br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 4, 5, 6, 7], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 4, 5, 6, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 8, 9, 10, 11, 12], .clashSub [0, 1, 7, 8, 9, 11, 12, 13, 14], .clashSub [0, 1, 3, 4], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .br [false, true], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 4, 5, 6, 7]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f x x) z)) (f y x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2373

/-!
## H2384
Law as stored: x = (y*y)*(y*(((x*y)*(z*x))*(y*y)))
Program (stored text, orientation law): S(x,y,h1) & S(z,x,h2) => C(<y,y>,<y,<<h1,h2>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2399 (id H2384, kind mask)
-/
namespace Cert_H2384

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 1) (.node (.node (.var 3) (.var 4)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.var 0))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 1) (.free (.free (.opq (.var 0) (.var 1)) (.opq (.var 2) (.var 0))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [1, 6], .clashSub [1, 2, 4, 6, 7], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 4, 5], .clashSub [0, 1], .clashSub [1, 8], .clashSub [1, 2, 4, 8, 9], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 8], .clashSub [1, 3], .clashSub [0, 6], .clashSub [1, 8], .clashSub [1, 2, 8, 9], .clashSub [2, 4]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f y (f (f (f x y) (f z x)) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2384

/-!
## H2394
Law as stored: x = y*((x*y)*(z*(y*(y*y))))
Program (stored text, orientation law): S(x,y,h1) => C(y,<h1,<z,<y,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:2409 (id H2394, kind mask)
-/
namespace Cert_H2394

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 3) (.node (.var 2) (.node (.var 1) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.var 1) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.var 2) (.free (.var 1) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.nobr, .clash, .clash, .split 0 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 7, 8, 9], .clashSub [1, 2, 3, 4]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f z (f y (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2394

/-!
## H2424
Law as stored: x = (((y*y)*z)*(y*x))*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<y,y>,z>,h1>,y,x)
Provenance: runs8/sweep/clause.jsonl:2439 (id H2424, kind mask)
-/
namespace Cert_H2424

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 3)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .split 0 [true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .br [false, false], .clash, .split 1 [false], .clashSub [0, 1, 4, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 8, 9]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) z) (f y x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2424

/-!
## H2537
Law as stored: x = y*(((x*x)*y)*((y*y)*(z*y)))
Program (stored text, orientation law): S(<x,x>,y,h1) & S(z,y,h2) => C(y,<h1,<<y,y>,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:2549 (id H2537, kind mask)
-/
namespace Cert_H2537

def P : Program := [{ prem := [((.node (.var 0) (.var 0)), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.node (.var 1) (.var 1)) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.var 1)) (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.free (.var 0) (.var 0)) (.var 1)) (.free (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [true], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 4, 5, 6, 7, 8, 10, 11], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 10], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [true], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 11], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 10, 12], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 11, 12, 14], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 11, 12, 14], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 11, 13, 14, 16], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 0 [true], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 11], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 12, 13], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 8, 9, 10, 12, 13], .clashSub [0, 1, 3, 4, 7, 8, 10, 11, 12, 14, 15]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x x) y) (f (f y y) (f z y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2537

/-!
## H2543
Law as stored: x = y*((z*y)*(y*(x*y)))
Program (stored text, orientation law): S(z,y,h1) & S(x,y,h2) => C(y,<h1,<y,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:2555 (id H2543, kind mask)
-/
namespace Cert_H2543

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.var 1) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.node (.var 0) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 2) (.var 1)) (.free (.var 1) (.opq (.var 0) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 0 [true], .clashSub [0, 1, 2, 3, 5], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [0, 1, 4, 5, 6, 7, 8, 10], .split 3 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .br [false, false], .clashSub [0, 1, 2], .split 0 [true], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 10], .split 1 [false], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 9, 11], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 11, 13], .split 3 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 11, 13], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 11, 13, 15], .split 3 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .split 0 [true], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 3, 5, 6, 7, 9], .split 1 [false], .split 3 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 10], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 12], .split 3 [false], .clashSub [0, 1, 2, 5, 6, 8, 9, 10, 12], .clashSub [0, 1, 3, 4, 7, 8, 10, 11, 12, 14]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f z y) (f y (f x y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2543

/-!
## H2585
Law as stored: x = (((((y*x)*y)*z)*y)*(y*(x*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,<x,x>,h2) => C(<<<<h1,y>,z>,y>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:2597 (id H2585, kind mask)
-/
namespace Cert_H2585

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.node (.var 0) (.var 0)), (.var 4))], head := ((.node (.node (.node (.node (.var 3) (.var 1)) (.var 2)) (.var 1)) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 2)) (.var 1)) (.node (.var 1) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.var 2)) (.var 1)) (.opq (.var 1) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0)))))]
def I : List Ins := [.br [false, false], .clash, .split 1 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 1, 3, 5, 6, 8, 9], .clashSub [0, 2, 3, 4], .clashSub [0, 1], .br [false, false], .clash, .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 4, 7, 8, 9, 10, 11, 12, 13], .clashSub [0, 1, 3, 4], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 1 [true], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4, 6, 7, 8], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 11], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 9, 10, 11], .clashSub [0, 1, 3, 4, 6, 8, 9, 11, 12, 13], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 1], .br [false, true], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10, 11], .clashSub [1, 2, 3, 8, 9]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) y) z) y) (f y (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2585

/-!
## H2596
Law as stored: x = (((y*z)*(y*y))*(y*(x*x)))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,<x,x>,h2) => C(<<h1,<y,y>>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:2607 (id H2596, kind mask)
-/
namespace Cert_H2596

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.node (.var 0) (.var 0)), (.var 4))], head := ((.node (.node (.var 3) (.node (.var 1) (.var 1))) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 1))) (.node (.var 1) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 2)) (.free (.var 1) (.var 1))) (.opq (.var 1) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clash, .clashSub [0, 1], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3, 5, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 1, 3, 5, 6, 7, 8, 10, 12], .split 0 [true], .split 0 [true], .clashSub [0, 1, 2, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 11, 12, 13], .clashSub [0, 1, 3, 5, 6, 7, 13, 14, 15], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 11, 13], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 13, 15], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 13, 15], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 15, 17], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1], .br [false, false], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [0, 1, 3, 4, 5, 7, 9, 10], .split 1 [true], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 7, 10, 11], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 11, 12], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 13, 14], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 13, 14], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 15, 16]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) (f y y)) (f y (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2596

/-!
## H2599
Law as stored: x = (y*y)*((x*y)*(((y*z)*(y*y))*y))
Program (stored text, orientation law): S(x,y,h1) & S(y,z,h2) => C(<y,y>,<h1,<<h2,<y,y>>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:2610 (id H2599, kind mask)
-/
namespace Cert_H2599

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 3) (.node (.node (.var 4) (.node (.var 1) (.var 1))) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 1)) (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 1))) (.var 1))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.free (.opq (.var 1) (.var 2)) (.free (.var 1) (.var 1))) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 6], .clashSub [0, 1], .clashSub [1, 4, 7], .clashSub [0, 1, 2, 8], .clashSub [1, 2, 6], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 3, 7], .clashSub [0, 1, 2, 8], .split 2 [false], .clashSub [0, 2, 3, 9], .clashSub [0, 1, 3, 4, 5, 9, 11], .clashSub [0, 1], .clashSub [1, 4, 9], .clashSub [0, 1, 2, 10], .clashSub [1, 2, 6]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x y) (f (f (f y z) (f y y)) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2599

/-!
## H2687
Law as stored: x = (y*y)*((x*y)*((x*z)*(y*y)))
Program (stored text, orientation law): S(x,y,h1) & S(x,z,h2) => C(<y,y>,<h1,<h2,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:2697 (id H2687, kind mask)
-/
namespace Cert_H2687

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 3) (.node (.var 4) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 6], .split 0 [false], .clashSub [0, 2, 3, 5, 9], .clashSub [0, 1, 4, 5, 7, 11], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 8], .split 0 [false], .clashSub [0, 2, 3, 5, 11], .clashSub [0, 1, 4, 5, 7, 13], .clashSub [0, 1, 2, 7, 8], .br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 8], .split 0 [false], .clashSub [0, 2, 5, 10, 11], .clashSub [0, 1, 4, 5, 7, 13], .split 2 [false], .clashSub [0, 2, 3, 8, 9], .clashSub [0, 1, 3, 4, 5, 8, 10, 11], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 10], .split 0 [false], .clashSub [0, 2, 5, 12, 13], .clashSub [0, 1, 4, 5, 7, 15], .split 4 [false], .clashSub [0, 2, 3, 10, 11], .clashSub [0, 1, 3, 4, 5, 10, 12, 13]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x y) (f (f x z) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2687

#print axioms Cert_H2116.model
#print axioms Cert_H2147.model
#print axioms Cert_H2215.model
#print axioms Cert_H2220.model
#print axioms Cert_H2228.model
#print axioms Cert_H2270.model
#print axioms Cert_H2328.model
#print axioms Cert_H2343.model
#print axioms Cert_H2359.model
#print axioms Cert_H2370.model
#print axioms Cert_H2373.model
#print axioms Cert_H2384.model
#print axioms Cert_H2394.model
#print axioms Cert_H2424.model
#print axioms Cert_H2537.model
#print axioms Cert_H2543.model
#print axioms Cert_H2585.model
#print axioms Cert_H2596.model
#print axioms Cert_H2599.model
#print axioms Cert_H2687.model

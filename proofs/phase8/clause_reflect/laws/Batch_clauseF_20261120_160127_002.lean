import ClauseReflectF
open ClauseReflect

/-!
# clauseF batch Batch_clauseF_20261120_160127_002
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H1180
Law as stored: x = ((y*x)*((y*y)*(x*z)))*y
Program (stored text, orientation law): S(y,x,h1) & S(x,z,h2) => C(<h1,<<y,y>,h2>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1220 (id H1180, kind mask)
-/
namespace Cert_H1180

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.var 3) (.node (.node (.var 1) (.var 1)) (.var 4))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 0)) (.node (.node (.var 1) (.var 1)) (.node (.var 0) (.var 2)))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 0)) (.free (.free (.var 1) (.var 1)) (.opq (.var 0) (.var 2))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .split 0 [true], .clashSub [0, 1, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 7], .clashSub [0, 1, 3, 5, 6, 9], .clashSub [0, 1, 2, 3, 5], .split 0 [true], .clashSub [0, 1, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 9], .clashSub [0, 1, 3, 5, 6, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 7, 8], .split 1 [false], .clashSub [0, 4, 5, 6, 7, 8, 11], .split 0 [true], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 14], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 17], .clashSub [0, 1, 3, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 19], .clashSub [0, 1], .br [false, false], .split 0 [true], .clashSub [0, 1, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 7], .clashSub [0, 1, 3, 5, 6, 9], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .split 0 [true], .clashSub [0, 1, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 9], .clashSub [0, 1, 3, 5, 6, 11], .split 4 [false], .clashSub [0, 1, 2, 3, 7, 8, 9], .clashSub [0, 1, 3, 4, 5, 9, 10, 11]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y x) (f (f y y) (f x z))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1180

/-!
## H1218
Law as stored: x = y*(y*(y*(((x*x)*y)*(z*y))))
Program (stored text, orientation law): S(<x,x>,y,h1) & S(z,y,h2) => C(y,<y,<y,<h1,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:1257 (id H1218, kind mask)
-/
namespace Cert_H1218

def P : Program := [{ prem := [((.node (.var 0) (.var 0)), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 1) (.node (.var 3) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.var 1)) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 1) (.free (.opq (.free (.var 0) (.var 0)) (.var 1)) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 6], .clashSub [1, 2, 3, 7], .br [false, false], .split 0 [false], .clashSub [0, 2, 3, 6], .clashSub [1, 4, 5, 7, 8, 9], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [1, 8, 10], .split 2 [false], .clashSub [0, 2, 3, 4, 6, 8], .clashSub [1, 9, 11], .split 2 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [1, 10, 12], .clashSub [1, 7, 9, 10, 11], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 8, 10, 11, 12], .split 4 [false], .clashSub [0, 2, 3, 4, 8, 10], .clashSub [1, 11, 13]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 0 [false], .split 2 [false], .clash, .same, .clash]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f y (f (f (f x x) y) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1218

/-!
## H1349
Law as stored: x = y*((x*y)*(((x*x)*z)*(y*y)))
Program (stored text, orientation law): S(x,y,h1) & S(<x,x>,z,h2) => C(y,<h1,<h2,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:1386 (id H1349, kind mask)
-/
namespace Cert_H1349

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.node (.var 0) (.var 0)), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.var 4) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.node (.var 0) (.var 0)) (.var 2)) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.opq (.free (.var 0) (.var 0)) (.var 2)) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1], .br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 6, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 3, 4, 5, 6, 9, 11], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 5, 6, 13], .clashSub [0, 1, 4, 5, 7, 8], .split 4 [false], .clashSub [0, 2, 3, 4, 11], .clashSub [0, 1, 3, 4, 5, 6, 11, 13]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f (f (f x x) z) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1349

/-!
## H1388
Law as stored: x = y*(y*((x*y)*((x*(z*z))*y)))
Program (stored text, orientation law): S(x,y,h1) & S(<x,<z,z>>,y,h2) => C(y,<y,<h1,h2>>,x)
Provenance: runs8/sweep/clause.jsonl:1425 (id H1388, kind mask)
-/
namespace Cert_H1388

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.node (.var 0) (.node (.var 2) (.var 2))), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 3) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 0) (.node (.var 2) (.var 2))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.opq (.free (.var 0) (.free (.var 2) (.var 2))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.node (.var 2) (.var 2))) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 5, 6], .clashSub [0, 1, 3, 4], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3, 6], .split 0 [false], .clashSub [0, 4, 5, 6, 9], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 2, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 8], .clashSub [0, 1, 3, 4, 5, 7, 10], .clashSub [0, 1, 2, 8], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 5, 6], .clashSub [0, 1, 3, 4], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 4, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 10, 12], .clashSub [0, 1, 7, 8, 9, 10, 12, 13], .clashSub [0, 1, 3, 4], .split 2 [false], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [0, 1, 3, 4, 5, 9, 11], .clashSub [1, 2, 3, 6, 7]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x y) (f (f x (f z z)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1388

/-!
## H1413
Law as stored: x = ((y*((y*y)*(z*y)))*(y*x))*(y*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) => C(<<y,<<y,y>,h1>>,h2>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:1448 (id H1413, kind mask)
-/
namespace Cert_H1413

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.var 3))) (.var 4)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.node (.var 2) (.var 1)))) (.node (.var 1) (.var 0))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.var 1) (.free (.free (.var 1) (.var 1)) (.opq (.var 2) (.var 1)))) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .clash, .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 4, 6], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [0, 1], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 6], .br [false, false], .clashSub [0, 3, 7], .clashSub [0, 1], .clashSub [0, 5, 9], .clashSub [0, 1]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f (f y y) (f z y))) (f y x)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1413

/-!
## H1482
Law as stored: x = y*(y*((x*y)*((x*z)*(y*y))))
Program (stored text, orientation law): S(x,y,h1) & S(x,z,h2) => C(y,<y,<h1,<h2,<y,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1516 (id H1482, kind mask)
-/
namespace Cert_H1482

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 3) (.node (.var 4) (.node (.var 1) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.free (.var 1) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.nobr, .nobr, .clash, .clashSub [1, 2], .split 0 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 4, 5, 7, 8, 9], .clash]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x y) (f (f x z) (f y y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1482

/-!
## H1513
Law as stored: x = ((((y*(y*x))*y)*y)*z)*y
Program (stored text, orientation law): S(y,x,h1) & S(y,h1,h2) => C(<<<h2,y>,y>,z>,y,x)
Provenance: runs8/sweep/clause.jsonl:1546 (id H1513, kind mask)
-/
namespace Cert_H1513

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 1)) (.var 2)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 0))) (.var 1)) (.var 1)) (.var 2)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 1) (.var 0))) (.var 1)) (.var 1)) (.var 2))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6, 7, 8, 9], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6, 7, 8]]
def IF : List EIns := [.split 0 [true], .split 0 [false], .split 0 [true], .split 0 [false], .same, .clash, .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .split 3 [false], .split 3 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f y x)) y) y) z) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1513

/-!
## H1533
Law as stored: x = (((y*y)*z)*(y*(y*x)))*(y*y)
Program (stored text, orientation law): S(y,x,h1) & S(y,h1,h2) => C(<<<y,y>,z>,h2>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:1566 (id H1533, kind mask)
-/
namespace Cert_H1533

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 4)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.node (.var 1) (.var 0)))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.opq (.var 1) (.opq (.var 1) (.var 0))))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.clash, .split 1 [true], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [1, 3, 4, 6, 7, 9], .clashSub [0, 1, 3, 5, 6, 8], .br [false, false], .br [false, true], .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1], .split 2 [false], .split 2 [false], .clashSub [0, 2, 5, 10, 11], .clashSub [1, 3, 4, 5, 6, 7, 12, 13], .clashSub [0, 1, 3, 4, 5, 6, 11, 12], .clashSub [0, 1]]
def IF : List EIns := [.split 0 [true], .split 0 [false], .split 0 [true], .split 0 [false], .same, .clash, .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .split 3 [false], .split 3 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) z) (f y (f y x))) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1533

/-!
## H1546
Law as stored: x = (((y*(y*y))*z)*(y*(y*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,h1,h2) => C(<<<y,<y,y>>,z>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:1579 (id H1546, kind mask)
-/
namespace Cert_H1546

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.var 2)) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 1) (.var 1))) (.var 2)) (.node (.var 1) (.node (.var 1) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.free (.var 1) (.var 1))) (.var 2)) (.opq (.var 1) (.opq (.var 1) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.clash, .clash, .split 1 [true], .clashSub [0, 1, 3, 4], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6, 8, 9], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6, 7], .split 2 [false], .split 2 [false], .clashSub [0, 2, 5, 10, 11], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 11, 12]]
def IF : List EIns := [.split 0 [true], .split 0 [false], .split 0 [true], .split 0 [false], .same, .clash, .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .split 3 [false], .split 3 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f y y)) z) (f y (f y x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1546

/-!
## H1594
Law as stored: x = (((y*y)*z)*(y*x))*z
Program (stored text, orientation law): S(y,x,h1) => C(<<<y,y>,z>,h1>,z,x)
Provenance: runs8/sweep/clause.jsonl:1625 (id H1594, kind mask)
-/
namespace Cert_H1594

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 3)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 0))) (.var 2))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.opq (.var 1) (.var 0)))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .split 0 [true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .br [false, false], .clash, .split 1 [false], .clashSub [0, 1, 4, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 8, 9]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) z) (f y x)) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1594

/-!
## H1625
Law as stored: x = (((y*y)*z)*(((y*x)*y)*(y*x)))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,x,h2) => C(<<<y,y>,z>,<<h1,y>,h2>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1655 (id H1625, kind mask)
-/
namespace Cert_H1625

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.var 3) (.var 1)) (.var 4))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.var 1) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.opq (.var 1) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .split 0 [true], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .br [false, false], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 3, 4], .clashSub [0, 1, 2, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 3, 5, 7], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .br [true, false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 7], .clashSub [0, 1, 5], .clashSub [0, 1, 2, 6, 10, 11]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) z) (f (f (f y x) y) (f y x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1625

/-!
## H1695
Law as stored: x = (((y*x)*y)*((x*x)*z))*(y*y)
Program (stored text, orientation law): S(y,x,h1) & S(<x,x>,z,h2) => C(<<h1,y>,h2>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:1721 (id H1695, kind mask)
-/
namespace Cert_H1695

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.node (.var 0) (.var 0)), (.var 2), (.var 4))], head := ((.node (.node (.var 3) (.var 1)) (.var 4)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 2))) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.opq (.free (.var 0) (.var 0)) (.var 2)))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 2))))]
def I : List Ins := [.br [false, false], .split 0 [true], .clash, .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 1], .br [false, false], .clash, .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1], .br [false, true], .split 2 [false], .split 1 [true], .clashSub [0, 1, 2, 6, 8], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 10, 11, 12], .clashSub [1, 3, 4], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 12, 13, 14], .clashSub [0, 1, 3, 4, 6, 8, 10, 11, 12, 13, 14, 16, 17], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 1], .split 0 [true], .clashSub [0, 2, 4, 8], .split 0 [false], .clashSub [0, 1, 3, 5, 7, 11], .clashSub [0, 1, 3, 5, 7, 9, 13]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y x) y) (f (f x x) z)) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1695

/-!
## H1705
Law as stored: x = ((y*z)*((y*((x*x)*x))*y))*y
Program (stored text, orientation law): S(y,z,h1) & S(y,<<x,x>,x>,h2) => C(<h1,<h2,y>>,y,x)
Provenance: runs8/sweep/clause.jsonl:1730 (id H1705, kind mask)
-/
namespace Cert_H1705

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.node (.node (.var 0) (.var 0)) (.var 0)), (.var 4))], head := ((.node (.var 3) (.node (.var 4) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 0))) (.var 1))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.free (.opq (.var 1) (.free (.free (.var 0) (.var 0)) (.var 0))) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 0)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [0, 1, 2], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 0 [true], .clashSub [0, 1, 2, 3, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 10], .clashSub [0, 1, 3, 5, 6, 7, 8, 12], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 0 [true], .clashSub [0, 1, 2, 3, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 12], .clashSub [0, 1, 3, 5, 6, 7, 8, 14], .clashSub [0, 1], .clashSub [0, 1, 2], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 3 [false], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 3, 4, 5, 9, 10], .split 3 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 5 [false], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [0, 1, 3, 4, 5, 11, 12]]
def IF : List EIns := [.split 1 [true], .split 2 [true], .same, .split 1 [false], .clash, .clash, .split 4 [false], .split 1 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f (f y (f (f x x) x)) y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1705

/-!
## H1747
Law as stored: x = (y*y)*(y*((x*y)*((y*z)*y)))
Program (stored text, orientation law): S(x,y,h1) & S(y,z,h2) => C(<y,y>,<y,<h1,<h2,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:1772 (id H1747, kind mask)
-/
namespace Cert_H1747

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.var 1) (.node (.var 3) (.node (.var 4) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.node (.var 1) (.var 2)) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.free (.opq (.var 1) (.var 2)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 3], .clashSub [0, 1, 2, 6], .clashSub [1, 2, 3, 7], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .clashSub [0, 7], .clashSub [1, 5]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f y (f (f x y) (f (f y z) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1747

/-!
## H1789
Law as stored: x = (((((y*y)*z)*y)*(y*x))*y)*y
Program (stored text, orientation law): S(y,x,h1) => C(<<<<<y,y>,z>,y>,h1>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:1814 (id H1789, kind mask)
-/
namespace Cert_H1789

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 1)) (.var 3)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 1)) (.node (.var 1) (.var 0))) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.var 1)) (.opq (.var 1) (.var 0))) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.clash, .clashSub [0, 2], .clash, .nobr, .clashSub [0, 2, 3, 4], .clash]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) z) y) (f y x)) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1789

/-!
## H1827
Law as stored: x = ((((y*(x*x))*y)*y)*z)*y
Program (stored text, orientation law): S(y,<x,x>,h1) => C(<<<h1,y>,y>,z>,y,x)
Provenance: runs8/sweep/clause.jsonl:1851 (id H1827, kind mask)
-/
namespace Cert_H1827

def P : Program := [{ prem := [((.var 1), (.node (.var 0) (.var 0)), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 1)) (.var 2)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.var 1)) (.var 1)) (.var 2)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.free (.var 0) (.var 0))) (.var 1)) (.var 1)) (.var 2))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 0)))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .split 0 [true], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 5, 6, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3, 5, 6, 7, 8]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f x x)) y) y) z) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1827

/-!
## H1867
Law as stored: x = (((y*x)*y)*((x*x)*z))*y
Program (stored text, orientation law): S(y,x,h1) & S(<x,x>,z,h2) => C(<<h1,y>,h2>,y,x)
Provenance: runs8/sweep/clause.jsonl:1890 (id H1867, kind mask)
-/
namespace Cert_H1867

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.node (.var 0) (.var 0)), (.var 2), (.var 4))], head := ((.node (.node (.var 3) (.var 1)) (.var 4)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 2))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.opq (.free (.var 0) (.var 0)) (.var 2)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .br [false, false], .clash, .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1], .br [false, false], .split 2 [false], .split 1 [true], .clashSub [0, 1, 2, 6, 8], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 10, 11, 12], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 12, 13, 14], .clashSub [0, 1, 3, 4, 6, 8, 10, 11, 12, 13, 14, 16, 17], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10], .split 0 [false], .split 0 [true], .split 2 [false], .clashSub [0, 1, 3, 9, 11], .clashSub [0, 1, 3, 4, 5, 11, 12, 13], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 5, 6, 12, 13, 14], .clashSub [0, 1, 3, 4, 6, 7, 8, 14, 15, 16], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 14, 15, 16], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 16, 17, 18], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 13, 14], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 19], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 19], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 12, 13, 14, 15, 17, 18, 20, 21]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y x) y) (f (f x x) z)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1867

/-!
## H1904
Law as stored: x = y*((x*(y*y))*(y*((y*z)*y)))
Program (stored text, orientation law): S(x,<y,y>,h1) & S(y,z,h2) & S(h2,y,h3) => C(y,<h1,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:1927 (id H1904, kind mask)
-/
namespace Cert_H1904

def P : Program := [{ prem := [((.var 0), (.node (.var 1) (.var 1)), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 3) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.free (.var 1) (.var 1))) (.free (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 1))))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 4, 5, 6, 7, 8, 9, 11, 12], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 8, 9], .split 1 [true], .clashSub [0, 4, 5, 6, 7, 11, 12], .split 2 [true], .clashSub [0, 2, 7, 14, 15], .split 0 [false], .clashSub [0, 2, 3, 5, 10, 17, 18], .clashSub [0, 1, 4, 5, 7, 12, 19, 20], .split 3 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 3, 4, 5, 7], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 6, 10, 11], .clashSub [0, 1, 3, 4, 5, 6, 8, 12, 13], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .split 0 [true], .split 1 [true], .clashSub [0, 1, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 8, 9, 10], .split 0 [false], .split 7 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 12, 14, 15], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 14, 16, 17], .split 7 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 14, 16, 17], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 11, 16, 18, 19], .split 0 [true], .split 2 [false], .split 4 [true], .clashSub [0, 2, 5, 11, 12], .split 0 [false], .clashSub [0, 2, 3, 14, 15], .clashSub [0, 1, 4, 5, 16, 17], .clashSub [0, 1, 3, 5, 6, 7, 8], .split 0 [false], .split 7 [true], .clashSub [0, 1, 3, 4, 7, 13, 14], .split 0 [false], .clashSub [0, 2, 3, 16, 17], .clashSub [0, 1, 4, 5, 18, 19], .split 7 [true], .clashSub [0, 1, 2, 5, 6, 9, 15, 16], .split 0 [false], .clashSub [0, 2, 3, 18, 19], .clashSub [0, 1, 4, 5, 20, 21]]
def IF : List EIns := [.split 0 [true], .split 2 [true], .same, .split 0 [false], .clash, .clash, .split 5 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y y)) (f y (f (f y z) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1904

/-!
## H1971
Law as stored: x = y*(y*((x*y)*(z*((y*y)*y))))
Program (stored text, orientation law): S(x,y,h1) => C(y,<y,<h1,<z,<<y,y>,y>>>>,x)
Provenance: runs8/sweep/clause.jsonl:1994 (id H1971, kind mask)
-/
namespace Cert_H1971

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.var 1), (.node (.var 1) (.node (.var 3) (.node (.var 2) (.node (.node (.var 1) (.var 1)) (.var 1))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 2) (.node (.node (.var 1) (.var 1)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.free (.var 2) (.free (.free (.var 1) (.var 1)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.nobr, .clash, .clash, .clashSub [1, 2, 3], .split 0 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 7, 8, 9, 10], .clashSub [0, 1, 2, 3, 4]]
def IF : List EIns := [.split 0 [true], .split 0 [true], .same, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f (f x y) (f z (f (f y y) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H1971

/-!
## H2031
Law as stored: x = y*((y*y)*(y*(((x*x)*y)*(z*y))))
Program (stored text, orientation law): S(<x,x>,y,h1) & S(z,y,h2) => C(y,<<y,y>,<y,<h1,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:2054 (id H2031, kind mask)
-/
namespace Cert_H2031

def P : Program := [{ prem := [((.node (.var 0) (.var 0)), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.var 3) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.var 1)) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.var 1) (.free (.opq (.free (.var 0) (.var 0)) (.var 1)) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .clashSub [0, 1], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [true], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .clashSub [0, 2, 5, 6, 8, 9], .clashSub [0, 1, 4, 5, 7, 8, 9, 10], .clashSub [1, 2, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 2 [false], .clashSub [0, 2, 3, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 7], .br [false, false], .split 0 [true], .clashSub [0, 2, 3, 6], .split 0 [false], .clashSub [0, 2, 5, 6, 9], .clashSub [0, 1, 4, 5, 7, 8, 11], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [0, 1, 3, 4, 5, 7, 9], .clashSub [0, 1, 2, 9], .split 0 [false], .split 1 [true], .split 2 [true], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .split 0 [false], .clashSub [0, 2, 12, 14], .clashSub [0, 1, 4, 5, 6, 12, 15], .split 0 [false], .clashSub [0, 2, 9, 11, 12, 13], .clashSub [1, 3, 6, 8, 9], .split 1 [true], .split 2 [true], .clashSub [0, 1, 5, 6, 7, 9, 10, 12], .split 0 [false], .clashSub [0, 2, 14, 16], .clashSub [0, 1, 4, 5, 6, 14, 17], .split 0 [false], .clashSub [0, 2, 11, 13, 14, 15], .split 3 [false], .clashSub [0, 1, 2, 5, 6, 14, 17], .clashSub [0, 1, 6, 7, 12, 13, 14, 16, 17, 19], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [0, 1, 2, 11]]
def IF : List EIns := [.split 0 [true], .split 1 [true], .same, .split 0 [false], .clash, .clash, .split 3 [false], .split 0 [false], .clash, .clash, .same]

theorem cert : checkF 1000000 1000000 P 0 t m0 m1 0 τ I IF = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f y y) (f y (f (f (f x x) y) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holdsF cert (fun i => [x, y, z].getD i x)⟩

end Cert_H2031

#print axioms Cert_H1180.model
#print axioms Cert_H1218.model
#print axioms Cert_H1349.model
#print axioms Cert_H1388.model
#print axioms Cert_H1413.model
#print axioms Cert_H1482.model
#print axioms Cert_H1513.model
#print axioms Cert_H1533.model
#print axioms Cert_H1546.model
#print axioms Cert_H1594.model
#print axioms Cert_H1625.model
#print axioms Cert_H1695.model
#print axioms Cert_H1705.model
#print axioms Cert_H1747.model
#print axioms Cert_H1789.model
#print axioms Cert_H1827.model
#print axioms Cert_H1867.model
#print axioms Cert_H1904.model
#print axioms Cert_H1971.model
#print axioms Cert_H2031.model

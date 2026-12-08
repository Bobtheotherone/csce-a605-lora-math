import ClauseReflect
open ClauseReflect

/-!
# open batch Batch_open_20261120_143444_000
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## open_all:O0798
Law as stored: x = ((y*x)*((y*y)*((x*x)*(z*x))))*y
Program (stored text, orientation law): S(y,x,h1) & S(z,x,h2) => C(<h1,<<y,y>,<<x,x>,h2>>>,y,x)
Provenance: runs8/clause/open_probe.jsonl:4 (id open_all:O0798, kind symbolic:mask)
-/
namespace Cert_open_all_O0798

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 0), (.var 4))], head := ((.node (.var 3) (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 0)) (.var 4)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 0)) (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 0)) (.node (.var 2) (.var 0))))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.var 0)) (.free (.free (.var 1) (.var 1)) (.free (.free (.var 0) (.var 0)) (.opq (.var 2) (.var 0)))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 6], .clashSub [0, 2, 3, 8], .clashSub [0, 1, 2, 3, 5, 7], .split 0 [false], .clashSub [0, 1, 6], .clashSub [0, 2, 3, 8], .split 0 [false], .clashSub [0, 1, 8], .clashSub [0, 2, 3, 10], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [0, 1], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 6], .clashSub [0, 2, 3, 8], .clashSub [0, 1, 2, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 6], .clashSub [0, 2, 3, 8], .split 0 [false], .clashSub [0, 1, 8], .clashSub [0, 2, 3, 10], .clashSub [0, 1, 2, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y x) (f (f y y) (f (f x x) (f z x)))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_open_all_O0798

/-!
## open_all:O0035
Law as stored: x = ((((y*(x*y))*(y*(y*z)))*x)*y)*y
Program (stored text, orientation law): S(x,y,h1) & S(y,h1,h2) & S(y,z,h3) & S(y,h3,h4) => C(<<<h2,h4>,x>,y>,y,x)
Provenance: runs8/clause/open_probe.jsonl:14 (id open_all:O0035, kind symbolic:mask)
-/
namespace Cert_open_all_O0035

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 2), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 4) (.var 6)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 1))) (.node (.var 1) (.node (.var 1) (.var 2)))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 0) (.var 1))) (.opq (.var 1) (.opq (.var 1) (.var 2)))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .br [false, true], .clash, .split 0 [false], .split 0 [false], .clashSub [0, 2, 4, 5, 7], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6, 8, 9], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [0, 2, 3, 4, 5, 6, 9], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 2, 4, 5, 9], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6, 10, 11], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 9], .clashSub [0, 2, 3, 4, 5, 6, 11], .clashSub [0, 1, 2, 3, 8, 9], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 12], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 11], .clashSub [0, 2, 3, 4, 5, 6, 13], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 8, 9], .clashSub [1, 2, 3], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 9], .clashSub [0, 1, 2, 3, 4, 5, 9, 10], .clashSub [0, 1, 2, 10, 11], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 9], .clashSub [0, 2, 3, 4, 5, 6, 11], .clashSub [0, 1, 2, 3, 4, 11, 12], .clashSub [0, 1, 2, 12, 13], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [0, 1, 2, 10, 11], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 11, 12], .clashSub [0, 1, 2, 12, 13], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 3, 4, 13, 14], .clashSub [0, 1, 2, 14, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f x y)) (f y (f y z))) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_open_all_O0035

/-!
## open_all:O0007
Law as stored: x = (((((y*x)*y)*(y*(y*z)))*x)*y)*y
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) & S(y,h2,h3) => C(<<<<h1,y>,h3>,x>,y>,y,x)
Provenance: runs8/clause/open_probe.jsonl:19 (id open_all:O0007, kind symbolic:mask)
-/
namespace Cert_open_all_O0007

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.node (.var 3) (.var 1)) (.var 5)) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.var 1) (.node (.var 1) (.var 2)))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.opq (.var 1) (.opq (.var 1) (.var 2)))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .br [false, true], .clashSub [0, 4, 5], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 9, 10], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 6, 7], .clashSub [0, 2, 3, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 11, 12], .clashSub [0, 8, 9], .split 0 [false], .clashSub [0, 1, 3, 10, 11], .clashSub [0, 2, 3, 5, 10, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 11, 12], .clashSub [0, 2, 3, 4, 5, 6, 13, 14], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 8, 9], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 6, 7, 8], .clashSub [0, 2, 3, 7, 8, 9], .clashSub [0, 1, 2, 10, 11], .clashSub [0, 8, 9, 10], .clashSub [0, 2, 3, 4, 9, 10, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) y) (f y (f y z))) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_open_all_O0007

/-!
## open_all:O1557
Law as stored: x = y*(x*(y*((((z*y)*z)*(y*x))*y)))
Program (stored text, orientation law): S(z,y,h1) & S(h1,z,h2) & S(y,x,h3) & S(h2,h3,h4) & S(h4,y,h5) => C(y,<x,<y,h5>>,x)
Provenance: runs8/clause/open_probe.jsonl:20 (id open_all:O1557, kind symbolic:mask)
-/
namespace Cert_open_all_O1557

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 0), (.var 5)), ((.var 4), (.var 5), (.var 6)), ((.var 6), (.var 1), (.var 7))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 7))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.node (.node (.var 2) (.var 1)) (.var 2)) (.node (.var 1) (.var 0))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.opq (.opq (.var 2) (.var 1)) (.var 2)) (.opq (.var 1) (.var 0))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.var 2)) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.node (.node (.node (.var 2) (.var 1)) (.var 2)) (.node (.var 1) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 5, 6], .br [false, true], .clashSub [0, 1, 2], .clash, .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clash, .clashSub [1, 2, 3, 7, 8], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 10, 11], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 5, 7, 8], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 3, 7, 9, 10], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 10, 11], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .split 4 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 8, 9], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f (f (f z y) z) (f y x)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_open_all_O1557

/-!
## open_all:O0896
Law as stored: x = (y*(((y*x)*(y*(y*z)))*x))*(x*y)
Program (stored text, orientation law): S(y,x,h1) & S(y,z,h2) & S(x,y,h3) => C(<y,<<h1,<y,h2>>,x>>,h3,x)
Provenance: runs8/clause/open_probe.jsonl:21 (id open_all:O0896, kind symbolic:mask)
-/
namespace Cert_open_all_O0896

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 3) (.node (.var 1) (.var 4))) (.var 0))), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 2)))) (.var 0))) (.node (.var 0) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 1) (.var 0)) (.free (.var 1) (.opq (.var 1) (.var 2)))) (.var 0)))
def m1 : MTm := (.opq (.var 0) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [true], .clash, .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [0, 5, 7, 8, 9], .clashSub [0, 2, 3, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [0, 2, 3, 4, 5, 6, 9], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [true], .clashSub [0, 1, 2, 3, 4, 5, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6, 10], .clashSub [0, 5, 7, 8, 9, 10], .clashSub [0, 2, 3, 7], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 9], .clashSub [0, 2, 3, 4, 5, 6, 11], .br [false, false], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 5, 7, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6, 8, 9], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 9, 10], .br [false, true], .split 0 [false], .split 1 [false], .split 3 [false], .clashSub [0, 1, 4, 5, 12, 13], .clashSub [0, 2, 3, 6, 7, 14, 15], .split 3 [false], .clashSub [0, 1, 3, 6, 7, 14, 15], .clashSub [0, 2, 3, 5, 8, 9, 16, 17], .split 1 [false], .split 3 [false], .clashSub [0, 1, 6, 7, 14, 15], .clashSub [0, 2, 3, 8, 9, 16, 17], .split 3 [false], .clashSub [0, 1, 3, 8, 9, 16, 17], .clashSub [0, 2, 3, 5, 10, 11, 18, 19], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 2, 3, 4, 5, 9, 10], .split 1 [false], .clashSub [0, 1, 3, 4, 8, 9], .clashSub [0, 2, 3, 5, 6, 10, 11], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 11, 12], .br [false, true], .split 0 [false], .split 1 [false], .split 6 [false], .clashSub [0, 1, 4, 5, 14, 15], .clashSub [0, 2, 3, 6, 7, 16, 17], .split 6 [false], .clashSub [0, 1, 3, 6, 7, 16, 17], .clashSub [0, 2, 3, 5, 8, 9, 18, 19], .split 1 [false], .split 6 [false], .clashSub [0, 1, 6, 7, 16, 17], .clashSub [0, 2, 3, 8, 9, 18, 19], .split 6 [false], .clashSub [0, 1, 3, 8, 9, 18, 19], .clashSub [0, 2, 3, 5, 10, 11, 20, 21]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y x) (f y (f y z))) x)) (f x y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_open_all_O0896

/-!
## open_all:O1306
Law as stored: x = y*((x*((y*z)*x))*(y*((y*x)*y)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) & S(y,x,h3) & S(h3,y,h4) => C(y,<<x,h2>,<y,h4>>,x)
Provenance: runs8/clause/open_probe.jsonl:24 (id open_all:O1306, kind symbolic:mask)
-/
namespace Cert_open_all_O1306

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 1), (.var 0), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 6))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.var 0))) (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 1) (.var 2)) (.var 0))) (.free (.var 1) (.opq (.opq (.var 1) (.var 0)) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 9, 10, 11], .clashSub [0, 1, 2, 4], .br [false, true], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9], .clashSub [1, 2, 3], .clashSub [1, 2, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 7, 8, 9], .clashSub [0, 1, 2, 4], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y z) x)) (f y (f (f y x) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_open_all_O1306

/-!
## open_all:O1587
Law as stored: x = y*(x*(y*((y*x)*((x*(z*y))*y))))
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) & S(x,h2,h3) & S(h3,y,h4) => C(y,<x,<y,<h1,h4>>>,x)
Provenance: runs8/clause/open_probe.jsonl:27 (id open_all:O1587, kind symbolic:mask)
-/
namespace Cert_open_all_O1587

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 0), (.var 4), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.node (.var 3) (.var 6)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 1) (.var 0)) (.node (.node (.var 0) (.node (.var 2) (.var 1))) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.opq (.var 1) (.var 0)) (.opq (.opq (.var 0) (.opq (.var 2) (.var 1))) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.node (.var 0) (.node (.var 2) (.var 1))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 7], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 9], .clashSub [1, 2, 4, 5, 6, 11], .clashSub [0, 1, 2, 3, 9], .split 4 [false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [1, 2, 4, 5, 6, 8, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 9], .clashSub [1, 2, 4, 5, 6, 11], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 1, 2, 4, 9], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 11], .br [false, false], .clashSub [0, 1, 2, 9], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 3, 11], .clashSub [0, 1, 2, 4, 11], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 13], .br [false, false], .br [false, true], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 4, 7, 8], .clashSub [1, 2, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [1, 2, 3, 6, 7], .clashSub [1, 2, 3, 5, 6], .br [false, true], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [1, 2, 4, 5, 6, 11, 12], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [0, 1, 2, 3, 9, 11], .clashSub [1, 2, 3, 8, 9], .clashSub [1, 2, 3, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f y x) (f (f x (f z y)) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_open_all_O1587

/-!
## open_all:O1507
Law as stored: x = y*(x*(((z*x)*(y*y))*(z*y)))
Program (stored text, orientation law): S(z,x,h1) & S(z,y,h2) => C(y,<x,<<h1,<y,y>>,h2>>,x)
Provenance: runs8/clause/open_probe.jsonl:31 (id open_all:O1507, kind symbolic:mask)
-/
namespace Cert_open_all_O1507

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.node (.var 3) (.node (.var 1) (.var 1))) (.var 4))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 2) (.var 0)) (.node (.var 1) (.var 1))) (.node (.var 2) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.free (.opq (.var 2) (.var 0)) (.free (.var 1) (.var 1))) (.opq (.var 2) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [1, 2, 4, 5, 6, 7, 9], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 2 [false], .clashSub [0, 2, 5, 6, 9, 10, 11], .clashSub [1, 2, 4, 7, 8, 11, 12, 13], .clashSub [0, 1], .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 2 [false], .clashSub [0, 2, 5, 6, 9, 10, 11], .clashSub [1, 2, 4, 7, 8, 11, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f (f z x) (f y y)) (f z y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_open_all_O1507

/-!
## open_all:O1083
Law as stored: x = (y*y)*((x*((y*z)*x))*(y*(x*y)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,x,h2) & S(x,y,h3) => C(<y,y>,<<x,h2>,<y,h3>>,x)
Provenance: runs8/clause/open_probe.jsonl:37 (id open_all:O1083, kind symbolic:mask)
-/
namespace Cert_open_all_O1083

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.var 4)) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.var 0))) (.node (.var 1) (.node (.var 0) (.var 1)))))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 1) (.var 2)) (.var 0))) (.free (.var 1) (.opq (.var 0) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 0)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 6, 7], .clashSub [0, 1, 2, 4], .br [false, true], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 4, 5, 7], .clashSub [1, 2, 5, 6, 7], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .br [false, false], .split 2 [false], .clashSub [0, 2, 3, 7], .clashSub [1, 2, 4, 5, 9], .clashSub [0, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 6, 7], .clashSub [0, 1, 2, 4], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 9], .clashSub [1, 2, 4, 5, 11], .clashSub [0, 4, 5, 7], .split 2 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 11], .split 1 [false], .clashSub [0, 1, 7, 12], .clashSub [1, 2, 3, 9, 14], .clashSub [1, 2, 3, 6, 12], .clashSub [0, 1, 5, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f (f y z) x)) (f y (f x y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_open_all_O1083

#print axioms Cert_open_all_O0798.model
#print axioms Cert_open_all_O0035.model
#print axioms Cert_open_all_O0007.model
#print axioms Cert_open_all_O1557.model
#print axioms Cert_open_all_O0896.model
#print axioms Cert_open_all_O1306.model
#print axioms Cert_open_all_O1587.model
#print axioms Cert_open_all_O1507.model
#print axioms Cert_open_all_O1083.model

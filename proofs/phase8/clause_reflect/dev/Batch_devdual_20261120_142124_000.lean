import ClauseReflect
open ClauseReflect

/-!
# devdual batch Batch_devdual_20261120_142124_000
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dual_dev0000
Law as stored: x = ((((y*((y*z)*y))*z)*x)*x)*z
Program (stored text, orientation dual): S(y,z,h1) & S(<z,h1>,z,h2) => C(y,<x,<x,<y,h2>>>,x)
Provenance: runs8/clause/rows_clause.json[0] (mirrored entry) (id dual_dev0000, kind archive-dual-test)
-/
namespace Cert_dual_dev0000

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.node (.var 2) (.var 3)), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.node (.var 1) (.var 2))) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.opq (.free (.var 2) (.opq (.var 1) (.var 2))) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 2) (.node (.var 1) (.var 2))) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .br [false, true], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clash, .clashSub [1, 2, 3], .clashSub [0, 1, 2, 4], .br [false, true], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f (f y z) y)) z) x) x) z :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, z, y].getD i x)⟩

end Cert_dual_dev0000

/-!
## dual_dev0001
Law as stored: x = (y*((z*(z*x))*y))*((x*x)*y)
Program (stored text, orientation dual): S(x,z,h1) & S(y,<h1,z>,h2) => C(<y,<x,x>>,<h2,y>,x)
Provenance: runs8/clause/rows_clause.json[1] (mirrored entry) (id dual_dev0001, kind archive-dual-test)
-/
namespace Cert_dual_dev0001

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.node (.var 3) (.var 2)), (.var 4))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 4) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 2))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.free (.opq (.var 0) (.var 2)) (.var 2))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 2)))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .br [false, false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 0 [false], .split 1 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 7, 10], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 10], .clashSub [0, 2, 4, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10], .clashSub [0, 2, 3, 9, 12], .clashSub [0, 1, 3, 4, 7, 8, 9, 11], .split 1 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 10], .clashSub [0, 2, 3, 9, 12], .split 1 [false], .clashSub [0, 1, 2, 4, 8, 9, 10, 12], .clashSub [0, 2, 4, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9, 10, 12], .clashSub [0, 2, 3, 11, 14], .clashSub [0, 1, 3, 4, 9, 10, 11, 13], .br [false, true], .clashSub [0, 1, 2], .split 0 [true], .split 0 [true], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 6, 7, 8, 10], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 9, 10, 11, 13], .clashSub [0, 2, 4, 6], .clashSub [0, 3, 4, 7, 8, 9], .split 1 [false], .split 0 [false], .split 1 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19], .clashSub [0, 2, 3, 4, 5, 6, 8, 11, 12, 15], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 11, 12, 15], .clashSub [0, 2, 3, 4, 6, 7, 8, 10, 13, 14, 17], .clashSub [0, 2, 4, 6], .split 0 [false], .split 1 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 3, 10, 11, 12, 14], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 13, 14, 15, 17], .clashSub [0, 2, 4, 6], .clashSub [0, 3, 4, 5, 7, 8, 11, 12, 13], .split 0 [false], .split 0 [true], .clashSub [0, 1, 5, 12, 13, 14, 16], .split 1 [false], .clashSub [0, 1, 2, 4, 8, 15, 16, 17, 19], .clashSub [0, 2, 4, 6], .split 0 [false], .clashSub [0, 1, 2, 7, 14, 15, 16, 18], .clashSub [0, 1, 3, 4, 9, 16, 17, 18, 20], .split 1 [false], .split 1 [true], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 8, 12, 13, 14, 16], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 18, 20], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 18, 19, 20, 22], .clashSub [0, 2, 4, 11], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 15, 16, 19], .clashSub [0, 2, 3, 4, 5, 7, 8, 17, 18, 21], .clashSub [0, 2, 4, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10, 14, 15, 16, 18], .clashSub [0, 2, 3, 4, 7, 8, 9, 12, 16, 17, 18, 20], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 12, 16, 17, 18, 20], .clashSub [0, 2, 3, 5, 6, 9, 10, 11, 14, 18, 19, 20, 22], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 12, 13, 14, 16], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 15, 16, 17, 19], .clashSub [0, 2, 4, 6], .clashSub [0, 3, 4, 5, 6, 9, 10, 13, 14, 15], .split 0 [true], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 10, 14, 15, 16, 18], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 18, 19, 22], .clashSub [0, 2, 3, 4, 5, 7, 8, 20, 21, 24], .clashSub [0, 3, 5, 7, 8, 10, 15, 19, 20, 23], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 13, 17, 18, 19, 21], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 10, 15, 19, 20, 21, 23], .clashSub [0, 2, 3, 6, 7, 8, 9, 14, 18, 19, 20, 22], .split 1 [false], .split 1 [true], .split 0 [true], .clashSub [0, 1, 2, 14, 15, 16, 18], .split 1 [false], .clashSub [0, 2, 6, 7, 9, 10, 13, 14], .clashSub [0, 3, 6, 7, 19, 20, 23], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 17, 18, 19, 21], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 8, 20, 21, 24], .clashSub [0, 2, 3, 6, 7, 8, 10, 22, 23, 26], .clashSub [0, 2, 4, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 16, 17, 18, 20], .clashSub [0, 1, 3, 4, 5, 18, 19, 20, 22], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 9, 14, 18, 19, 20, 22], .clashSub [0, 2, 3, 4, 5, 6, 9, 11, 16, 20, 21, 22, 24]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f z (f z x)) y)) (f (f x x) y) :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dual_dev0001

/-!
## dual_dev0003
Law as stored: x = y*(x*(x*(y*((z*w)*(w*y)))))
Program (stored text, orientation dual): S(y,z,h1) & S(z,w,h2) & S(h1,h2,h3) => C(<<<h3,y>,x>,x>,y,x)
Provenance: runs8/clause/rows_clause.json[3] (mirrored entry) (id dual_dev0003, kind archive-dual-test)
-/
namespace Cert_dual_dev0003

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 2), (.var 3), (.var 5)), ((.var 4), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 6) (.var 1)) (.var 0)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 3))) (.var 1)) (.var 0)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 2)) (.opq (.var 2) (.var 3))) (.var 1)) (.var 0)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 3)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 2, 3, 4], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 10], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 10], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 2, 3, 4, 7], .clashSub [0, 1, 2, 3, 4, 5, 8], .br [false, false], .clashSub [0, 2, 3, 4, 6], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 9], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 10, 12], .clashSub [0, 2, 3, 4, 6, 7, 9, 10, 12, 14], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 11], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 13], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 10], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 12], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 12], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 14], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 2, 3, 4, 9], .clashSub [0, 1, 2, 3, 4, 5, 10], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [0, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 3, 4, 5, 8, 9], .br [false, false], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 2, 3, 4, 5, 8, 9], .clashSub [0, 1, 2, 3, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [0, 1, 2, 3, 4, 5, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f x (f y (f (f z w) (f w y))))) :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, w, z].getD i x)⟩

end Cert_dual_dev0003

/-!
## dual_dev0004
Law as stored: x = y*((z*x)*(x*(y*(z*(z*y)))))
Program (stored text, orientation dual): S(y,z,h1) & S(h1,z,h2) & S(x,z,h3) => C(<<<h2,y>,x>,h3>,y,x)
Provenance: runs8/clause/rows_clause.json[4] (mirrored entry) (id dual_dev0004, kind archive-dual-test)
-/
namespace Cert_dual_dev0004

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 0), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 0)) (.var 5)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.var 1)) (.var 0)) (.node (.var 0) (.var 2))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 2)) (.var 2)) (.var 1)) (.var 0)) (.opq (.var 0) (.var 2)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8, 9], .split 0 [true], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 11, 12], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 12, 13, 14], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9], .clashSub [0, 2, 3, 4, 6, 7, 9, 10, 11], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 11], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 12, 13], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13], .clashSub [0, 2, 3, 4, 9, 10, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 4, 9, 10, 11, 12], .clashSub [0, 2, 3, 5, 6, 11, 12, 13, 14], .clashSub [0, 1, 2, 3, 5], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 9], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 11], .clashSub [0, 1, 3, 4, 6, 7, 8, 10], .clashSub [0, 2, 3, 5, 6, 7, 9], .br [false, false], .split 2 [true], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9], .split 2 [false], .split 6 [false], .clashSub [0, 5, 6, 7, 8, 9, 10, 11, 13], .clashSub [0, 2, 3, 4, 7, 10, 11, 13, 14, 15], .clashSub [0, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9, 11], .clashSub [0, 2, 3, 6, 7, 8, 9, 11, 12, 13], .br [false, false], .clashSub [0, 1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6, 8, 9], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14], .clashSub [0, 2, 3, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 8, 9, 10, 11, 12, 13, 14], .clashSub [0, 2, 3, 4, 6, 7, 10, 11, 12, 13, 14, 15, 16], .clashSub [0, 1, 3, 4, 6, 11, 12, 13, 15, 16], .clashSub [0, 1, 2, 3, 5, 6], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 9, 10], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], .split 2 [false], .clashSub [0, 1, 4, 5, 6, 7, 9, 10, 11, 12], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f z x) (f x (f y (f z (f z y))))) :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dual_dev0004

/-!
## dual_dev0005
Law as stored: x = (y*(x*x))*((y*(z*(w*x)))*y)
Program (stored text, orientation dual): S(x,z,h1) & S(h1,w,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[5] (mirrored entry) (id dual_dev0005, kind archive-dual-test)
-/
namespace Cert_dual_dev0005

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.node (.var 1) (.var 6)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 2)) (.var 3)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.opq (.var 0) (.var 2)) (.var 3)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 3)))), (.var (.opq (.node (.node (.node (.var 0) (.var 2)) (.var 3)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f y (f z (f w x))) y) :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, w, z].getD i x)⟩

end Cert_dual_dev0005

/-!
## dual_dev0007
Law as stored: x = y*((x*((y*z)*((z*x)*z)))*y)
Program (stored text, orientation dual): S(x,z,h1) & S(z,h1,h2) & S(z,y,h3) => C(<y,<<h2,h3>,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[7] (mirrored entry) (id dual_dev0007, kind archive-dual-test)
-/
namespace Cert_dual_dev0007

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 2), (.var 1), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 4) (.var 5)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.node (.var 2) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 2) (.opq (.var 0) (.var 2))) (.opq (.var 2) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 6, 7], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 6, 7, 8], .clashSub [0, 1, 2, 5, 6, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5, 8, 9], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 6, 7, 10, 11], .clashSub [0, 1, 2, 5, 6, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y z) (f (f z x) z))) y) :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dual_dev0007

/-!
## dual_dev0008
Law as stored: x = y*(x*(x*(y*((z*(y*z))*z))))
Program (stored text, orientation dual): S(y,z,h1) & S(<y,<h1,y>>,z,h2) => C(<<h2,x>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[8] (mirrored entry) (id dual_dev0008, kind archive-dual-test)
-/
namespace Cert_dual_dev0008

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.node (.var 1) (.node (.var 3) (.var 1))), (.var 2), (.var 4))], head := ((.node (.node (.var 4) (.var 0)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))) (.var 2)) (.var 0)) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.opq (.free (.var 1) (.free (.opq (.var 1) (.var 2)) (.var 1))) (.var 2)) (.var 0)) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))) (.var 2))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [0], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0], .br [false, true], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clash, .clashSub [0], .clashSub [1, 3, 4], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0], .br [false, true], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 8], .clashSub [0], .clashSub [1, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f (f z (f y z)) z)))) :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, z, y].getD i x)⟩

end Cert_dual_dev0008

/-!
## dual_dev0009
Law as stored: x = y*((x*(((y*x)*y)*(z*z)))*y)
Program (stored text, orientation dual): S(x,y,h1) & S(y,h1,h2) & S(<z,z>,h2,h3) => C(<y,<h3,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[9] (mirrored entry) (id dual_dev0009, kind archive-dual-test)
-/
namespace Cert_dual_dev0009

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.node (.var 2) (.var 2)), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 2)) (.node (.var 1) (.node (.var 0) (.var 1)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.free (.var 2) (.var 2)) (.opq (.var 1) (.opq (.var 0) (.var 1)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.node (.var 2) (.var 2)) (.node (.var 1) (.node (.var 0) (.var 1))))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7, 8, 9], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 10, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 8], .clashSub [0, 1, 2, 3, 4, 6, 10], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 8], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 6, 7], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 10], .clashSub [0, 1, 2, 3, 4, 6, 12], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 10], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 10, 11], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 7, 10, 11], .clashSub [0, 1, 2, 8, 9], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 12], .clashSub [0, 1, 2, 3, 4, 6, 14], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f (f y x) y) (f z z))) y) :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dual_dev0009

/-!
## dual_dev0010
Law as stored: x = (((((y*x)*y)*z)*(y*x))*x)*z
Program (stored text, orientation dual): S(x,z,h1) & S(x,z,h2) => C(y,<x,<h1,<y,<z,h2>>>>,x)
Provenance: runs8/clause/rows_clause.json[10] (mirrored entry) (id dual_dev0010, kind archive-dual-test)
-/
namespace Cert_dual_dev0010

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 3) (.node (.var 1) (.node (.var 2) (.var 4))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 2)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 0) (.var 2)) (.free (.var 1) (.free (.var 2) (.opq (.var 0) (.var 2))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 4, 5, 7], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .clashSub [0, 1, 5, 7], .split 0 [false], .clashSub [0, 2, 3, 7, 9], .clashSub [0, 1, 4, 5, 9, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) y) z) (f y x)) x) z :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, z, y].getD i x)⟩

end Cert_dual_dev0010

/-!
## dual_dev0012
Law as stored: x = (y*(x*x))*((y*(x*(x*z)))*y)
Program (stored text, orientation dual): S(z,x,h1) & S(h1,x,h2) => C(<y,<h2,y>>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[12] (mirrored entry) (id dual_dev0012, kind archive-dual-test)
-/
namespace Cert_dual_dev0012

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.node (.var 1) (.node (.var 4) (.var 1))), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 0)) (.var 0)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.opq (.var 2) (.var 0)) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 2], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .br [false, true], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 4, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 9], .clashSub [0, 1, 2, 4, 5, 6, 8, 11], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1], .clashSub [0, 2], .split 1 [true], .clashSub [0, 2, 3, 4, 6], .split 2 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 7, 8, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f x (f x z))) y) :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dual_dev0012

/-!
## dual_dev0013
Law as stored: x = (y*(((z*y)*w)*y))*((x*x)*y)
Program (stored text, orientation dual): S(y,w,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[13] (mirrored entry) (id dual_dev0013, kind archive-dual-test)
-/
namespace Cert_dual_dev0013

def P : Program := [{ prem := [((.var 1), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 6) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 3)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 2) (.opq (.var 1) (.var 3)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 3)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 3))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 3))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f (f z y) w) y)) (f (f x x) y) :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, w, z].getD i x)⟩

end Cert_dual_dev0013

/-!
## dual_dev0014
Law as stored: x = (y*(x*x))*((y*(x*(z*x)))*y)
Program (stored text, orientation dual): S(x,z,h1) & S(<x,x>,y,h2) => C(<y,<<h1,x>,y>>,h2,x)
Provenance: runs8/clause/rows_clause.json[14] (mirrored entry) (id dual_dev0014, kind archive-dual-test)
-/
namespace Cert_dual_dev0014

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.node (.var 0) (.var 0)), (.var 1), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 0)) (.var 1))), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 2)) (.var 0)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 0) (.var 2)) (.var 0)) (.var 1)))
def m1 : MTm := (.opq (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [0], .clashSub [0, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0], .br [false, true], .clashSub [1, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0], .br [false, true], .clashSub [1, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f x (f z x))) y) :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dual_dev0014

/-!
## dual_dev0015
Law as stored: x = (y*(((x*z)*w)*y))*((x*x)*y)
Program (stored text, orientation dual): S(w,x,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[15] (mirrored entry) (id dual_dev0015, kind archive-dual-test)
-/
namespace Cert_dual_dev0015

def P : Program := [{ prem := [((.var 3), (.var 0), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 6) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 0)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 2) (.opq (.var 3) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 0))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f (f x z) w) y)) (f (f x x) y) :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, w, z].getD i x)⟩

end Cert_dual_dev0015

/-!
## dual_dev0016
Law as stored: x = (((y*y)*y)*x)*(y*(z*(x*w)))
Program (stored text, orientation dual): S(y,x,h1) & S(h1,z,h2) & S(h2,w,h3) => C(h3,<x,<w,<w,w>>>,x)
Provenance: runs8/clause/rows_clause.json[16] (mirrored entry) (id dual_dev0016, kind archive-dual-test)
-/
namespace Cert_dual_dev0016

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 4)), ((.var 4), (.var 2), (.var 5)), ((.var 5), (.var 3), (.var 6))], head := ((.var 6), (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 3)) (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))))
def m0 : MTm := (.opq (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.var 3))
def m1 : MTm := (.free (.var 0) (.free (.var 3) (.free (.var 3) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2)))), (.var (.opq (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 3))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) y) x) (f y (f z (f x w))) :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, w, z, y].getD i x)⟩

end Cert_dual_dev0016

/-!
## dual_dev0017
Law as stored: x = y*((x*(y*((x*z)*(y*z))))*y)
Program (stored text, orientation dual): S(z,y,h1) & S(z,x,h2) & S(<h1,h2>,y,h3) => C(<y,<h3,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[17] (mirrored entry) (id dual_dev0017, kind archive-dual-test)
-/
namespace Cert_dual_dev0017

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.node (.var 3) (.var 4)), (.var 1), (.var 5))], head := ((.node (.var 1) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 2) (.var 1)) (.node (.var 2) (.var 0))) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.free (.opq (.var 2) (.var 1)) (.opq (.var 2) (.var 0))) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.node (.var 2) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 3, 5], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .split 5 [false], .clashSub [0, 5, 7, 8, 9, 10], .split 3 [false], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 4, 6, 7, 8, 9, 11, 13, 14, 16, 17], .clashSub [0, 2, 3, 5, 6, 7, 8, 13, 15, 16, 17, 18], .clashSub [0, 1, 2, 3, 5, 6], .br [false, true], .split 2 [true], .clashSub [0, 1, 2, 3, 6, 7, 9, 10], .split 3 [false], .clashSub [0, 1, 2], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16, 19, 20, 22, 23], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13], .clashSub [0, 1, 3, 4, 9, 10, 11, 14, 15, 17, 18], .clashSub [0, 1, 2, 6, 7, 9, 10], .split 2 [true], .clashSub [0, 2, 4, 5, 6, 8, 9], .split 3 [false], .clashSub [0, 1, 2], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 4, 6, 7, 8, 10, 11, 12, 15, 17, 18, 19, 21, 22], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13], .clashSub [0, 1, 3, 4, 10, 12, 13, 14, 16, 17]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y (f (f x z) (f y z)))) y) :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dual_dev0017

/-!
## dual_dev0018
Law as stored: x = ((y*z)*z)*(x*(z*(z*(w*z))))
Program (stored text, orientation dual): S(y,z,h1) & S(y,w,h2) & S(y,h2,h3) => C(<<<h1,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[18] (mirrored entry) (id dual_dev0018, kind archive-dual-test)
-/
namespace Cert_dual_dev0018

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 1)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 3))))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.var 1) (.var 3)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 3)))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .split 2 [false], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 6], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5], .br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, false]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y z) z) (f x (f z (f z (f w z)))) :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, z, w, y].getD i x)⟩

end Cert_dual_dev0018

/-!
## dual_dev0019
Law as stored: x = (((((y*x)*y)*z)*x)*(z*x))*z
Program (stored text, orientation dual): S(x,y,h1) & S(x,z,h2) => C(y,<h1,<x,<y,<z,h2>>>>,x)
Provenance: runs8/clause/rows_clause.json[19] (mirrored entry) (id dual_dev0019, kind archive-dual-test)
-/
namespace Cert_dual_dev0019

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.var 4))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 2)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.var 0) (.free (.var 1) (.free (.var 2) (.opq (.var 0) (.var 2))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 3, 4, 5, 6, 9], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 1, 4, 5, 6, 7, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 11], .br [false, false], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9, 10], .split 0 [false], .clashSub [0, 2, 3, 4, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 9, 11], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [1, 2, 3, 4, 5, 11, 12], .split 0 [false], .clashSub [0, 2, 3, 4, 10, 11], .clashSub [0, 1, 4, 5, 6, 7, 9, 10, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) y) z) x) (f z x)) z :=
  ⟨Tree, (fun a b => op P b a), ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, z, y].getD i x)⟩

end Cert_dual_dev0019

#print axioms Cert_dual_dev0000.model
#print axioms Cert_dual_dev0001.model
#print axioms Cert_dual_dev0003.model
#print axioms Cert_dual_dev0004.model
#print axioms Cert_dual_dev0005.model
#print axioms Cert_dual_dev0007.model
#print axioms Cert_dual_dev0008.model
#print axioms Cert_dual_dev0009.model
#print axioms Cert_dual_dev0010.model
#print axioms Cert_dual_dev0012.model
#print axioms Cert_dual_dev0013.model
#print axioms Cert_dual_dev0014.model
#print axioms Cert_dual_dev0015.model
#print axioms Cert_dual_dev0016.model
#print axioms Cert_dual_dev0017.model
#print axioms Cert_dual_dev0018.model
#print axioms Cert_dual_dev0019.model

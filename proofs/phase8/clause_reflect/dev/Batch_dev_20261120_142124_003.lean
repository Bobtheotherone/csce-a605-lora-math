import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142124_003
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0060
Law as stored: x = (y*(x*x))*((y*(x*(x*z)))*y)
Program (stored text, orientation law): S(x,x,h1) & S(x,z,h2) => C(<y,h1>,<<y,<x,h2>>,y>,x)
Provenance: runs8/clause/rows_clause.json[60] (id dev0060, kind archive)
-/
namespace Cert_dev0060

def P : Program := [{ prem := [((.var 0), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.var 1) (.var 3)), (.node (.node (.var 1) (.node (.var 0) (.var 4))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 0) (.node (.var 0) (.var 2)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 0) (.var 0)))
def m1 : MTm := (.free (.free (.var 1) (.free (.var 0) (.opq (.var 0) (.var 2)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, true], .clashSub [1, 2], .br [false, false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .clashSub [0, 1, 2], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1], .split 2 [false], .split 1 [true], .clashSub [0, 1, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 9], .clashSub [0, 1], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f x (f x z))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0060

/-!
## dev0061
Law as stored: x = (y*(((x*y)*z)*y))*((x*x)*y)
Program (stored text, orientation law): S(x,y,h1) & S(h1,z,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[61] (id dev0061, kind archive)
-/
namespace Cert_dev0061

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 5)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.var 2)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.opq (.var 0) (.var 1)) (.var 2)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 2)))), (.var (.opq (.node (.node (.node (.var 0) (.var 1)) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 9, 10], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f x y) z) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0061

/-!
## dev0063
Law as stored: x = (y*(x*x))*((y*(z*y))*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<y,<x,x>>,<h2,y>,x)
Provenance: runs8/clause/rows_clause.json[63] (id dev0063, kind archive)
-/
namespace Cert_dev0063

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 4) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 2) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f z y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0063

/-!
## dev0064
Law as stored: x = (y*z)*(x*(x*(z*(y*(x*y)))))
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(h1,<x,<x,<z,<y,h2>>>>,x)
Provenance: runs8/clause/rows_clause.json[64] (id dev0064, kind archive)
-/
namespace Cert_dev0064

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.var 3), (.node (.var 0) (.node (.var 0) (.node (.var 2) (.node (.var 1) (.var 4))))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.var 0) (.node (.var 2) (.node (.var 1) (.node (.var 0) (.var 1)))))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 2) (.free (.var 1) (.opq (.var 0) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [true], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [1, 2, 3, 4, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 5, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 5], .split 1 [true], .clashSub [0, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 10], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 12], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10, 11], .split 0 [true], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 14], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 5, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 5], .split 4 [false], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [1, 2, 4, 5, 6, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 11], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 11], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f x (f z (f y (f x y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0064

/-!
## dev0066
Law as stored: x = ((((y*y)*z)*((x*z)*x))*x)*z
Program (stored text, orientation law): S(x,z,h1) & S(h1,x,h2) => C(<<<<y,y>,z>,h2>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[66] (id dev0066, kind archive)
-/
namespace Cert_dev0066

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 4)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.opq (.opq (.var 0) (.var 2)) (.var 0))) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 0))))]
def I : List Ins := [.clash, .split 1 [false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 5, 6, 8], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 2, 4, 5, 6, 7], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 2, 3], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 10, 11], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .split 0 [false], .split 0 [false], .clashSub [0, 2, 4, 5, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 9, 10, 11], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) z) (f (f x z) x)) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0066

/-!
## dev0068
Law as stored: x = (y*((((z*y)*(z*x))*y)*x))*y
Program (stored text, orientation law): S(z,y,h1) & S(z,x,h2) & S(h1,h2,h3) => C(<y,<<h3,y>,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[68] (id dev0068, kind archive)
-/
namespace Cert_dev0068

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 5) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 2) (.var 1)) (.node (.var 2) (.var 0))) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.opq (.var 2) (.var 1)) (.opq (.var 2) (.var 0))) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.node (.var 2) (.var 0)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 2, 3, 4, 6], .clashSub [0, 2, 3, 7], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 6], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .br [false, true], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 5, 6, 8, 9], .clashSub [0, 1, 2, 6, 7, 9, 10], .clashSub [1, 2, 3, 4, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f z y) (f z x)) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0068

/-!
## dev0070
Law as stored: x = ((y*(y*z))*y)*(x*(y*(y*y)))
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) & S(h2,y,h3) => C(h3,<x,<y,<y,y>>>,x)
Provenance: runs8/clause/rows_clause.json[70] (id dev0070, kind archive)
-/
namespace Cert_dev0070

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 5), (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.opq (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 1))
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 1))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y z)) y) (f x (f y (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0070

/-!
## dev0071
Law as stored: x = ((y*z)*z)*(x*(z*(z*(w*z))))
Program (stored text, orientation law): S(y,z,h1) & S(h1,z,h2) & S(w,z,h3) => C(h2,<x,<z,<z,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[71] (id dev0071, kind archive)
-/
namespace Cert_dev0071

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 2), (.var 5)), ((.var 3), (.var 2), (.var 6))], head := ((.var 5), (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 6)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.node (.var 3) (.var 2))))))
def m0 : MTm := (.opq (.opq (.var 1) (.var 2)) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.var 2) (.opq (.var 3) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2)))), (.var (.opq (.node (.var 3) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y z) z) (f x (f z (f z (f w z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0071

/-!
## dev0073
Law as stored: x = (((y*z)*y)*w)*(x*(w*(w*w)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) & S(h2,w,h3) => C(h3,<x,<w,<w,w>>>,x)
Provenance: runs8/clause/rows_clause.json[73] (id dev0073, kind archive)
-/
namespace Cert_dev0073

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 1), (.var 5)), ((.var 5), (.var 3), (.var 6))], head := ((.var 6), (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 3)) (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))))
def m0 : MTm := (.opq (.opq (.opq (.var 1) (.var 2)) (.var 1)) (.var 3))
def m1 : MTm := (.free (.var 0) (.free (.var 3) (.free (.var 3) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 3))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y z) y) w) (f x (f w (f w w))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0073

/-!
## dev0074
Law as stored: x = y*(x*((x*(y*x))*(y*(z*z))))
Program (stored text, orientation law): S(y,x,h1) => C(y,<x,<<x,h1>,<y,<z,z>>>>,x)
Provenance: runs8/clause/rows_clause.json[74] (id dev0074, kind archive)
-/
namespace Cert_dev0074

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.var 1), (.node (.var 0) (.node (.node (.var 0) (.var 3)) (.node (.var 1) (.node (.var 2) (.var 2))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 1) (.node (.var 2) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.free (.var 1) (.free (.var 2) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [1, 2], .clash, .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f x (f y x)) (f y (f z z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0074

/-!
## dev0075
Law as stored: x = ((((y*y)*z)*(z*(y*x)))*x)*z
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) => C(<<<<y,y>,z>,h2>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[75] (id dev0075, kind archive)
-/
namespace Cert_dev0075

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.var 4)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 2) (.node (.var 1) (.var 0)))) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.free (.var 1) (.var 1)) (.var 2)) (.opq (.var 2) (.opq (.var 1) (.var 0)))) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.clash, .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 1, 3, 5], .br [false, false], .br [false, false], .clash, .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 3, 4, 6, 9, 10], .clashSub [0, 1, 3, 5, 6, 7, 8, 9], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9], .clashSub [0, 2, 4, 10, 11], .clashSub [0, 1, 3, 6, 7, 8, 9, 10], .split 1 [false], .clashSub [0, 1, 3, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 5, 7, 8, 9, 10, 11], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 5, 6, 7, 8], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 10, 11], .clashSub [0, 2, 3, 4, 12, 13], .clashSub [0, 2, 3, 11, 12], .clashSub [0, 1, 2, 7, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) z) (f z (f y x))) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0075

/-!
## dev0076
Law as stored: x = (y*(z*y))*((z*(x*(y*x)))*z)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) => C(<y,h1>,<<z,<x,h2>>,z>,x)
Provenance: runs8/clause/rows_clause.json[76] (id dev0076, kind archive)
-/
namespace Cert_dev0076

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.var 1) (.var 3)), (.node (.node (.var 2) (.node (.var 0) (.var 4))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.var 2) (.node (.var 0) (.node (.var 1) (.var 0)))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.free (.var 2) (.free (.var 0) (.opq (.var 1) (.var 0)))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .split 0 [true], .clash, .split 0 [false], .clash, .split 0 [true], .clashSub [0, 4, 5, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 7, 8, 10, 11, 12], .clashSub [1, 2, 3, 9, 10, 12, 13, 14], .br [false, false], .split 0 [true], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 0 [true], .clashSub [0, 4, 5, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 7, 8, 10, 11, 12], .clashSub [1, 2, 3, 9, 10, 12, 13, 14], .clashSub [1, 2, 3], .split 1 [true], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [1, 2, 3, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 5], .clashSub [1, 2, 3, 7], .clashSub [1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .split 0 [false], .clashSub [0, 4, 5, 6], .clashSub [1, 4, 5, 6, 7, 8, 9, 10, 12], .split 0 [false], .clashSub [0, 1, 5], .clashSub [1, 2, 3, 7], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 4, 5, 6, 10], .clashSub [1, 2, 4, 6, 7, 8, 12], .clashSub [1, 2, 3], .split 2 [false], .clashSub [0, 2, 8], .clashSub [1, 2, 4, 10], .split 0 [false], .clashSub [0, 2, 7], .clashSub [1, 2, 4, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z y)) (f (f z (f x (f y x))) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0076

/-!
## dev0077
Law as stored: x = ((((y*(z*(z*y)))*z)*x)*x)*z
Program (stored text, orientation law): S(z,y,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<<<h3,z>,x>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[77] (id dev0077, kind archive)
-/
namespace Cert_dev0077

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 2)) (.var 0)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 2) (.node (.var 2) (.var 1)))) (.var 2)) (.var 0)) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 2) (.opq (.var 2) (.var 1)))) (.var 2)) (.var 0)) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 5, 6], .br [false, true], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3, 4, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f z (f z y))) z) x) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0077

/-!
## dev0078
Law as stored: x = (y*((x*x)*y))*((y*(y*z))*z)
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<y,<<x,x>,y>>,<h2,z>,x)
Provenance: runs8/clause/rows_clause.json[78] (id dev0078, kind archive)
-/
namespace Cert_dev0078

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 1))), (.node (.var 4) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 1))) (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 0) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .clashSub [0, 2], .split 0 [true], .split 0 [true], .clashSub [0, 1, 3, 4, 5], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 2, 3, 4, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 2, 3, 4, 6, 7, 8], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 3, 5, 6], .split 3 [false], .split 2 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 7, 8, 9], .clashSub [0, 2, 6, 7, 8], .br [false, false], .clashSub [0, 2, 3, 4], .split 0 [false], .split 0 [false], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15], .split 1 [false], .split 0 [false], .clashSub [0, 1, 6, 8, 9, 10, 11, 12], .clashSub [0, 2, 3, 4, 8, 10, 11, 12, 13, 14], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15], .clashSub [0, 2, 3, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 6, 8, 9, 10, 11, 12], .clashSub [0, 2, 3, 5, 8, 10, 11, 12, 13, 14], .split 2 [false], .clashSub [0, 1, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15], .clashSub [0, 2, 3, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17], .split 1 [false], .split 0 [false], .clashSub [0, 1, 8, 10, 11, 12, 13, 14], .clashSub [0, 2, 3, 7, 10, 12, 13, 14, 15, 16], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 10, 11, 12, 13, 14, 15, 16, 17], .clashSub [0, 2, 3, 5, 6, 8, 12, 13, 14, 15, 16, 17, 18, 19]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x x) y)) (f (f y (f y z)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0078

/-!
## dev0079
Law as stored: x = (y*(x*x))*((y*((x*y)*z))*y)
Program (stored text, orientation law): S(x,y,h1) & S(h1,z,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[79] (id dev0079, kind archive)
-/
namespace Cert_dev0079

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 2))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.opq (.var 0) (.var 1)) (.var 2))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 2)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f (f x y) z)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0079

#print axioms Cert_dev0060.model
#print axioms Cert_dev0061.model
#print axioms Cert_dev0063.model
#print axioms Cert_dev0064.model
#print axioms Cert_dev0066.model
#print axioms Cert_dev0068.model
#print axioms Cert_dev0070.model
#print axioms Cert_dev0071.model
#print axioms Cert_dev0073.model
#print axioms Cert_dev0074.model
#print axioms Cert_dev0075.model
#print axioms Cert_dev0076.model
#print axioms Cert_dev0077.model
#print axioms Cert_dev0078.model
#print axioms Cert_dev0079.model

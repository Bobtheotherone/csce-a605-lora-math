import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142417_007
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0140
Law as stored: x = y*(x*(x*(y*(((z*y)*y)*z))))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) & S(h2,z,h3) => C(y,<x,<x,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[140] (id dev0140, kind archive)
-/
namespace Cert_dev0140

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.opq (.opq (.opq (.var 2) (.var 1)) (.var 1)) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.var 1)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 5, 6], .br [false, true], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f (f (f z y) y) z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0140

/-!
## dev0141
Law as stored: x = (y*(z*y))*(((x*(y*x))*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(y,x,h2) => C(<y,h1>,<<<x,h2>,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[141] (id dev0141, kind archive)
-/
namespace Cert_dev0141

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.var 1) (.var 3)), (.node (.node (.node (.var 0) (.var 4)) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 2 [true], .clashSub [0, 1, 3, 8], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 11], .clashSub [1, 2, 3, 4, 6, 8, 13], .split 2 [false], .clashSub [0, 2, 5, 10], .clashSub [1, 2, 4, 7, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z y)) (f (f (f x (f y x)) x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0141

/-!
## dev0142
Law as stored: x = y*((x*((y*z)*((z*x)*z)))*y)
Program (stored text, orientation law): S(y,z,h1) & S(z,x,h2) & S(h2,z,h3) => C(y,<<x,<h1,h3>>,y>,x)
Provenance: runs8/clause/rows_clause.json[142] (id dev0142, kind archive)
-/
namespace Cert_dev0142

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 3) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.node (.node (.var 2) (.var 0)) (.var 2)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 1) (.var 2)) (.opq (.opq (.var 2) (.var 0)) (.var 2)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 3, 8], .clashSub [0, 1, 2, 4, 8], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [0, 1, 2, 3, 10], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6, 8], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 6, 7, 9, 10], .clashSub [0, 1, 2, 4, 8, 10], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [0, 1, 2, 8, 9, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y z) (f (f z x) z))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0142

/-!
## dev0143
Law as stored: x = (((((y*z)*y)*z)*x)*x)*(y*z)
Program (stored text, orientation law): S(y,z,h1) & S(y,z,h2) => C(<<<<h1,y>,z>,x>,x>,h2,x)
Provenance: runs8/clause/rows_clause.json[143] (id dev0143, kind archive)
-/
namespace Cert_dev0143

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.node (.node (.node (.var 3) (.var 1)) (.var 2)) (.var 0)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 2)) (.var 0)) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 2)) (.var 0)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6], .split 0 [true], .clashSub [0, 1, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8], .clashSub [0, 2, 3, 4, 6, 8, 9, 10], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .br [false, true], .clashSub [0, 1, 7], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4], .split 3 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6, 8, 9], .split 0 [true], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11, 12], .br [true, false], .clashSub [0, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y z) y) z) x) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0143

/-!
## dev0144
Law as stored: x = (((y*y)*y)*x)*((x*(x*y))*z)
Program (stored text, orientation law): S(y,y,h1) & S(x,y,h2) & S(<x,h2>,z,h3) => C(<<h1,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[144] (id dev0144, kind archive)
-/
namespace Cert_dev0144

def P : Program := [{ prem := [((.var 1), (.var 1), (.var 3)), ((.var 0), (.var 1), (.var 4)), ((.node (.var 0) (.var 4)), (.var 2), (.var 5))], head := ((.node (.node (.var 3) (.var 1)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 2)))
def m0 : MTm := (.free (.free (.opq (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.free (.var 0) (.opq (.var 0) (.var 1))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 2))))]
def I : List Ins := [.br [false, true], .split 2 [false], .clash, .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .br [false, false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 2, 3, 5, 6, 7, 8], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 5, 6, 7, 8, 9], .br [false, true], .split 0 [true], .split 2 [false], .clashSub [0, 1, 3, 5, 7], .clashSub [0, 2, 3, 5, 7, 9], .split 0 [false], .split 1 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 9, 11], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 11, 13], .split 0 [false], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 2, 3, 5, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [0, 2, 3, 7, 8], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [0, 2, 3, 5, 9, 10], .split 1 [true], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .split 4 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 6, 7], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 9, 10], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 12], .clashSub [0, 2, 3, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f (f x (f x y)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0144

/-!
## dev0145
Law as stored: x = (y*(z*y))*((x*x)*y)
Program (stored text, orientation law): S(z,y,h1) => C(<y,h1>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[145] (id dev0145, kind archive)
-/
namespace Cert_dev0145

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.node (.var 1) (.var 3)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.var 2) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0145

/-!
## dev0146
Law as stored: x = ((((y*((y*z)*y))*z)*x)*x)*z
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) & S(<y,h2>,z,h3) => C(<<h3,x>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[146] (id dev0146, kind archive)
-/
namespace Cert_dev0146

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.node (.var 1) (.var 4)), (.var 2), (.var 5))], head := ((.node (.node (.var 5) (.var 0)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))) (.var 2)) (.var 0)) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.opq (.free (.var 1) (.opq (.opq (.var 1) (.var 2)) (.var 1))) (.var 2)) (.var 0)) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1)))), (.var (.opq (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 5, 6], .br [false, true], .clashSub [0, 2, 3, 4, 5], .split 2 [false], .clash, .split 1 [false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 6, 7, 8, 9, 10, 11, 12, 13], .clashSub [0, 2, 3, 6, 8, 9, 11, 12, 13, 14], .clashSub [1, 3, 4], .split 2 [false], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 6, 8, 9, 10], .clashSub [0, 2, 3, 5, 6], .br [false, true], .split 2 [false], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 5, 6], .br [false, true], .split 5 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .split 4 [false], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 4, 6, 7, 9, 10, 11, 13, 14], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 10], .clashSub [0, 3], .split 0 [false], .clashSub [0, 1, 4, 5, 7, 8, 9, 10], .split 2 [false], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16], .split 1 [false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 6, 7, 9, 10, 13, 14, 15, 16, 17, 18, 21, 22], .clashSub [0, 2, 3, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7, 8, 9, 12], .clashSub [0, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 11, 14], .clashSub [0, 3, 5, 6, 8], .clashSub [1, 3, 4], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 4, 6, 8, 9, 10, 11], .clashSub [0, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f (f y z) y)) z) x) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0146

/-!
## dev0147
Law as stored: x = (y*z)*(x*(z*(z*z)))
Program (stored text, orientation law): S(y,z,h1) => C(h1,<x,<z,<z,z>>>,x)
Provenance: runs8/clause/rows_clause.json[147] (id dev0147, kind archive)
-/
namespace Cert_dev0147

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.var 3), (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.nobr, .split 0 [false], .clash, .clashSub [1, 2, 3, 4], .split 0 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f z (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0147

/-!
## dev0148
Law as stored: x = ((((y*((z*x)*y))*z)*x)*x)*z
Program (stored text, orientation law): S(z,x,h1) & S(h1,y,h2) & S(y,h2,h3) => C(<<<h3,z>,x>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[148] (id dev0148, kind archive)
-/
namespace Cert_dev0148

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.node (.node (.var 5) (.var 2)) (.var 0)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 1))) (.var 2)) (.var 0)) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.opq (.var 2) (.var 0)) (.var 1))) (.var 2)) (.var 0)) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 5], .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 2, 3, 4, 5, 7], .clashSub [0, 2, 3, 6, 8], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 2, 3, 4, 7, 8, 9], .clashSub [0, 2, 3, 8, 10], .br [false, false], .br [false, true], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 9, 10], .clashSub [0, 1, 2, 3, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 7, 8, 9, 10], .clashSub [0, 2, 3, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f (f z x) y)) z) x) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0148

/-!
## dev0149
Law as stored: x = (y*(x*((x*z)*x)))*((y*z)*y)
Program (stored text, orientation law): S(x,z,h1) & S(y,z,h2) => C(<y,<x,<h1,x>>>,<h2,y>,x)
Provenance: runs8/clause/rows_clause.json[149] (id dev0149, kind archive)
-/
namespace Cert_dev0149

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.var 0) (.node (.var 3) (.var 0)))), (.node (.var 4) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.var 0)))) (.node (.node (.var 1) (.var 2)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.var 0) (.var 2)) (.var 0))))
def m1 : MTm := (.free (.opq (.var 1) (.var 2)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x (f (f x z) x))) (f (f y z) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0149

/-!
## dev0150
Law as stored: x = (y*(((y*z)*y)*y))*((x*x)*y)
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) => C(<y,<h2,y>>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[150] (id dev0150, kind archive)
-/
namespace Cert_dev0150

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.node (.var 1) (.node (.var 4) (.var 1))), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [0, 2], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .clashSub [0, 1, 3, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [0, 4, 5, 6, 8, 10], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 1, 2], .clashSub [0, 1], .clashSub [0, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y z) y) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0150

/-!
## dev0151
Law as stored: x = (y*y)*((z*(x*((x*z)*z)))*z)
Program (stored text, orientation law): S(x,z,h1) & S(h1,z,h2) => C(<y,y>,<<z,<x,h2>>,z>,x)
Provenance: runs8/clause/rows_clause.json[151] (id dev0151, kind archive)
-/
namespace Cert_dev0151

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 2) (.node (.var 0) (.var 4))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.var 2)))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 2) (.free (.var 0) (.opq (.opq (.var 0) (.var 2)) (.var 2)))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 2, 3, 4], .clashSub [0, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 5, 7], .br [false, false], .clashSub [1, 2, 3, 5], .clashSub [0, 6], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [0, 8], .clashSub [0, 2, 3, 4, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f z (f x (f (f x z) z))) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0151

/-!
## dev0152
Law as stored: x = (y*(x*x))*((y*(y*(z*w)))*y)
Program (stored text, orientation law): S(z,w,h1) & S(y,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[152] (id dev0152, kind archive)
-/
namespace Cert_dev0152

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 6) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 3)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.opq (.var 2) (.var 3)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 3))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 2) (.var 3))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f y (f y (f z w))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0152

/-!
## dev0154
Law as stored: x = (y*((x*x)*(y*(z*y))))*(z*z)
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) => C(<y,<<x,x>,h2>>,<z,z>,x)
Provenance: runs8/clause/rows_clause.json[154] (id dev0154, kind archive)
-/
namespace Cert_dev0154

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 4))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.node (.var 1) (.node (.var 2) (.var 1))))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 0) (.var 0)) (.opq (.var 1) (.opq (.var 2) (.var 1)))))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .br [false, false], .br [false, false], .clashSub [1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 7], .clashSub [0, 2, 3, 9], .split 0 [false], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], .clashSub [0, 2, 3, 5, 9], .split 1 [true], .clashSub [0, 1, 3, 5, 9], .split 1 [false], .clashSub [0, 1, 5, 7, 8, 9, 10, 12, 15], .clashSub [0, 2, 3, 7, 9, 10, 11, 12, 14, 17], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 10, 11, 12], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14], .clashSub [0, 2, 3, 7, 11], .split 1 [true], .clashSub [0, 1, 3, 7, 11], .split 1 [false], .clashSub [0, 1, 8, 10, 14], .clashSub [0, 2, 3, 10, 12, 16], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .br [false, true], .split 1 [false], .clashSub [0, 1, 7], .clashSub [0, 2, 3, 9], .split 1 [false], .clashSub [0, 1, 7], .clashSub [0, 2, 3, 9], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 6], .clashSub [0, 2, 4, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x x) (f y (f z y)))) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0154

/-!
## dev0155
Law as stored: x = (y*((z*(x*y))*y))*((x*x)*y)
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[155] (id dev0155, kind archive)
-/
namespace Cert_dev0155

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 5)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.var 2) (.opq (.var 0) (.var 1))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 7, 8], .clashSub [1, 2, 3, 9, 10], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 9, 10], .clashSub [1, 2, 3, 11, 12], .clashSub [0, 1, 2, 5, 6, 7, 9, 10], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 9, 10], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 9, 10], .split 0 [false], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 4, 5, 6, 8, 9, 11], .split 2 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 10, 11, 13], .clashSub [0, 1, 4, 5, 6, 8, 9, 10, 12, 13, 15], .clashSub [0, 1, 4, 5, 6, 8, 9, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f z (f x y)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0155

/-!
## dev0156
Law as stored: x = (y*y)*((((z*y)*z)*(x*x))*z)
Program (stored text, orientation law): S(z,y,h1) & S(h1,z,h2) => C(<y,y>,<<h2,<x,x>>,z>,x)
Provenance: runs8/clause/rows_clause.json[156] (id dev0156, kind archive)
-/
namespace Cert_dev0156

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 4) (.node (.var 0) (.var 0))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.node (.node (.var 2) (.var 1)) (.var 2)) (.node (.var 0) (.var 0))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.opq (.opq (.var 2) (.var 1)) (.var 2)) (.free (.var 0) (.var 0))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 2))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [1, 2, 3, 4], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 3, 4], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .split 0 [false], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 9, 10, 11], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13], .clashSub [1, 2, 3, 6, 11], .split 1 [true], .clashSub [0, 2, 3, 6, 11], .split 1 [false], .clashSub [0, 2, 4, 7, 8, 9, 10, 11, 14], .clashSub [1, 2, 4, 6, 9, 10, 11, 12, 13, 16], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 11, 12, 13], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15], .clashSub [1, 2, 3, 8, 13], .split 1 [true], .clashSub [0, 2, 3, 8, 13], .split 1 [false], .clashSub [0, 2, 7, 11, 16], .clashSub [1, 2, 4, 9, 13, 18], .br [false, true], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .split 1 [false], .clashSub [0, 2, 7], .clashSub [1, 2, 4, 9], .split 1 [false], .clashSub [0, 3, 5], .clashSub [1, 2, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f (f (f z y) z) (f x x)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0156

/-!
## dev0157
Law as stored: x = (y*((((y*z)*(x*z))*y)*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) & S(h1,h2,h3) & S(h3,y,h4) => C(<y,<h4,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[157] (id dev0157, kind archive)
-/
namespace Cert_dev0157

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 3), (.var 4), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.node (.var 1) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 2))) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.opq (.opq (.var 1) (.var 2)) (.opq (.var 0) (.var 2))) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 2))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 5], .split 3 [false], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 11, 12, 13, 14], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 7], .br [false, false], .clashSub [0, 1, 2, 3, 4, 7, 8, 9], .clashSub [0, 1, 2, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 3, 5, 6, 9, 10, 11], .clashSub [0, 1, 2, 7, 8, 9, 10, 12], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 5, 6], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 8, 9, 10, 11, 12, 13], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 12, 13], .split 0 [false], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 7, 9, 11, 12, 13, 14, 15, 16], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 16, 17, 18, 19, 21, 22], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 3, 7], .clashSub [0, 1, 3, 5, 6, 7, 9, 10, 11, 14, 15], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 6, 8, 10, 11, 12, 13, 14, 15], .clashSub [0, 1, 3, 5, 7], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 11, 14, 15], .split 0 [false], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 9, 11, 13, 14, 15, 16, 17, 18], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 6, 18, 19, 20, 21, 23, 24], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 3, 7, 9], .clashSub [0, 1, 3, 5, 6, 8, 9, 11, 12, 13, 16, 17], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 7, 8], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 6, 7, 9, 10], .clashSub [1, 2, 3, 7, 8], .br [false, true], .split 3 [false], .clashSub [0, 1, 2, 3, 8, 9, 11, 12], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 8, 10, 11, 12, 17, 18], .clashSub [0, 2, 3, 4, 6, 10, 12, 13, 14, 19, 20], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 8, 9, 11, 12], .clashSub [1, 2, 3, 4, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f y z) (f x z)) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0157

/-!
## dev0158
Law as stored: x = y*((x*z)*(x*(y*((z*y)*z))))
Program (stored text, orientation law): S(x,z,h1) & S(z,y,h2) & S(h2,z,h3) => C(y,<h1,<x,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[158] (id dev0158, kind archive)
-/
namespace Cert_dev0158

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 2)) (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 2) (.var 1)) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 7, 8, 9, 10], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 4, 5, 6, 7, 8, 9, 10], .clashSub [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 5, 6, 7, 9, 10], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 9, 10], .clashSub [1, 2, 4, 5, 7, 8, 9, 11, 12], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 10], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 4, 5, 6, 7, 8, 9, 11, 12], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 11, 13], .clashSub [0, 1, 2, 4, 6, 7], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 9, 10], .clashSub [1, 2, 3, 5, 6, 7, 9, 11, 12], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 9, 11, 12], .clashSub [1, 2, 4, 5, 7, 8, 9, 11, 13, 14], .clashSub [0, 1, 2, 3, 4, 6, 10], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 6, 7, 8, 9], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 7, 8, 9, 10], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 5, 6, 7, 9, 10], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 9, 10], .clashSub [1, 2, 4, 5, 7, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 2, 3, 4, 7, 8, 10, 11], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 10, 11], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 15, 16], .clashSub [0, 1, 2, 4, 6, 7], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 9, 10], .clashSub [1, 2, 3, 5, 6, 7, 9, 11, 12], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 9, 11, 12], .clashSub [1, 2, 4, 5, 7, 8, 9, 11, 13, 14], .clashSub [0, 1, 2, 3, 4, 6, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x z) (f x (f y (f (f z y) z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0158

/-!
## dev0159
Law as stored: x = (y*(x*x))*((y*((z*w)*x))*y)
Program (stored text, orientation law): S(z,w,h1) & S(h1,x,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[159] (id dev0159, kind archive)
-/
namespace Cert_dev0159

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 0), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 6) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 0))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.opq (.var 2) (.var 3)) (.var 0))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 0)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f y (f (f z w) x)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0159

#print axioms Cert_dev0140.model
#print axioms Cert_dev0141.model
#print axioms Cert_dev0142.model
#print axioms Cert_dev0143.model
#print axioms Cert_dev0144.model
#print axioms Cert_dev0145.model
#print axioms Cert_dev0146.model
#print axioms Cert_dev0147.model
#print axioms Cert_dev0148.model
#print axioms Cert_dev0149.model
#print axioms Cert_dev0150.model
#print axioms Cert_dev0151.model
#print axioms Cert_dev0152.model
#print axioms Cert_dev0154.model
#print axioms Cert_dev0155.model
#print axioms Cert_dev0156.model
#print axioms Cert_dev0157.model
#print axioms Cert_dev0158.model
#print axioms Cert_dev0159.model

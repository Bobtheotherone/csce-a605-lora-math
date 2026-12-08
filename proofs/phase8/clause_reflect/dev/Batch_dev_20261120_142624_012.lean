import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142624_012
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0241
Law as stored: x = (y*z)*((x*(z*(y*(x*y))))*z)
Program (stored text, orientation law): S(y,z,h1) & S(x,y,h2) => C(h1,<<x,<z,<y,h2>>>,z>,x)
Provenance: runs8/clause/rows_clause.json[241] (id dev0241, kind archive)
-/
namespace Cert_dev0241

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 1), (.var 4))], head := ((.var 3), (.node (.node (.var 0) (.node (.var 2) (.node (.var 1) (.var 4)))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.node (.var 0) (.node (.var 2) (.node (.var 1) (.node (.var 0) (.var 1))))) (.var 2)))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.free (.var 0) (.free (.var 2) (.free (.var 1) (.opq (.var 0) (.var 1))))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [true], .clashSub [0, 2, 3, 6], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 9], .clashSub [1, 2, 3, 4, 7, 8, 11], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .br [false, false], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [1, 2, 3, 4, 5, 6, 11, 12], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 6, 11, 12], .clashSub [1, 2, 4, 5, 6, 7, 8, 13, 14], .split 1 [true], .clashSub [0, 2, 3, 10], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 13], .clashSub [1, 2, 3, 4, 7, 8, 15], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f (f x (f z (f y (f x y)))) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0241

/-!
## dev0243
Law as stored: x = (y*(((x*(x*y))*x)*y))*(z*z)
Program (stored text, orientation law): S(x,y,h1) & S(x,h1,h2) => C(<y,<<h2,x>,y>>,<z,z>,x)
Provenance: runs8/clause/rows_clause.json[243] (id dev0243, kind archive)
-/
namespace Cert_dev0243

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 4) (.var 0)) (.var 1))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.node (.var 0) (.var 1))) (.var 0)) (.var 1))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 0) (.opq (.var 0) (.var 1))) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [1, 3], .clashSub [1, 4, 5, 6], .clashSub [1, 2, 3, 6, 7], .clashSub [0, 1], .br [false, false], .clashSub [1, 4], .clashSub [0, 2, 3], .clashSub [1, 2, 3, 4, 7], .clashSub [0, 1], .clashSub [1, 6], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 9], .clashSub [0, 1]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f x (f x y)) x) y)) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0243

/-!
## dev0244
Law as stored: x = (y*((x*(x*z))*y))*((x*x)*y)
Program (stored text, orientation law): S(x,z,h1) & S(x,h1,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[244] (id dev0244, kind archive)
-/
namespace Cert_dev0244

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 5)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.node (.var 0) (.var 2))) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.var 0) (.opq (.var 0) (.var 2))) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.node (.var 0) (.node (.var 0) (.var 2))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x (f x z)) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0244

/-!
## dev0245
Law as stored: x = ((((y*y)*(y*z))*x)*x)*(y*z)
Program (stored text, orientation law): S(y,z,h1) & S(<y,y>,h1,h2) & S(y,z,h3) => C(<<h2,x>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[245] (id dev0245, kind archive)
-/
namespace Cert_dev0245

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.node (.var 1) (.var 1)), (.var 3), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.node (.var 4) (.var 0)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))) (.var 0)) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.opq (.free (.var 1) (.var 1)) (.opq (.var 1) (.var 2))) (.var 0)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 1 [false], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0], .br [false, false], .br [false, true], .clashSub [0, 2, 3, 4], .split 1 [false], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .clashSub [0], .br [false, true], .clashSub [0, 1, 6], .clashSub [1, 4], .br [false, true], .clashSub [0, 2, 3, 4, 6], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 8], .clashSub [0], .br [true, false], .clashSub [0, 4, 5], .clashSub [1, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f y z)) x) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0245

/-!
## dev0246
Law as stored: x = (((y*y)*y)*x)*(y*((y*z)*y))
Program (stored text, orientation law): S(y,z,h1) => C(<<<y,y>,y>,x>,<y,<h1,y>>,x)
Provenance: runs8/clause/rows_clause.json[246] (id dev0246, kind archive)
-/
namespace Cert_dev0246

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.node (.var 1) (.node (.var 3) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.free (.var 1) (.free (.opq (.var 1) (.var 2)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.clash, .clash, .clashSub [0, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [1, 2, 3], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 4, 6], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f y (f (f y z) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0246

/-!
## dev0247
Law as stored: x = (y*(x*x))*((y*((z*w)*z))*y)
Program (stored text, orientation law): S(z,w,h1) & S(h1,z,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[247] (id dev0247, kind archive)
-/
namespace Cert_dev0247

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 2), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 6) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 2))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.opq (.var 2) (.var 3)) (.var 2))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 2)))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, true], .br [false, false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .br [false, true], .br [false, false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f y (f (f z w) z)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0247

/-!
## dev0248
Law as stored: x = y*(x*(x*(y*(z*(z*(z*y))))))
Program (stored text, orientation law): S(z,y,h1) & S(z,h1,h2) & S(z,h2,h3) => C(y,<x,<x,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[248] (id dev0248, kind archive)
-/
namespace Cert_dev0248

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.node (.var 2) (.node (.var 2) (.var 1))))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.opq (.var 2) (.opq (.var 2) (.opq (.var 2) (.var 1)))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 2) (.node (.var 2) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clash, .split 0 [false], .clash, .clashSub [1, 2, 4, 5, 6, 7, 8, 9, 10, 11], .split 0 [false], .split 0 [false], .clash, .clashSub [1, 2, 3, 5, 6, 7, 8, 9, 10, 11], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11], .clashSub [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 2, 4, 6, 7, 8, 9, 10], .clashSub [1, 2, 4, 5, 6, 8, 9, 10, 11, 12], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12], .clashSub [1, 2, 4, 5, 7, 8, 10, 11, 12, 13, 14], .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 2, 4, 6, 7, 8, 9, 10], .clashSub [1, 2, 4, 5, 6, 8, 9, 10, 11, 12], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12], .clashSub [1, 2, 4, 5, 7, 8, 10, 11, 12, 13, 14], .clash, .clashSub [1, 2, 3, 4, 5, 6, 7], .clash, .br [false, true], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 6, 7], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [1, 2, 3, 6, 7], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [1, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 10], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 8, 9], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [0, 1, 2, 4, 5, 7, 8, 10], .clashSub [1, 2, 3, 5, 6, 8, 9, 11], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f z (f z (f z y)))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0248

/-!
## dev0249
Law as stored: x = (y*(x*((x*y)*x)))*((y*z)*y)
Program (stored text, orientation law): S(x,y,h1) & S(h1,x,h2) & S(y,z,h3) => C(<y,<x,h2>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[249] (id dev0249, kind archive)
-/
namespace Cert_dev0249

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 4))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.var 0)))) (.node (.node (.var 1) (.var 2)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.opq (.opq (.var 0) (.var 1)) (.var 0))))
def m1 : MTm := (.free (.opq (.var 1) (.var 2)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 0)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .br [false, true], .clashSub [0, 1, 2], .split 0 [true], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 4, 11], .clashSub [0, 2, 3, 4, 6, 13], .clashSub [0, 1, 3], .split 3 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 3 [true], .clashSub [0, 1, 5, 6, 9, 16], .split 0 [false], .split 0 [false], .clashSub [0, 2, 8, 9, 11, 13, 20], .clashSub [0, 2, 3, 4, 10, 15, 22], .clashSub [0, 1, 3, 9, 10, 12, 14, 21], .split 3 [true], .clashSub [0, 1, 3, 7, 8, 11, 18], .split 0 [false], .split 0 [false], .clashSub [0, 2, 10, 11, 13, 15, 22], .clashSub [0, 2, 3, 4, 12, 17, 24], .clashSub [0, 1, 3, 11, 12, 14, 16, 23], .clashSub [0, 1, 3], .split 0 [false], .split 0 [false], .split 3 [false], .clashSub [0, 1, 7, 8, 11, 18], .clashSub [0, 2, 3, 5, 6, 8, 10, 11, 13, 20], .split 3 [false], .clashSub [0, 1, 3, 9, 10, 13, 20], .clashSub [0, 2, 3, 5, 7, 8, 10, 12, 13, 15, 22], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 3, 5], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x (f (f x y) x))) (f (f y z) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0249

/-!
## dev0250
Law as stored: x = (y*(x*((x*y)*x)))*((y*z)*y)
Program (stored text, orientation law): S(x,y,h1) & S(y,z,h2) => C(<y,<x,<h1,x>>>,<h2,y>,x)
Provenance: runs8/clause/rows_clause.json[250] (id dev0250, kind archive)
-/
namespace Cert_dev0250

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.var 0) (.node (.var 3) (.var 0)))), (.node (.var 4) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 1)) (.var 0)))) (.node (.node (.var 1) (.var 2)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.var 0) (.var 1)) (.var 0))))
def m1 : MTm := (.free (.opq (.var 1) (.var 2)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1, 2], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .br [false, true], .clashSub [0, 1, 2], .split 0 [true], .split 2 [false], .clashSub [0, 1, 3, 10], .clashSub [0, 3, 5, 12], .split 4 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 13], .clashSub [0, 2, 3, 4, 5, 8, 15], .clashSub [0, 3, 5, 7, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x (f (f x y) x))) (f (f y z) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0250

/-!
## dev0251
Law as stored: x = ((y*z)*w)*(x*(w*(w*(z*w))))
Program (stored text, orientation law): S(y,z,h1) & S(h1,w,h2) & S(z,w,h3) => C(h2,<x,<w,<w,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[251] (id dev0251, kind archive)
-/
namespace Cert_dev0251

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 2), (.var 3), (.var 6))], head := ((.var 5), (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 6)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.var 3)) (.node (.var 0) (.node (.var 3) (.node (.var 3) (.node (.var 2) (.var 3))))))
def m0 : MTm := (.opq (.opq (.var 1) (.var 2)) (.var 3))
def m1 : MTm := (.free (.var 0) (.free (.var 3) (.free (.var 3) (.opq (.var 2) (.var 3)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 3)))), (.var (.opq (.node (.var 2) (.var 3))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 1 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .split 6 [false], .split 2 [false], .clashSub [0, 1, 3, 5, 6, 10], .clashSub [1, 2, 3, 5, 7, 8, 12], .clashSub [1, 2, 4, 6, 7, 11], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10], .split 6 [false], .split 2 [false], .clashSub [0, 1, 3, 5, 6, 11], .clashSub [1, 2, 3, 5, 7, 8, 13], .clashSub [1, 2, 4, 6, 7, 12], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6], .br [false, true], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 1 [false], .split 3 [false], .clashSub [0, 1, 3, 4, 6, 7, 8], .clashSub [1, 2, 3, 5, 6, 8, 9, 10], .split 3 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10], .clashSub [1, 2, 4, 5, 7, 8, 10, 11, 12], .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 1 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .split 6 [false], .split 2 [false], .clashSub [0, 1, 3, 5, 6, 10], .clashSub [1, 2, 3, 5, 7, 8, 12], .clashSub [1, 2, 4, 6, 7, 11], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10], .split 6 [false], .split 2 [false], .clashSub [0, 1, 3, 5, 6, 11], .clashSub [1, 2, 3, 5, 7, 8, 13], .clashSub [1, 2, 4, 6, 7, 12], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6], .split 2 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .split 1 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .split 6 [false], .split 2 [false], .clashSub [0, 1, 3, 5, 6, 10], .clashSub [1, 2, 3, 5, 7, 8, 12], .clashSub [1, 2, 4, 6, 7, 11], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10], .split 6 [false], .split 2 [false], .clashSub [0, 1, 3, 5, 6, 11], .clashSub [1, 2, 3, 5, 7, 8, 13], .clashSub [1, 2, 4, 6, 7, 12], .clashSub [1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y z) w) (f x (f w (f w (f z w)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0251

/-!
## dev0252
Law as stored: x = (y*(x*x))*((y*(x*(z*y)))*y)
Program (stored text, orientation law): S(z,y,h1) & S(x,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[252] (id dev0252, kind archive)
-/
namespace Cert_dev0252

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 0), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 1)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 0) (.opq (.var 2) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 9, 10, 12], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 9, 10, 11, 12, 14], .clashSub [0, 2, 3, 4, 6, 11, 12, 13, 14, 16], .split 0 [false], .split 0 [true], .clashSub [0, 1, 9, 10, 11, 12, 14], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 12, 13, 14, 15, 17], .clashSub [0, 2, 3, 4, 5, 6, 14, 15, 16, 17, 19], .split 0 [false], .clashSub [0, 1, 3, 11, 12, 13, 14, 16], .clashSub [0, 1, 2, 3, 5, 13, 14, 15, 16, 18], .clashSub [0, 1, 3, 4], .split 3 [false], .clashSub [0, 1, 2, 4, 6, 11], .split 0 [false], .split 1 [false], .split 0 [true], .clashSub [0, 1, 3, 4], .split 2 [false], .clashSub [0, 2, 14, 19], .clashSub [0, 2, 4, 16, 21], .clashSub [0, 2, 4, 5, 7, 8, 10, 12, 13, 14, 15, 17], .clashSub [0, 1, 3, 6, 7, 8, 9, 11, 16], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 9, 10, 11, 12, 14], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 11, 12, 13, 14, 16], .clashSub [0, 2, 3, 4, 6, 13, 14, 15, 16, 18], .split 0 [false], .split 0 [true], .clashSub [0, 1, 11, 12, 13, 14, 16], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 14, 15, 16, 17, 19], .clashSub [0, 2, 3, 4, 5, 6, 16, 17, 18, 19, 21], .split 0 [false], .clashSub [0, 1, 3, 13, 14, 15, 16, 18], .clashSub [0, 1, 2, 3, 5, 15, 16, 17, 18, 20], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 11, 12, 13, 14, 16], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 13, 14, 15, 16, 18], .clashSub [0, 2, 3, 4, 6, 15, 16, 17, 18, 20], .split 0 [false], .split 0 [true], .clashSub [0, 1, 13, 14, 15, 16, 18], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 16, 17, 18, 19, 21], .clashSub [0, 2, 3, 4, 5, 6, 18, 19, 20, 21, 23], .split 0 [false], .clashSub [0, 1, 3, 15, 16, 17, 18, 20], .clashSub [0, 1, 2, 3, 5, 17, 18, 19, 20, 22], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 11, 12, 13, 14, 16], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 13, 14, 15, 16, 18], .clashSub [0, 2, 3, 4, 6, 15, 16, 17, 18, 20], .split 0 [false], .split 0 [true], .clashSub [0, 1, 13, 14, 15, 16, 18], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 16, 17, 18, 19, 21], .clashSub [0, 2, 3, 4, 5, 6, 18, 19, 20, 21, 23], .split 0 [false], .clashSub [0, 1, 3, 15, 16, 17, 18, 20], .clashSub [0, 1, 2, 3, 5, 17, 18, 19, 20, 22], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 11, 16], .clashSub [0, 2, 3, 4, 6, 8, 13, 18], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f x (f z y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0252

/-!
## dev0253
Law as stored: x = (((y*y)*y)*x)*(y*(x*(z*w)))
Program (stored text, orientation law): S(z,w,h1) & S(x,h1,h2) & S(y,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[253] (id dev0253, kind archive)
-/
namespace Cert_dev0253

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 3)))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.var 0) (.opq (.var 2) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 3))))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 3))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) y) x) (f y (f x (f z w))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0253

/-!
## dev0254
Law as stored: x = (((((y*x)*y)*z)*(y*x))*x)*z
Program (stored text, orientation law): S(y,x,h1) & S(y,x,h2) => C(<<<<h1,y>,z>,h2>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[254] (id dev0254, kind archive)
-/
namespace Cert_dev0254

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 0), (.var 4))], head := ((.node (.node (.node (.node (.var 3) (.var 1)) (.var 2)) (.var 4)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 2)) (.node (.var 1) (.var 0))) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.var 2)) (.opq (.var 1) (.var 0))) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6], .br [false, true], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 2, 3, 4, 5, 7, 8, 9], .clashSub [0, 1, 5], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .br [true, false], .clashSub [0, 3, 4], .clashSub [0, 1, 5, 6], .clashSub [0, 1, 2, 6, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) y) z) (f y x)) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0254

/-!
## dev0255
Law as stored: x = y*((x*(y*((x*z)*(y*z))))*y)
Program (stored text, orientation law): S(x,z,h1) & S(y,z,h2) & S(h1,h2,h3) => C(y,<<x,<y,h3>>,y>,x)
Provenance: runs8/clause/rows_clause.json[255] (id dev0255, kind archive)
-/
namespace Cert_dev0255

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 1) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 2))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 0) (.var 2)) (.opq (.var 1) (.var 2))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [1, 2, 3, 5, 6], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, true], .clashSub [1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 6], .br [false, true], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 5, 6, 8, 9], .clashSub [0, 1, 2, 6, 7, 9, 10], .clashSub [1, 2, 3, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y (f (f x z) (f y z)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0255

/-!
## dev0257
Law as stored: x = (y*(x*x))*((y*(z*(x*w)))*y)
Program (stored text, orientation law): S(x,w,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[257] (id dev0257, kind archive)
-/
namespace Cert_dev0257

def P : Program := [{ prem := [((.var 0), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 6) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 3)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 3)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 3)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 3))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 3))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f y (f z (f x w))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0257

/-!
## dev0258
Law as stored: x = (((y*y)*((y*x)*y))*x)*(y*z)
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) & S(y,z,h3) => C(<<<y,y>,h2>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[258] (id dev0258, kind archive)
-/
namespace Cert_dev0258

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 4)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.opq (.var 1) (.var 0)) (.var 1))) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .nobr, .nobr, .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .split 2 [false], .clashSub [0, 1, 2, 4, 6], .clashSub [0, 2, 3, 4, 6, 8], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 4, 5], .split 2 [false], .clashSub [0, 1, 2, 4], .clashSub [0, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7], .clashSub [0, 2, 3, 5, 6, 8, 9], .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f (f y x) y)) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0258

/-!
## dev0259
Law as stored: x = ((y*(z*x))*w)*(x*(w*(w*w)))
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) & S(h2,w,h3) => C(h3,<x,<w,<w,w>>>,x)
Provenance: runs8/clause/rows_clause.json[259] (id dev0259, kind archive)
-/
namespace Cert_dev0259

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 5), (.var 3), (.var 6))], head := ((.var 6), (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 3)) (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))))
def m0 : MTm := (.opq (.opq (.var 1) (.opq (.var 2) (.var 0))) (.var 3))
def m1 : MTm := (.free (.var 0) (.free (.var 3) (.free (.var 3) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 3))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f z x)) w) (f x (f w (f w w))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0259

#print axioms Cert_dev0241.model
#print axioms Cert_dev0243.model
#print axioms Cert_dev0244.model
#print axioms Cert_dev0245.model
#print axioms Cert_dev0246.model
#print axioms Cert_dev0247.model
#print axioms Cert_dev0248.model
#print axioms Cert_dev0249.model
#print axioms Cert_dev0250.model
#print axioms Cert_dev0251.model
#print axioms Cert_dev0252.model
#print axioms Cert_dev0253.model
#print axioms Cert_dev0254.model
#print axioms Cert_dev0255.model
#print axioms Cert_dev0257.model
#print axioms Cert_dev0258.model
#print axioms Cert_dev0259.model

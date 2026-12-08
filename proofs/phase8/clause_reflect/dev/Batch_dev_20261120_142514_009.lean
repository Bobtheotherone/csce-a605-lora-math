import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142514_009
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0181
Law as stored: x = (((y*y)*y)*x)*(y*(z*(y*w)))
Program (stored text, orientation law): S(y,w,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[181] (id dev0181, kind archive)
-/
namespace Cert_dev0181

def P : Program := [{ prem := [((.var 1), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 3)))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.var 2) (.opq (.var 1) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 3)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 3))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 3))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) y) x) (f y (f z (f y w))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0181

/-!
## dev0182
Law as stored: x = ((((y*y)*((z*y)*z))*x)*x)*z
Program (stored text, orientation law): S(z,y,h1) & S(<<y,y>,<h1,z>>,x,h2) => C(<h2,x>,z,x)
Provenance: runs8/clause/rows_clause.json[182] (id dev0182, kind archive)
-/
namespace Cert_dev0182

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.node (.node (.var 1) (.var 1)) (.node (.var 3) (.var 2))), (.var 0), (.var 4))], head := ((.node (.var 4) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.var 1)) (.var 2))) (.var 0)) (.var 0)) (.var 2))
def m0 : MTm := (.free (.opq (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 2) (.var 1)) (.var 2))) (.var 0)) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.var 1)) (.var 2))) (.var 0))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .clashSub [0, 1, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .br [false, true], .split 1 [true], .clash, .split 1 [false], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .split 1 [false], .clashSub [0, 2, 4, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 3, 5, 7, 10], .clashSub [0, 2, 3, 5, 7, 9, 12], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 7], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 2, 3, 5, 6, 7, 8, 10, 11, 12], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 10], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 11, 12, 13], .clashSub [0, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 12], .split 1 [false], .clashSub [0, 1, 3, 4, 6, 7, 9, 10, 11, 13, 15], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 12, 13, 15, 16, 17], .split 1 [false], .split 2 [false], .clashSub [0, 1, 3, 5, 6, 8, 9, 10], .clashSub [0, 2, 3, 5, 7, 8, 10, 11, 12], .split 0 [false], .clashSub [0, 1, 3, 5, 7, 12], .clashSub [0, 2, 3, 5, 7, 9, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f (f z y) z)) x) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0182

/-!
## dev0183
Law as stored: x = (y*(((x*z)*y)*y))*((x*x)*y)
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[183] (id dev0183, kind archive)
-/
namespace Cert_dev0183

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 5)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 2)) (.var 1)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.opq (.var 0) (.var 2)) (.var 1)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 0) (.var 2)) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f x z) y) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0183

/-!
## dev0185
Law as stored: x = ((y*(z*w))*z)*(x*(z*(z*z)))
Program (stored text, orientation law): S(z,w,h1) & S(y,h1,h2) & S(h2,z,h3) => C(h3,<x,<z,<z,z>>>,x)
Provenance: runs8/clause/rows_clause.json[185] (id dev0185, kind archive)
-/
namespace Cert_dev0185

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 5), (.var 2), (.var 6))], head := ((.var 6), (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 2) (.var 3))) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.opq (.var 1) (.opq (.var 2) (.var 3))) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 3))))), (.var (.opq (.node (.node (.var 1) (.node (.var 2) (.var 3))) (.var 2))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f z w)) z) (f x (f z (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0185

/-!
## dev0186
Law as stored: x = (y*(z*(y*z)))*((z*(x*x))*z)
Program (stored text, orientation law): S(y,z,h1) => C(<y,<z,h1>>,<<z,<x,x>>,z>,x)
Provenance: runs8/clause/rows_clause.json[186] (id dev0186, kind archive)
-/
namespace Cert_dev0186

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.var 1) (.node (.var 2) (.var 3))), (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 2)))) (.node (.node (.var 2) (.node (.var 0) (.var 0))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.var 2) (.opq (.var 1) (.var 2))))
def m1 : MTm := (.free (.free (.var 2) (.free (.var 0) (.var 0))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [1, 2, 3], .clashSub [0, 1], .clashSub [1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 0 [false], .clashSub [0, 1, 5], .clashSub [0, 1, 3, 4, 5, 7], .clashSub [1, 2, 3, 5], .clashSub [0, 1], .clashSub [1, 2], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [1, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z (f y z))) (f (f z (f x x)) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0186

/-!
## dev0187
Law as stored: x = (y*(((z*w)*u)*y))*((x*x)*y)
Program (stored text, orientation law): S(z,w,h1) & S(h1,u,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[187] (id dev0187, kind archive)
-/
namespace Cert_dev0187

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 5)), ((.var 5), (.var 4), (.var 6)), ((.var 6), (.var 1), (.var 7))], head := ((.node (.var 1) (.var 7)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 3)) (.var 4)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.opq (.var 2) (.var 3)) (.var 4)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.law 4)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 4)))), (.var (.opq (.node (.node (.node (.var 2) (.var 3)) (.var 4)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w u : M, x = f (f y (f (f (f z w) u) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w u =>
    law_holds cert (fun i => [x, y, z, w, u].getD i x)⟩

end Cert_dev0187

/-!
## dev0188
Law as stored: x = (y*((z*y)*y))*((x*x)*(x*y))
Program (stored text, orientation law): S(z,y,h1) & S(h1,y,h2) & S(x,y,h3) => C(<y,h2>,<<x,x>,h3>,x)
Provenance: runs8/clause/rows_clause.json[188] (id dev0188, kind archive)
-/
namespace Cert_dev0188

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.var 1) (.var 4)), (.node (.node (.var 0) (.var 0)) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.node (.var 0) (.var 1))))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.var 2) (.var 1)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.opq (.var 0) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 5, 6], .clashSub [1, 2, 3, 4, 7, 8], .split 0 [true], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [1, 2, 3, 7, 8], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 7, 8, 9, 10], .br [false, false], .split 1 [false], .clashSub [0, 1, 4], .clashSub [1, 2, 3, 6], .split 1 [false], .clashSub [0, 1, 6], .clashSub [1, 2, 3, 8], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7], .clashSub [1, 2, 4, 5, 7, 8, 9], .br [false, false], .split 2 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 3, 4, 5], .split 0 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 5, 6], .clashSub [1, 2, 3, 4, 7, 8], .split 0 [true], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [1, 2, 3, 7, 8], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 7, 8, 9, 10], .br [false, false], .split 1 [false], .clashSub [0, 1, 4], .clashSub [1, 2, 3, 6], .split 1 [false], .clashSub [0, 1, 6], .clashSub [1, 2, 3, 8], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .split 3 [false], .clashSub [0, 2, 4, 7, 9, 11], .clashSub [1, 2, 4, 6, 9, 11, 13], .split 0 [false], .split 1 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 5, 6], .clashSub [1, 2, 3, 4, 7, 8], .split 0 [true], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [1, 2, 3, 7, 8], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 7, 8, 9, 10], .br [false, false], .split 1 [false], .clashSub [0, 1, 4], .clashSub [1, 2, 3, 6], .split 1 [false], .clashSub [0, 1, 6], .clashSub [1, 2, 3, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f z y) y)) (f (f x x) (f x y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0188

/-!
## dev0190
Law as stored: x = (y*((z*y)*(w*y)))*((x*x)*y)
Program (stored text, orientation law): S(z,y,h1) & S(w,y,h2) => C(<y,<h1,h2>>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[190] (id dev0190, kind archive)
-/
namespace Cert_dev0190

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 1), (.var 5))], head := ((.node (.var 1) (.node (.var 4) (.var 5))), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 2) (.var 1)) (.node (.var 3) (.var 1)))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.var 2) (.var 1)) (.opq (.var 3) (.var 1))))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 0 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 7, 8, 10], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f z y) (f w y))) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0190

/-!
## dev0191
Law as stored: x = (y*(x*x))*((y*((z*w)*z))*y)
Program (stored text, orientation law): S(z,w,h1) & S(y,<h1,z>,h2) => C(<y,<x,x>>,<h2,y>,x)
Provenance: runs8/clause/rows_clause.json[191] (id dev0191, kind archive)
-/
namespace Cert_dev0191

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 1), (.node (.var 4) (.var 2)), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 2))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.free (.opq (.var 2) (.var 3)) (.var 2))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 3)) (.var 2)))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f y (f (f z w) z)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0191

/-!
## dev0192
Law as stored: x = (((((y*x)*y)*z)*x)*x)*(z*y)
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) => C(<<<<h1,y>,z>,x>,x>,h2,x)
Provenance: runs8/clause/rows_clause.json[192] (id dev0192, kind archive)
-/
namespace Cert_dev0192

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.node (.node (.node (.node (.var 3) (.var 1)) (.var 2)) (.var 0)) (.var 0)), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 2)) (.var 0)) (.var 0)) (.node (.var 2) (.var 1)))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 0)) (.var 1)) (.var 2)) (.var 0)) (.var 0))
def m1 : MTm := (.opq (.var 2) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5], .split 0 [true], .clashSub [0, 1, 3, 4], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [0, 2, 3, 4, 6, 8, 9], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7], .split 1 [false], .clash, .split 0 [false], .clashSub [0, 1, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4], .split 0 [true], .clashSub [0, 1, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 11], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9, 10], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .clashSub [0, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15], .br [false, false]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) y) z) x) x) (f z y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0192

/-!
## dev0193
Law as stored: x = y*((x*y)*(x*(y*(z*(x*z)))))
Program (stored text, orientation law): S(x,y,h1) & S(x,z,h2) & S(z,h2,h3) => C(y,<h1,<x,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[193] (id dev0193, kind archive)
-/
namespace Cert_dev0193

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 2)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.var 0) (.free (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 2))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8], .clashSub [0, 1, 4, 5], .clashSub [1, 2, 4, 5, 6], .split 1 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [0, 1, 4, 5], .split 0 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 3, 4, 5, 6, 9], .clashSub [1, 2, 3], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 9], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 6, 7, 8, 9, 11], .clashSub [0, 1, 4, 5], .clashSub [0, 1, 4, 5, 6, 7, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 3, 4, 5, 6, 11], .clashSub [1, 2, 3, 5], .br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9, 10], .split 0 [false], .clashSub [0, 2, 3, 4, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 9, 11], .clashSub [1, 2, 3], .br [false, true], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .split 0 [false], .clashSub [0, 1, 2, 3, 9, 10], .clashSub [1, 2, 3, 4, 5, 11, 12], .split 0 [false], .clashSub [0, 2, 3, 4, 10, 11], .clashSub [0, 1, 4, 5, 6, 7, 9, 10, 12, 13], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f x (f y (f z (f x z))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0193

/-!
## dev0194
Law as stored: x = y*((x*(y*((x*z)*(z*y))))*y)
Program (stored text, orientation law): S(x,z,h1) & S(z,y,h2) & S(h1,h2,h3) => C(y,<<x,<y,h3>>,y>,x)
Provenance: runs8/clause/rows_clause.json[194] (id dev0194, kind archive)
-/
namespace Cert_dev0194

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 1) (.var 5))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.node (.var 2) (.var 1))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 0) (.var 2)) (.opq (.var 2) (.var 1))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 7], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 10], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6, 8, 9, 15], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 6, 7, 13], .clashSub [1, 3, 4, 5, 8, 9, 11, 12, 13, 14, 15, 16], .clashSub [0, 1, 3, 4, 7, 8, 14], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, true], .clashSub [1, 2, 3, 4, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 3], .split 0 [false], .split 1 [false], .clashSub [0, 1, 4, 5, 8], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6, 9, 10, 13], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 7, 8, 11], .clashSub [1, 2, 3, 4, 5, 9, 10, 13], .clashSub [0, 1, 3, 4, 8, 9, 12], .br [false, false], .clashSub [0, 1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 5, 6, 8, 9], .clashSub [0, 1, 2, 6, 7, 9, 10], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8, 10, 11], .clashSub [0, 1, 2, 8, 9, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y (f (f x z) (f z y)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0194

/-!
## dev0195
Law as stored: x = (y*z)*(x*(x*(y*(z*(y*z)))))
Program (stored text, orientation law): S(y,z,h1) & S(y,z,h2) => C(h1,<x,<x,<y,<z,h2>>>>,x)
Provenance: runs8/clause/rows_clause.json[195] (id dev0195, kind archive)
-/
namespace Cert_dev0195

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 2), (.var 4))], head := ((.var 3), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.var 4))))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 2)))))))
def m0 : MTm := (.opq (.var 1) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.free (.var 2) (.opq (.var 1) (.var 2))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 0 [false], .clashSub [0, 1, 2, 4], .clashSub [1, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [1, 2, 3, 4, 5, 7], .split 1 [true], .clashSub [0, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 9], .clashSub [1, 2, 3, 4, 7, 8, 9, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .clashSub [0, 2, 3], .br [true, false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 2, 6, 8], .clashSub [1, 2, 3, 4, 8, 10], .clashSub [1, 2, 6, 8], .split 2 [false], .clashSub [0, 2, 3, 4, 9, 10], .clashSub [1, 2, 4, 5, 6, 11, 12], .split 1 [true], .clashSub [0, 2, 3, 4, 5, 9, 11], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 12, 14], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 14, 16]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y z) (f x (f x (f y (f z (f y z))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0195

/-!
## dev0196
Law as stored: x = y*((x*(y*((z*x)*(z*y))))*y)
Program (stored text, orientation law): S(z,x,h1) & S(z,y,h2) & S(h1,h2,h3) & S(y,h3,h4) => C(y,<<x,h4>,y>,x)
Provenance: runs8/clause/rows_clause.json[196] (id dev0196, kind archive)
-/
namespace Cert_dev0196

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 3), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 6)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.var 2) (.var 1))))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 1) (.opq (.opq (.var 2) (.var 0)) (.opq (.var 2) (.var 1))))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.var 2) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .split 3 [false], .clashSub [0, 2, 3, 4, 5], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14], .split 0 [false], .clashSub [0, 2, 3, 7, 8], .clashSub [1, 2, 4, 5, 9, 10], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 6], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 11, 12, 13], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 11, 13], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 7, 8, 10, 11, 12, 13, 14, 15], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 1, 4, 5, 6, 8, 9, 10, 12, 13, 15], .split 0 [false], .split 0 [false], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8, 16, 17, 18, 19, 20, 25], .clashSub [0, 1, 3, 4, 15, 16, 17, 18, 19, 24], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6, 8, 9, 10, 12, 13, 15], .split 0 [false], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 2, 3, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8, 18, 19, 20, 21, 22, 27], .clashSub [0, 1, 3, 4, 17, 18, 19, 20, 21, 26], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 1, 4, 5, 7, 8, 10, 11, 12, 14, 15, 17], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 5, 6, 8], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 5, 7], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6, 8, 9], .clashSub [0, 1, 2, 5, 6, 7, 8, 10], .clashSub [0, 1, 2, 4, 5, 7, 8, 10, 11], .clashSub [0, 1, 2, 7, 8, 9, 10, 12], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [0, 1, 2, 6, 7, 9, 10], .clashSub [1, 2, 3, 4, 6], .br [false, true], .split 3 [false], .clashSub [0, 1, 2, 3, 8, 9, 11, 12], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 4, 9, 10, 11, 13, 14, 16], .split 0 [false], .clashSub [0, 2, 3, 5, 6], .clashSub [1, 2, 4, 5, 7, 8], .split 1 [false], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18], .split 0 [false], .clashSub [0, 1, 2, 5, 6, 11, 12, 13, 15, 16, 18], .clashSub [1, 2, 4, 5, 9, 10], .clashSub [0, 1, 2, 8, 9, 11, 12], .clashSub [1, 2, 3, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y (f (f z x) (f z y)))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0196

/-!
## dev0197
Law as stored: x = ((y*(z*x))*z)*(x*(z*(z*z)))
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) & S(h2,z,h3) => C(h3,<x,<z,<z,z>>>,x)
Provenance: runs8/clause/rows_clause.json[197] (id dev0197, kind archive)
-/
namespace Cert_dev0197

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.var 5), (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.opq (.var 1) (.opq (.var 2) (.var 0))) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 2))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f z x)) z) (f x (f z (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0197

/-!
## dev0199
Law as stored: x = (((y*z)*z)*z)*(x*(z*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(h1,z,h2) & S(h2,z,h3) => C(h3,<x,<z,<z,z>>>,x)
Provenance: runs8/clause/rows_clause.json[199] (id dev0199, kind archive)
-/
namespace Cert_dev0199

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.var 5), (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.opq (.opq (.opq (.var 1) (.var 2)) (.var 2)) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2)))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.var 2))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y z) z) z) (f x (f z (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0199

#print axioms Cert_dev0181.model
#print axioms Cert_dev0182.model
#print axioms Cert_dev0183.model
#print axioms Cert_dev0185.model
#print axioms Cert_dev0186.model
#print axioms Cert_dev0187.model
#print axioms Cert_dev0188.model
#print axioms Cert_dev0190.model
#print axioms Cert_dev0191.model
#print axioms Cert_dev0192.model
#print axioms Cert_dev0193.model
#print axioms Cert_dev0194.model
#print axioms Cert_dev0195.model
#print axioms Cert_dev0196.model
#print axioms Cert_dev0197.model
#print axioms Cert_dev0199.model

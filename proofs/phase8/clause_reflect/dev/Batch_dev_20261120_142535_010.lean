import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_142535_010
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0200
Law as stored: x = y*((z*x)*(x*(y*(z*(z*y)))))
Program (stored text, orientation law): S(z,x,h1) & S(z,y,h2) & S(z,h2,h3) => C(y,<h1,<x,<y,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[200] (id dev0200, kind archive)
-/
namespace Cert_dev0200

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 1) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.node (.var 2) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 2) (.var 0)) (.free (.var 0) (.free (.var 1) (.opq (.var 2) (.opq (.var 2) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .clashSub [1, 2, 4, 5, 6, 8, 9, 10, 11], .split 0 [false], .split 0 [true], .clashSub [0, 1, 3, 4, 6, 7, 8, 9], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11], .clashSub [1, 2, 4, 5, 7, 8, 10, 11, 12, 13], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 6, 7, 8, 10, 11], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [1, 2, 4, 5, 6, 8, 9], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9], .split 0 [false], .split 4 [false], .clashSub [0, 5, 6, 7, 8, 9, 11, 12, 13], .clashSub [1, 2, 3, 5, 8, 9, 10, 12, 13, 14], .clashSub [1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14], .br [false, false], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [1, 2, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 4, 8], .clashSub [0, 1, 2, 4, 5, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 9], .clashSub [1, 2, 4, 5, 6, 8, 9, 11], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 10, 11], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 6, 7], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10, 11], .clashSub [1, 2, 3, 6, 7, 8, 9, 10], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13], .clashSub [1, 2, 4, 5, 8, 9, 10, 11, 12], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 12, 13], .clashSub [1, 2, 3, 8, 9, 10, 11, 12], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 14, 15], .clashSub [1, 2, 4, 5, 10, 11, 12, 13, 14], .clashSub [0, 1, 2, 4, 5], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 10], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8, 9, 11], .clashSub [1, 2, 4, 5, 6, 8, 9, 10, 12, 13], .br [false, false], .clashSub [0, 1, 2, 3, 5], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [1, 2, 4, 5, 6, 8, 9], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15], .clashSub [1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 14, 16, 17], .clashSub [0, 1, 3, 4, 7, 8, 9, 10, 12, 13], .clashSub [0, 1, 2, 4, 5, 7], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 9], .clashSub [1, 2, 4, 5, 6, 8, 9, 11], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 10, 12, 13], .clashSub [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f z x) (f x (f y (f z (f z y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0200

/-!
## dev0201
Law as stored: x = ((((y*y)*z)*((x*z)*x))*x)*z
Program (stored text, orientation law): S(y,y,h1) & S(x,z,h2) & S(h2,x,h3) => C(<<<h1,z>,h3>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[201] (id dev0201, kind archive)
-/
namespace Cert_dev0201

def P : Program := [{ prem := [((.var 1), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 4), (.var 0), (.var 5))], head := ((.node (.node (.node (.var 3) (.var 2)) (.var 5)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 1)) (.var 2)) (.opq (.opq (.var 0) (.var 2)) (.var 0))) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 0))))]
def I : List Ins := [.br [false, true], .split 2 [false], .clashSub [0, 1, 3], .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 5, 6, 8], .br [false, false], .br [false, true], .split 1 [false], .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [0, 2, 3, 4, 8, 9], .clashSub [0, 1, 3, 4, 5, 6, 7], .split 1 [false], .split 1 [false], .clashSub [0, 2, 4, 5, 6, 7], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 6, 7], .clashSub [1, 2, 3], .br [false, true], .split 1 [false], .split 1 [false], .clashSub [0, 2, 3, 4, 6, 7, 8, 9], .clashSub [0, 2, 3, 4, 10, 11], .clashSub [0, 1, 3, 4, 5, 7, 8, 9], .split 1 [false], .split 1 [false], .clashSub [0, 2, 4, 5, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 9, 10, 11], .clashSub [0, 1, 3, 4, 5, 6, 7, 8], .clashSub [1, 2, 3, 4], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) z) (f (f x z) x)) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0201

/-!
## dev0202
Law as stored: x = ((((y*y)*(y*z))*x)*x)*(y*z)
Program (stored text, orientation law): S(y,y,h1) & S(y,z,h2) & S(y,z,h3) => C(<<<h1,h2>,x>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[202] (id dev0202, kind archive)
-/
namespace Cert_dev0202

def P : Program := [{ prem := [((.var 1), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 3) (.var 4)) (.var 0)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.var 2))) (.var 0)) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 1)) (.opq (.var 1) (.var 2))) (.var 0)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, true], .br [false, false], .clashSub [0, 3], .clashSub [0, 2, 3, 4], .split 0 [false], .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 9], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11], .br [false, true], .clashSub [0, 1, 6], .clashSub [0, 5], .clashSub [0, 2, 3, 4, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 8], .split 1 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 11], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13], .br [true, false], .clashSub [0, 4, 5], .split 0 [true], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .split 4 [false], .split 0 [false], .split 1 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .split 1 [false], .clashSub [0, 1, 4, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 5, 7, 8], .clashSub [0, 2, 3, 5, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y y) (f y z)) x) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0202

/-!
## dev0203
Law as stored: x = (((((y*x)*y)*z)*(x*y))*x)*z
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) & S(x,y,h3) => C(<<<h2,z>,h3>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[203] (id dev0203, kind archive)
-/
namespace Cert_dev0203

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 2)) (.var 5)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.var 2)) (.node (.var 0) (.var 1))) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 1)) (.var 2)) (.opq (.var 0) (.var 1))) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [0, 1, 3, 5], .br [false, false], .clash, .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 3, 5], .clashSub [0, 1, 2, 3, 5, 6, 7], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [1, 2, 3], .br [false, true], .split 2 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 2, 3, 5, 6, 7], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [1, 2, 6, 7], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) y) z) (f x y)) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0203

/-!
## dev0204
Law as stored: x = (((y*y)*y)*x)*(y*(z*(x*w)))
Program (stored text, orientation law): S(x,w,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<<<y,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[204] (id dev0204, kind archive)
-/
namespace Cert_dev0204

def P : Program := [{ prem := [((.var 0), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 3)))))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 3)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 3))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 3))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr, .nobr, .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y y) y) x) (f y (f z (f x w))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0204

/-!
## dev0205
Law as stored: x = (y*(((z*w)*y)*y))*((x*x)*y)
Program (stored text, orientation law): S(z,w,h1) & S(h1,y,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[205] (id dev0205, kind archive)
-/
namespace Cert_dev0205

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.node (.var 1) (.var 6)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 3)) (.var 1)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.opq (.var 2) (.var 3)) (.var 1)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 2) (.var 3)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 2) (.var 3)) (.var 1)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5], .clashSub [0, 1, 2, 4], .split 2 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 2 [false], .clashSub [0, 1, 3], .clashSub [1, 2, 3, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f (f z w) y) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0205

/-!
## dev0206
Law as stored: x = (y*y)*((z*(x*((z*x)*x)))*z)
Program (stored text, orientation law): S(z,x,h1) & S(h1,x,h2) => C(<y,y>,<<z,<x,h2>>,z>,x)
Provenance: runs8/clause/rows_clause.json[206] (id dev0206, kind archive)
-/
namespace Cert_dev0206

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 2) (.node (.var 0) (.var 4))) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 2) (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.var 0)))) (.var 2)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 2) (.free (.var 0) (.opq (.opq (.var 2) (.var 0)) (.var 0)))) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 0))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3, 4, 5, 6], .clashSub [1, 2, 3], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 4], .clashSub [1, 2, 3, 5], .clashSub [0, 2, 3, 5, 7], .br [false, false], .clashSub [1, 2, 3, 5], .clashSub [1, 2, 3], .clashSub [1, 6], .clashSub [1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 5], .clashSub [1, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f z (f x (f (f z x) x))) z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0206

/-!
## dev0207
Law as stored: x = (((y*y)*(y*(x*z)))*x)*(y*z)
Program (stored text, orientation law): S(x,z,h1) & S(y,h1,h2) & S(y,z,h3) => C(<<<y,y>,h2>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[207] (id dev0207, kind archive)
-/
namespace Cert_dev0207

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 4)) (.var 0)), (.var 5), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.var 0) (.var 2)))) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.opq (.var 0) (.var 2)))) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .br [false, false], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 2, 3, 4, 5, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 7], .split 0 [true], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 5, 9, 11, 12, 14], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 8, 12, 14, 15, 17], .clashSub [0, 2, 3, 4, 6, 7, 10, 14, 16, 17, 19], .split 0 [true], .clashSub [0, 1, 3, 4, 7, 11, 13, 14, 16], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 10, 14, 16, 17, 19], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 12, 16, 18, 19, 21], .clashSub [0, 2, 3, 5, 8], .br [false, false], .split 4 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 9], .clashSub [0, 2, 3, 5, 11], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 8, 11], .clashSub [0, 2, 3, 5, 6, 7, 10, 13], .clashSub [0, 2, 3, 6, 9], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 9], .clashSub [0, 2, 3, 4, 6, 7, 8, 11], .clashSub [0, 2, 3, 5, 10], .br [false, false], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 2, 3, 4, 5, 9], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 9], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14], .clashSub [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16], .clashSub [0, 2, 3, 4, 8, 9, 10, 11, 13, 15], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14], .clashSub [0, 2, 3, 5, 10], .br [false, false], .split 4 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 11], .clashSub [0, 2, 3, 5, 13], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 8, 13], .clashSub [0, 2, 3, 5, 6, 7, 10, 15], .clashSub [0, 2, 3, 6, 11], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 11], .clashSub [0, 2, 3, 4, 6, 7, 8, 13], .clashSub [0, 2, 3, 5, 12], .br [false, false]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) (f y (f x z))) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0207

/-!
## dev0209
Law as stored: x = (y*(((x*z)*x)*y))*((x*x)*y)
Program (stored text, orientation law): S(x,z,h1) & S(x,x,h2) => C(<y,<<h1,x>,y>>,<h2,y>,x)
Provenance: runs8/clause/rows_clause.json[209] (id dev0209, kind archive)
-/
namespace Cert_dev0209

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 0), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 0)) (.var 1))), (.node (.var 4) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 2)) (.var 0)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 0) (.var 2)) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.opq (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 2, 3], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 2], .clashSub [1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 2], .clashSub [1, 2]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f x z) x) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0209

/-!
## dev0210
Law as stored: x = ((y*(z*y))*w)*(x*(w*(w*w)))
Program (stored text, orientation law): S(z,y,h1) & S(y,h1,h2) & S(h2,w,h3) => C(h3,<x,<w,<w,w>>>,x)
Provenance: runs8/clause/rows_clause.json[210] (id dev0210, kind archive)
-/
namespace Cert_dev0210

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 4)), ((.var 1), (.var 4), (.var 5)), ((.var 5), (.var 3), (.var 6))], head := ((.var 6), (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 3)) (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))))
def m0 : MTm := (.opq (.opq (.var 1) (.opq (.var 2) (.var 1))) (.var 3))
def m1 : MTm := (.free (.var 0) (.free (.var 3) (.free (.var 3) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1))))), (.var (.opq (.node (.node (.var 1) (.node (.var 2) (.var 1))) (.var 3))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clashSub [1, 2, 3, 4], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f z y)) w) (f x (f w (f w w))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0210

/-!
## dev0211
Law as stored: x = ((y*z)*(x*z))*(x*(z*(z*z)))
Program (stored text, orientation law): S(y,z,h1) & S(x,z,h2) => C(<h1,h2>,<x,<z,<z,z>>>,x)
Provenance: runs8/clause/rows_clause.json[211] (id dev0211, kind archive)
-/
namespace Cert_dev0211

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.var 3) (.var 4)), (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 2))) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 2)))))
def m0 : MTm := (.free (.opq (.var 1) (.var 2)) (.opq (.var 0) (.var 2)))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.var 2) (.var 2))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .split 1 [false], .clash, .clashSub [1, 2, 3, 4, 5, 6], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4, 5], .clashSub [1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3, 4, 5, 7, 8], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [1, 2, 5], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 7], .clashSub [1, 2, 3], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 6, 8], .clashSub [1, 2, 3, 4, 5, 7, 8, 10], .split 1 [false], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .clashSub [1, 2, 9], .clashSub [1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) (f x z)) (f x (f z (f z z))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0211

/-!
## dev0213
Law as stored: x = ((y*z)*z)*(x*(z*(z*(y*z))))
Program (stored text, orientation law): S(y,z,h1) & S(h1,z,h2) & S(y,z,h3) => C(h2,<x,<z,<z,h3>>>,x)
Provenance: runs8/clause/rows_clause.json[213] (id dev0213, kind archive)
-/
namespace Cert_dev0213

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 1), (.var 2), (.var 5))], head := ((.var 4), (.node (.var 0) (.node (.var 2) (.node (.var 2) (.var 5)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.node (.var 0) (.node (.var 2) (.node (.var 2) (.node (.var 1) (.var 2))))))
def m0 : MTm := (.opq (.opq (.var 1) (.var 2)) (.var 2))
def m1 : MTm := (.free (.var 0) (.free (.var 2) (.free (.var 2) (.opq (.var 1) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2)))), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .split 1 [false], .clashSub [0, 1, 2, 5], .clashSub [1, 2, 3, 4, 7], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [1, 2, 3, 4, 5, 6, 9], .clashSub [1, 2, 3, 4, 5, 8], .split 2 [false], .clashSub [0, 2, 3, 4, 7], .clashSub [1, 2, 4, 5, 6, 9], .clashSub [0, 2, 4], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [true, false], .clashSub [0, 2, 4], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 8, 10], .clashSub [1, 2, 3, 4, 5, 10, 12], .clashSub [1, 2, 3, 4, 9, 11], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 9, 11], .clashSub [1, 2, 3, 4, 5, 6, 11, 13], .clashSub [1, 2, 3, 4, 5, 10, 12], .clashSub [1, 2, 3, 8, 10], .br [true, false], .clashSub [0, 4, 6], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 10, 12], .clashSub [1, 2, 3, 4, 5, 12, 14], .clashSub [1, 2, 3, 4, 11, 13], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 11, 13], .clashSub [1, 2, 3, 4, 5, 6, 13, 15], .clashSub [1, 2, 3, 4, 5, 12, 14], .clashSub [1, 2, 3, 10, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y z) z) (f x (f z (f z (f y z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0213

/-!
## dev0214
Law as stored: x = (y*((x*((y*x)*y))*y))*(z*z)
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) => C(<y,<<x,h2>,y>>,<z,z>,x)
Provenance: runs8/clause/rows_clause.json[214] (id dev0214, kind archive)
-/
namespace Cert_dev0214

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 0) (.var 4)) (.var 1))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 0)) (.var 1))) (.var 1))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.free (.var 0) (.opq (.opq (.var 1) (.var 0)) (.var 1))) (.var 1)))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 2, 4, 5, 6], .clashSub [0, 3, 4, 6, 7, 8], .clashSub [0, 3, 4, 5, 6], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .split 1 [false], .clashSub [0, 1, 4, 5, 6], .split 0 [false], .clashSub [0, 1, 4, 7, 8, 9], .clashSub [0, 4], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 3, 5, 7], .clashSub [0, 1], .br [false, true], .clashSub [1, 2, 3, 4], .clashSub [1, 5], .clashSub [1, 2, 3, 4], .clashSub [0, 1], .clashSub [2, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x (f (f y x) y)) y)) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0214

/-!
## dev0215
Law as stored: x = y*(x*((z*x)*(y*(z*(x*z)))))
Program (stored text, orientation law): S(z,x,h1) & S(x,z,h2) => C(y,<x,<h1,<y,<z,h2>>>>,x)
Provenance: runs8/clause/rows_clause.json[215] (id dev0215, kind archive)
-/
namespace Cert_dev0215

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 3) (.node (.var 1) (.node (.var 2) (.var 4))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 2)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 2) (.var 0)) (.free (.var 1) (.free (.var 2) (.opq (.var 0) (.var 2))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 1 [false], .clashSub [0, 2, 3, 4], .clashSub [0, 1, 4, 5, 6], .clash, .split 1 [false], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6], .clashSub [1, 2, 4, 5, 6, 8], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 6, 7], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [1, 2, 4, 5, 6, 8, 9], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f z x) (f y (f z (f x z))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0215

/-!
## dev0216
Law as stored: x = (y*((((x*z)*z)*x)*y))*(z*z)
Program (stored text, orientation law): S(x,z,h1) & S(h1,z,h2) => C(<y,<<h2,x>,y>>,<z,z>,x)
Provenance: runs8/clause/rows_clause.json[216] (id dev0216, kind archive)
-/
namespace Cert_dev0216

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 4) (.var 0)) (.var 1))), (.node (.var 2) (.var 2)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 2)) (.var 2)) (.var 0)) (.var 1))) (.node (.var 2) (.var 2)))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.opq (.var 0) (.var 2)) (.var 2)) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.var 2) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 2, 3], .clashSub [0, 2, 3, 4], .clash, .clashSub [0, 1], .split 1 [false], .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 2, 3, 4, 5, 7, 8, 9], .br [false, false], .clashSub [1, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 8], .clashSub [1, 6], .clashSub [0, 2, 3, 4, 6, 7], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f x z) z) x) y)) (f z z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0216

/-!
## dev0217
Law as stored: x = (y*(x*x))*((y*(z*(x*y)))*y)
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[217] (id dev0217, kind archive)
-/
namespace Cert_dev0217

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 5) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 1)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 1))))))]
def I : List Ins := [.split 2 [false], .clash, .clashSub [0, 2, 3, 4], .split 2 [false], .clashSub [0, 2, 3], .clashSub [0, 2, 4, 5], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f z (f x y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0217

/-!
## dev0218
Law as stored: x = (y*(((z*x)*x)*y))*(z*(x*z))
Program (stored text, orientation law): S(z,x,h1) & S(x,z,h2) => C(<y,<<h1,x>,y>>,<z,h2>,x)
Provenance: runs8/clause/rows_clause.json[218] (id dev0218, kind archive)
-/
namespace Cert_dev0218

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 0)) (.var 1))), (.node (.var 2) (.var 4)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 0)) (.var 0)) (.var 1))) (.node (.var 2) (.node (.var 0) (.var 2))))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 2) (.var 0)) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.var 2) (.opq (.var 0) (.var 2)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .split 0 [true], .clash, .split 1 [false], .clash, .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .clashSub [0, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 4, 5, 6], .clashSub [0, 4, 5, 6, 7], .br [false, false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 10], .split 1 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 6, 8], .clashSub [0, 2, 3, 5, 6, 7, 8, 10], .split 3 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 2, 3, 5, 6, 8], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .br [false, true], .split 1 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .split 1 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 9, 10], .clashSub [0, 2, 3, 5, 6, 11, 12], .split 2 [false], .clashSub [0, 1, 3, 5, 6, 11, 12], .clashSub [0, 2, 3, 5, 7, 8, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z x) x) y)) (f z (f x z)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0218

/-!
## dev0219
Law as stored: x = (y*((x*y)*x))*((y*z)*(x*y))
Program (stored text, orientation law): S(x,y,h1) & S(y,z,h2) & S(x,y,h3) => C(<y,<h1,x>>,<h2,h3>,x)
Provenance: runs8/clause/rows_clause.json[219] (id dev0219, kind archive)
-/
namespace Cert_dev0219

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 2), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.var 1) (.node (.var 3) (.var 0))), (.node (.var 4) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.var 0))) (.node (.node (.var 1) (.var 2)) (.node (.var 0) (.var 1))))
def m0 : MTm := (.free (.var 1) (.free (.opq (.var 0) (.var 1)) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.var 2)) (.opq (.var 0) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .split 2 [true], .clash, .split 2 [false], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 4, 5, 6, 7, 8], .split 1 [false], .split 1 [true], .clashSub [0, 1, 3, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 4, 6, 7, 8], .clashSub [0, 2, 4, 5, 6, 8, 9, 10], .clashSub [0, 2, 3, 4, 5, 6], .br [false, false], .br [false, true], .split 2 [true], .clashSub [0, 1, 2, 4, 7], .split 2 [false], .clashSub [0, 2, 3, 4, 5, 7, 10], .clashSub [0, 2, 4, 5, 6, 7, 9, 12], .clashSub [0, 1, 6], .br [false, true], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 9], .clashSub [0, 2, 3, 4, 6, 7, 11], .clashSub [0, 1, 8], .split 2 [false], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6], .split 0 [false], .split 1 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7], .clashSub [0, 2, 3, 6, 7, 8, 9], .split 3 [false], .clashSub [0, 1, 3, 5, 6, 7, 9, 10], .clashSub [0, 2, 3, 5, 7, 8, 9, 11, 12], .split 1 [false], .split 0 [false], .clashSub [0, 1, 6, 7, 8, 9], .clashSub [0, 2, 3, 8, 9, 10, 11], .split 3 [false], .clashSub [0, 1, 3, 7, 8, 9, 11, 12], .clashSub [0, 2, 3, 5, 9, 10, 11, 13, 14], .br [false, false], .br [true, false], .clashSub [0, 4, 5], .split 0 [false], .split 0 [false], .split 3 [false], .clashSub [0, 1, 3, 4, 8, 11, 13], .split 0 [true], .clashSub [0, 1, 3, 6, 7, 11, 14, 16], .split 2 [false], .clashSub [0, 2, 3, 4, 6, 9, 10, 14, 17, 19], .clashSub [0, 2, 4, 5, 6, 8, 11, 12, 16, 19, 21], .split 0 [true], .split 2 [false], .clashSub [0, 1, 6, 7, 11, 14, 16], .clashSub [0, 2, 3, 8, 9, 13, 16, 18], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 5, 6, 11, 12, 16, 19, 21], .clashSub [0, 2, 3, 7, 8, 13, 14, 18, 21, 23], .split 2 [false], .clashSub [0, 1, 3, 7, 8, 13, 14, 18, 21, 23], .clashSub [0, 2, 3, 5, 9, 10, 15, 16, 20, 23, 25], .split 0 [false], .split 2 [false], .clashSub [0, 1, 7, 8, 13, 14, 18, 21, 23], .clashSub [0, 2, 3, 9, 10, 15, 16, 20, 23, 25], .split 2 [false], .clashSub [0, 1, 3, 9, 10, 15, 16, 20, 23, 25], .clashSub [0, 2, 3, 5, 11, 12, 17, 18, 22, 25, 27], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 7, 8, 13, 14, 18, 21, 23], .clashSub [0, 2, 3, 9, 10, 15, 16, 20, 23, 25], .split 2 [false], .clashSub [0, 1, 3, 9, 10, 15, 16, 20, 23, 25], .clashSub [0, 2, 3, 5, 11, 12, 17, 18, 22, 25, 27], .split 0 [false], .split 2 [false], .clashSub [0, 1, 9, 10, 15, 16, 20, 23, 25], .clashSub [0, 2, 3, 11, 12, 17, 18, 22, 25, 27], .split 2 [false], .clashSub [0, 1, 3, 11, 12, 17, 18, 22, 25, 27], .clashSub [0, 2, 3, 5, 13, 14, 19, 20, 24, 27, 29], .split 0 [false], .split 3 [false], .clashSub [0, 1, 5, 6, 10, 13, 15], .split 0 [true], .clashSub [0, 1, 3, 8, 9, 13, 16, 18], .split 2 [false], .clashSub [0, 2, 3, 4, 6, 11, 12, 16, 19, 21], .clashSub [0, 2, 4, 5, 6, 8, 13, 14, 18, 21, 23], .split 0 [true], .split 2 [false], .clashSub [0, 1, 8, 9, 13, 16, 18], .clashSub [0, 2, 3, 10, 11, 15, 18, 20], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 5, 6, 13, 14, 18, 21, 23], .clashSub [0, 2, 3, 7, 8, 15, 16, 20, 23, 25], .split 2 [false], .clashSub [0, 1, 3, 7, 8, 15, 16, 20, 23, 25], .clashSub [0, 2, 3, 5, 9, 10, 17, 18, 22, 25, 27], .split 0 [false], .split 2 [false], .clashSub [0, 1, 7, 8, 15, 16, 20, 23, 25], .clashSub [0, 2, 3, 9, 10, 17, 18, 22, 25, 27], .split 2 [false], .clashSub [0, 1, 3, 9, 10, 17, 18, 22, 25, 27], .clashSub [0, 2, 3, 5, 11, 12, 19, 20, 24, 27, 29], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 7, 8, 15, 16, 20, 23, 25], .clashSub [0, 2, 3, 9, 10, 17, 18, 22, 25, 27], .split 2 [false], .clashSub [0, 1, 3, 9, 10, 17, 18, 22, 25, 27], .clashSub [0, 2, 3, 5, 11, 12, 19, 20, 24, 27, 29], .split 0 [false], .split 2 [false], .clashSub [0, 1, 9, 10, 17, 18, 22, 25, 27], .clashSub [0, 2, 3, 11, 12, 19, 20, 24, 27, 29], .split 2 [false], .clashSub [0, 1, 3, 11, 12, 19, 20, 24, 27, 29], .clashSub [0, 2, 3, 5, 13, 14, 21, 22, 26, 29, 31], .br [true, false], .clashSub [0, 6, 7], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 6, 7, 11, 12, 16, 18], .clashSub [0, 2, 3, 4, 5, 8, 9, 13, 14, 18, 20], .clashSub [0, 2, 3, 4, 7, 8, 12, 13, 17, 19], .clashSub [0, 2, 3, 6, 7, 11, 12, 16, 18], .split 2 [false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 8, 9, 13, 14, 18, 20], .clashSub [0, 2, 3, 4, 5, 7, 10, 11, 15, 16, 20, 22], .clashSub [0, 2, 3, 4, 6, 9, 10, 14, 15, 19, 21], .clashSub [0, 2, 3, 5, 8, 9, 13, 14, 18, 20], .split 0 [false], .split 2 [false], .split 2 [false], .clashSub [0, 1, 3, 5, 7, 8, 12, 13, 17, 19], .clashSub [0, 2, 3, 4, 9, 10, 14, 15, 19, 21], .clashSub [0, 2, 3, 8, 9, 13, 14, 18, 20], .split 2 [false], .split 2 [false], .clashSub [0, 1, 5, 7, 9, 10, 14, 15, 19, 21], .clashSub [0, 2, 3, 4, 6, 11, 12, 16, 17, 21, 23], .clashSub [0, 2, 3, 5, 10, 11, 15, 16, 20, 22], .split 0 [false], .split 0 [false], .split 2 [false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 8, 9, 13, 14, 18, 20], .clashSub [0, 2, 3, 4, 5, 10, 11, 15, 16, 20, 22], .clashSub [0, 2, 3, 4, 9, 10, 14, 15, 19, 21], .clashSub [0, 2, 3, 8, 9, 13, 14, 18, 20], .split 2 [false], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 3, 5, 10, 11, 15, 16, 20, 22], .clashSub [0, 2, 3, 4, 5, 7, 12, 13, 17, 18, 22, 24], .clashSub [0, 2, 3, 4, 6, 11, 12, 16, 17, 21, 23], .clashSub [0, 2, 3, 5, 10, 11, 15, 16, 20, 22], .split 0 [false], .split 2 [false], .split 2 [false], .clashSub [0, 1, 3, 5, 9, 10, 14, 15, 19, 21], .clashSub [0, 2, 3, 4, 11, 12, 16, 17, 21, 23], .clashSub [0, 2, 3, 10, 11, 15, 16, 20, 22], .split 2 [false], .split 2 [false], .clashSub [0, 1, 5, 7, 11, 12, 16, 17, 21, 23], .clashSub [0, 2, 3, 4, 6, 13, 14, 18, 19, 23, 25], .clashSub [0, 2, 3, 5, 12, 13, 17, 18, 22, 24]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f x y) x)) (f (f y z) (f x y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0219

#print axioms Cert_dev0200.model
#print axioms Cert_dev0201.model
#print axioms Cert_dev0202.model
#print axioms Cert_dev0203.model
#print axioms Cert_dev0204.model
#print axioms Cert_dev0205.model
#print axioms Cert_dev0206.model
#print axioms Cert_dev0207.model
#print axioms Cert_dev0209.model
#print axioms Cert_dev0210.model
#print axioms Cert_dev0211.model
#print axioms Cert_dev0213.model
#print axioms Cert_dev0214.model
#print axioms Cert_dev0215.model
#print axioms Cert_dev0216.model
#print axioms Cert_dev0217.model
#print axioms Cert_dev0218.model
#print axioms Cert_dev0219.model

import ClauseReflect
open ClauseReflect

/-!
# dev batch Batch_dev_20261120_141049_000
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## dev0000
Law as stored: x = y*(x*(x*(y*((z*(y*z))*z))))
Program (stored text, orientation law): S(y,z,h1) & S(<z,h1>,z,h2) => C(y,<x,<x,<y,h2>>>,x)
Provenance: runs8/clause/rows_clause.json[0] (id dev0000, kind archive)
-/
namespace Cert_dev0000

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.node (.var 2) (.var 3)), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 0) (.node (.var 1) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.node (.var 1) (.var 2))) (.var 2))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 0) (.free (.var 1) (.opq (.free (.var 2) (.opq (.var 1) (.var 2))) (.var 2)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 2) (.node (.var 1) (.var 2))) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .br [false, true], .clash, .clash, .clash, .clash, .clash, .br [false, true], .clash, .clash, .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f x (f y (f (f z (f y z)) z)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0000

/-!
## dev0001
Law as stored: x = (y*(x*x))*((y*((x*z)*z))*y)
Program (stored text, orientation law): S(x,z,h1) & S(y,<h1,z>,h2) => C(<y,<x,x>>,<h2,y>,x)
Provenance: runs8/clause/rows_clause.json[1] (id dev0001, kind archive)
-/
namespace Cert_dev0001

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 1), (.node (.var 3) (.var 2)), (.var 4))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 4) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 2))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.free (.opq (.var 0) (.var 2)) (.var 2))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 2)) (.var 2)))))]
def I : List Ins := [.split 1 [false], .clash, .clash, .split 1 [false], .clash, .clash, .br [false, false], .split 1 [false], .clash, .clash, .br [false, false], .clash, .clash, .split 0 [false], .split 1 [false], .split 1 [true], .split 0 [false], .clash, .clash, .split 1 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .clash, .split 1 [false], .split 1 [true], .split 0 [false], .clash, .clash, .split 1 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .clash, .br [false, true], .clash, .split 0 [true], .split 0 [true], .split 0 [false], .split 0 [true], .clash, .split 1 [false], .clash, .clash, .clash, .split 1 [false], .split 0 [false], .split 1 [false], .split 0 [true], .clash, .split 1 [false], .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .split 0 [false], .split 1 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 1 [false], .clash, .clash, .clash, .split 0 [false], .split 0 [true], .clash, .split 1 [false], .clash, .clash, .split 0 [false], .clash, .clash, .split 1 [false], .split 1 [true], .split 0 [true], .clash, .split 1 [false], .split 0 [false], .clash, .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .clash, .split 0 [false], .split 0 [false], .clash, .clash, .split 0 [false], .clash, .clash, .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [true], .clash, .split 1 [false], .clash, .clash, .clash, .split 0 [true], .split 0 [true], .clash, .split 1 [false], .split 0 [false], .clash, .clash, .clash, .split 2 [false], .split 1 [false], .clash, .clash, .clash, .split 1 [false], .split 1 [true], .split 0 [true], .clash, .split 1 [false], .clash, .clash, .split 1 [false], .split 1 [false], .clash, .split 0 [false], .clash, .clash, .clash, .split 0 [false], .split 0 [false], .clash, .clash, .split 0 [false], .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f (f x z) z)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0001

/-!
## dev0003
Law as stored: x = (((((y*z)*(z*w))*y)*x)*x)*y
Program (stored text, orientation law): S(y,z,h1) & S(z,w,h2) & S(h1,h2,h3) => C(<<<h3,y>,x>,x>,y,x)
Provenance: runs8/clause/rows_clause.json[3] (id dev0003, kind archive)
-/
namespace Cert_dev0003

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 2), (.var 3), (.var 5)), ((.var 4), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 6) (.var 1)) (.var 0)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 3))) (.var 1)) (.var 0)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 2)) (.opq (.var 2) (.var 3))) (.var 1)) (.var 0)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 2) (.var 3)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clash, .split 0 [false], .split 1 [false], .clash, .clash, .split 1 [false], .clash, .clash, .split 0 [false], .split 1 [false], .clash, .clash, .split 1 [false], .clash, .clash, .clash, .clash, .clash, .br [false, false], .clash, .split 0 [false], .split 1 [false], .clash, .split 0 [false], .clash, .clash, .split 1 [false], .clash, .clash, .split 0 [false], .split 1 [false], .clash, .clash, .split 1 [false], .clash, .clash, .clash, .clash, .clash, .br [false, false], .br [false, false], .clash, .clash, .clash, .clash, .clash, .clash, .br [false, false], .clash, .clash, .clash, .clash, .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f (f y z) (f z w)) y) x) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0003

/-!
## dev0004
Law as stored: x = (((((y*z)*z)*y)*x)*(x*z))*y
Program (stored text, orientation law): S(y,z,h1) & S(h1,z,h2) & S(x,z,h3) => C(<<<h2,y>,x>,h3>,y,x)
Provenance: runs8/clause/rows_clause.json[4] (id dev0004, kind archive)
-/
namespace Cert_dev0004

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 0), (.var 2), (.var 5))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 0)) (.var 5)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 2)) (.var 1)) (.var 0)) (.node (.var 0) (.var 2))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.opq (.var 1) (.var 2)) (.var 2)) (.var 1)) (.var 0)) (.opq (.var 0) (.var 2)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clash, .split 0 [true], .clash, .split 2 [false], .clash, .clash, .split 0 [false], .split 0 [false], .clash, .clash, .split 0 [false], .clash, .clash, .br [false, false], .clash, .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clash, .clash, .split 0 [false], .clash, .clash, .clash, .split 2 [false], .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .br [false, false], .split 2 [true], .clash, .split 2 [false], .split 6 [false], .clash, .clash, .clash, .split 2 [false], .clash, .clash, .br [false, false], .clash, .split 2 [false], .clash, .clash, .br [false, false], .clash, .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clash, .split 0 [false], .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .clash, .clash, .split 2 [false], .clash, .clash, .br [false, false], .split 2 [false], .clash, .clash, .split 2 [false], .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y z) z) y) x) (f x z)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0004

/-!
## dev0005
Law as stored: x = (y*(((x*z)*w)*y))*((x*x)*y)
Program (stored text, orientation law): S(x,z,h1) & S(h1,w,h2) & S(h2,y,h3) => C(<y,h3>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[5] (id dev0005, kind archive)
-/
namespace Cert_dev0005

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 4)), ((.var 4), (.var 3), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.node (.var 1) (.var 6)), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 2)) (.var 3)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.opq (.opq (.opq (.var 0) (.var 2)) (.var 3)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 3)))), (.var (.opq (.node (.node (.node (.var 0) (.var 2)) (.var 3)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clash, .split 2 [false], .clash, .clash, .split 2 [false], .clash, .clash, .clash, .split 2 [false], .clash, .clash, .clash, .br [false, false], .clash, .split 2 [false], .clash, .clash, .split 2 [false], .clash, .clash, .clash, .split 2 [false], .clash, .clash, .split 2 [false], .clash, .clash, .br [false, false], .br [false, false], .clash, .split 2 [false], .clash, .clash, .split 2 [false], .clash, .clash, .clash, .split 2 [false], .clash, .clash, .split 2 [false], .clash, .clash, .br [false, false], .clash, .split 2 [false], .clash, .clash, .split 2 [false], .clash, .clash, .clash, .split 2 [false], .clash, .clash, .split 2 [false], .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f (f x z) w) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0005

/-!
## dev0007
Law as stored: x = (y*(((z*(x*z))*(z*y))*x))*y
Program (stored text, orientation law): S(x,z,h1) & S(z,h1,h2) & S(z,y,h3) => C(<y,<<h2,h3>,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[7] (id dev0007, kind archive)
-/
namespace Cert_dev0007

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 2), (.var 1), (.var 5))], head := ((.node (.var 1) (.node (.node (.var 4) (.var 5)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.node (.var 0) (.var 2))) (.node (.var 2) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 2) (.opq (.var 0) (.var 2))) (.opq (.var 2) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 2))))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .clash, .clash, .clash, .clash, .clash, .clash, .clash, .br [false, false], .br [false, false], .clash, .clash, .clash, .clash, .clash, .clash, .br [false, false], .clash, .clash, .clash, .clash, .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z (f x z)) (f z y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0007

/-!
## dev0008
Law as stored: x = ((((y*((y*z)*y))*z)*x)*x)*z
Program (stored text, orientation law): S(y,z,h1) & S(<y,<h1,y>>,z,h2) => C(<<h2,x>,x>,z,x)
Provenance: runs8/clause/rows_clause.json[8] (id dev0008, kind archive)
-/
namespace Cert_dev0008

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.node (.var 1) (.node (.var 3) (.var 1))), (.var 2), (.var 4))], head := ((.node (.node (.var 4) (.var 0)) (.var 0)), (.var 2), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))) (.var 2)) (.var 0)) (.var 0)) (.var 2))
def m0 : MTm := (.free (.free (.opq (.free (.var 1) (.free (.opq (.var 1) (.var 2)) (.var 1))) (.var 2)) (.var 0)) (.var 0))
def m1 : MTm := (.var 2)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.node (.node (.var 1) (.var 2)) (.var 1))) (.var 2))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clash, .split 1 [false], .clash, .clash, .br [false, true], .clash, .split 1 [false], .clash, .clash, .clash, .split 1 [false], .clash, .clash, .split 1 [false], .clash, .clash, .br [false, true], .split 3 [false], .clash, .clash, .split 1 [false], .clash, .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y (f (f y z) y)) z) x) x) z :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0008

/-!
## dev0009
Law as stored: x = (y*(((z*z)*(y*(x*y)))*x))*y
Program (stored text, orientation law): S(x,y,h1) & S(y,h1,h2) & S(<z,z>,h2,h3) => C(<y,<h3,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[9] (id dev0009, kind archive)
-/
namespace Cert_dev0009

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.node (.var 2) (.var 2)), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 2)) (.node (.var 1) (.node (.var 0) (.var 1)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.free (.var 2) (.var 2)) (.opq (.var 1) (.opq (.var 0) (.var 1)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.node (.var 2) (.var 2)) (.node (.var 1) (.node (.var 0) (.var 1))))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clash, .clash, .split 0 [false], .split 0 [false], .clash, .clash, .split 0 [false], .clash, .clash, .clash, .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .clash, .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .clash, .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash, .clash, .split 0 [false], .split 0 [false], .split 0 [false], .clash, .clash, .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z z) (f y (f x y))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0009

/-!
## dev0010
Law as stored: x = y*(x*((x*z)*(y*(z*(x*z)))))
Program (stored text, orientation law): S(x,z,h1) & S(x,z,h2) => C(y,<x,<h1,<y,<z,h2>>>>,x)
Provenance: runs8/clause/rows_clause.json[10] (id dev0010, kind archive)
-/
namespace Cert_dev0010

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.var 3) (.node (.var 1) (.node (.var 2) (.var 4))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 0) (.var 2)) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 2)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.opq (.var 0) (.var 2)) (.free (.var 1) (.free (.var 2) (.opq (.var 0) (.var 2))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .clash, .split 1 [false], .clash, .clash, .clash, .split 1 [false], .clash, .clash, .clash, .br [true, false], .clash, .clash, .split 0 [false], .clash, .clash, .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f x z) (f y (f z (f x z))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0010

/-!
## dev0012
Law as stored: x = (y*(((z*x)*x)*y))*((x*x)*y)
Program (stored text, orientation law): S(z,x,h1) & S(h1,x,h2) => C(<y,<h2,y>>,<<x,x>,y>,x)
Provenance: runs8/clause/rows_clause.json[12] (id dev0012, kind archive)
-/
namespace Cert_dev0012

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 3), (.var 0), (.var 4))], head := ((.node (.var 1) (.node (.var 4) (.var 1))), (.node (.node (.var 0) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 2) (.var 0)) (.var 0)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.opq (.opq (.var 2) (.var 0)) (.var 0)) (.var 1)))
def m1 : MTm := (.free (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 0))))]
def I : List Ins := [.br [false, false], .br [false, true], .clash, .clash, .clash, .clash, .split 1 [false], .split 0 [false], .clash, .clash, .clash, .br [false, true], .split 0 [false], .split 0 [true], .clash, .split 1 [false], .split 0 [false], .clash, .clash, .clash, .split 0 [false], .clash, .clash, .clash, .clash, .clash, .split 1 [true], .clash, .split 2 [false], .split 1 [false], .split 0 [false], .clash, .clash, .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f z x) x) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0012

/-!
## dev0013
Law as stored: x = (y*(x*x))*((y*(z*(y*w)))*y)
Program (stored text, orientation law): S(y,w,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[13] (id dev0013, kind archive)
-/
namespace Cert_dev0013

def P : Program := [{ prem := [((.var 1), (.var 3), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 6) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 3)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 2) (.opq (.var 1) (.var 3)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 3)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 3))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 3))))))]
def I : List Ins := [.split 2 [false], .clash, .clash, .split 2 [false], .clash, .clash, .br [false, false], .br [false, false], .br [false, true], .clash, .clash, .br [false, false], .clash, .clash, .br [false, false], .br [false, false], .clash, .clash, .br [false, false], .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f y (f z (f y w))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0013

/-!
## dev0014
Law as stored: x = (y*(((x*z)*x)*y))*((x*x)*y)
Program (stored text, orientation law): S(x,z,h1) & S(<x,x>,y,h2) => C(<y,<<h1,x>,y>>,h2,x)
Provenance: runs8/clause/rows_clause.json[14] (id dev0014, kind archive)
-/
namespace Cert_dev0014

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.node (.var 0) (.var 0)), (.var 1), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 0)) (.var 1))), (.var 4), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 2)) (.var 0)) (.var 1))) (.node (.node (.var 0) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 0) (.var 2)) (.var 0)) (.var 1)))
def m1 : MTm := (.opq (.free (.var 0) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 0)) (.var 1))))]
def I : List Ins := [.br [false, false], .split 1 [false], .clash, .clash, .clash, .split 1 [false], .clash, .clash, .split 1 [false], .clash, .clash, .br [false, true], .clash, .split 1 [false], .clash, .clash, .clash, .split 1 [false], .clash, .clash, .split 1 [false], .clash, .clash, .br [false, true], .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f x z) x) y)) (f (f x x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0014

/-!
## dev0015
Law as stored: x = (y*(x*x))*((y*(z*(w*x)))*y)
Program (stored text, orientation law): S(w,x,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<y,<x,x>>,<h3,y>,x)
Provenance: runs8/clause/rows_clause.json[15] (id dev0015, kind archive)
-/
namespace Cert_dev0015

def P : Program := [{ prem := [((.var 3), (.var 0), (.var 4)), ((.var 2), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 6) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 0)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 2) (.opq (.var 3) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 3) (.var 0))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 3) (.var 0))))))]
def I : List Ins := [.split 2 [false], .clash, .clash, .split 2 [false], .clash, .clash, .br [false, false], .br [false, false], .br [false, false], .clash, .clash, .br [false, false], .clash, .clash, .br [false, false], .br [false, false], .clash, .clash, .br [false, false], .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f x x)) (f (f y (f z (f w x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0015

/-!
## dev0016
Law as stored: x = (((y*x)*z)*w)*(x*(w*(w*w)))
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) & S(h2,w,h3) => C(h3,<x,<w,<w,w>>>,x)
Provenance: runs8/clause/rows_clause.json[16] (id dev0016, kind archive)
-/
namespace Cert_dev0016

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 4)), ((.var 4), (.var 2), (.var 5)), ((.var 5), (.var 3), (.var 6))], head := ((.var 6), (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 3)) (.node (.var 0) (.node (.var 3) (.node (.var 3) (.var 3)))))
def m0 : MTm := (.opq (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.var 3))
def m1 : MTm := (.free (.var 0) (.free (.var 3) (.free (.var 3) (.var 3))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2)))), (.var (.opq (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.var 3))))]
def I : List Ins := [.nobr, .nobr, .nobr, .split 2 [false], .clash, .clash, .split 2 [false], .clash, .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f y x) z) w) (f x (f w (f w w))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0016

/-!
## dev0017
Law as stored: x = (y*((((z*y)*(z*x))*y)*x))*y
Program (stored text, orientation law): S(z,y,h1) & S(z,x,h2) & S(<h1,h2>,y,h3) => C(<y,<h3,x>>,y,x)
Provenance: runs8/clause/rows_clause.json[17] (id dev0017, kind archive)
-/
namespace Cert_dev0017

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3)), ((.var 2), (.var 0), (.var 4)), ((.node (.var 3) (.var 4)), (.var 1), (.var 5))], head := ((.node (.var 1) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 2) (.var 1)) (.node (.var 2) (.var 0))) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.opq (.free (.opq (.var 2) (.var 1)) (.opq (.var 2) (.var 0))) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.node (.var 2) (.var 1)) (.node (.var 2) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .br [false, true], .clash, .clash, .clash, .clash, .br [false, true], .clash, .clash, .clash, .br [false, false], .clash, .br [false, false], .clash, .clash, .clash, .split 5 [false], .clash, .split 3 [false], .clash, .split 3 [false], .clash, .clash, .clash, .br [false, true], .split 2 [true], .clash, .split 3 [false], .clash, .split 3 [false], .split 2 [false], .clash, .split 0 [false], .clash, .split 0 [false], .clash, .clash, .clash, .clash, .split 2 [true], .clash, .split 3 [false], .clash, .split 3 [false], .split 2 [false], .clash, .split 0 [false], .clash, .split 0 [false], .clash, .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f z y) (f z x)) y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0017

/-!
## dev0018
Law as stored: x = ((((y*z)*y)*y)*x)*(y*(y*w))
Program (stored text, orientation law): S(y,z,h1) & S(y,w,h2) & S(y,h2,h3) => C(<<<h1,y>,y>,x>,h3,x)
Provenance: runs8/clause/rows_clause.json[18] (id dev0018, kind archive)
-/
namespace Cert_dev0018

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 1), (.var 3), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 4) (.var 1)) (.var 1)) (.var 0)), (.var 6), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 1) (.var 3))))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.opq (.var 1) (.var 3)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 3)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 3)))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clash, .clash, .split 2 [false], .split 0 [false], .clash, .clash, .clash, .split 0 [false], .clash, .clash, .br [false, false], .br [false, true], .split 2 [false], .clash, .clash, .br [false, false], .split 2 [false], .split 1 [false], .clash, .clash, .clash, .split 2 [false], .split 1 [false], .clash, .clash, .clash, .clash, .br [false, false], .br [false, true], .split 2 [false], .clash, .clash, .br [false, false]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y z) y) y) x) (f y (f y w)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_dev0018

/-!
## dev0019
Law as stored: x = y*((x*y)*(x*(y*(z*(x*z)))))
Program (stored text, orientation law): S(x,y,h1) & S(x,z,h2) => C(y,<h1,<x,<y,<z,h2>>>>,x)
Provenance: runs8/clause/rows_clause.json[19] (id dev0019, kind archive)
-/
namespace Cert_dev0019

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 0), (.var 2), (.var 4))], head := ((.var 1), (.node (.var 3) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.var 4))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.var 1)) (.node (.var 0) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 2)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.opq (.var 0) (.var 1)) (.free (.var 0) (.free (.var 1) (.free (.var 2) (.opq (.var 0) (.var 2))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .split 0 [false], .split 0 [false], .clash, .clash, .clash, .split 1 [false], .clash, .clash, .split 0 [false], .clash, .clash, .clash, .split 0 [false], .clash, .clash, .split 1 [false], .clash, .clash, .split 0 [false], .clash, .clash, .br [false, false], .clash, .split 0 [false], .clash, .clash, .split 0 [false], .clash, .clash, .split 0 [false], .clash, .clash, .clash, .split 0 [false], .clash, .clash, .split 0 [false], .clash, .clash, .split 0 [false], .clash, .clash]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x y) (f x (f y (f z (f x z))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_dev0019

#print axioms Cert_dev0000.model
#print axioms Cert_dev0001.model
#print axioms Cert_dev0003.model
#print axioms Cert_dev0004.model
#print axioms Cert_dev0005.model
#print axioms Cert_dev0007.model
#print axioms Cert_dev0008.model
#print axioms Cert_dev0009.model
#print axioms Cert_dev0010.model
#print axioms Cert_dev0012.model
#print axioms Cert_dev0013.model
#print axioms Cert_dev0014.model
#print axioms Cert_dev0015.model
#print axioms Cert_dev0016.model
#print axioms Cert_dev0017.model
#print axioms Cert_dev0018.model
#print axioms Cert_dev0019.model

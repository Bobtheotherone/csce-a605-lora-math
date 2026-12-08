import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_145444_048
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H3889
Law as stored: x = y*(y*(y*((x*(y*x))*(z*y))))
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) => C(y,<y,<y,<<x,h1>,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:3880 (id H3889, kind mask)
-/
namespace Cert_H3889

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.var 3)) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 0))) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 1) (.free (.free (.var 0) (.opq (.var 1) (.var 0))) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .br [false, false], .clash, .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7], .clashSub [1, 2, 3, 7, 8], .clashSub [0, 1, 2, 4], .br [false, false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [1, 2, 3, 5, 7, 8], .clashSub [0, 1, 2, 4, 5, 7, 8], .clashSub [1, 2, 3, 5, 6, 8, 9], .clashSub [1, 2, 3, 7, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f y (f (f x (f y x)) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3889

/-!
## H3893
Law as stored: x = (y*y)*((x*((z*(y*x))*y))*y)
Program (stored text, orientation law): S(y,x,h1) & S(z,h1,h2) => C(<y,y>,<<x,<h2,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3884 (id H3893, kind mask)
-/
namespace Cert_H3893

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.node (.var 4) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 1) (.var 0))) (.var 1))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.opq (.var 1) (.var 0))) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 2, 3, 6, 7], .br [false, false], .clashSub [1, 4], .clashSub [0, 6], .clashSub [1, 6], .clashSub [1, 6], .clashSub [0, 8], .clashSub [1, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f (f z (f y x)) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3893

/-!
## H3910
Law as stored: x = ((y*y)*((x*((z*w)*(w*z)))*x))*y
Program (stored text, orientation law): S(z,w,h1) & S(w,z,h2) & S(x,<h1,h2>,h3) => C(<<y,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3901 (id H3910, kind mask)
-/
namespace Cert_H3910

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 3), (.var 2), (.var 5)), ((.var 0), (.node (.var 4) (.var 5)), (.var 6))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 6) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 2) (.var 3)) (.node (.var 3) (.var 2)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.free (.opq (.var 2) (.var 3)) (.opq (.var 3) (.var 2)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 3) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.node (.var 2) (.var 3)) (.node (.var 3) (.var 2))))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 8], .clashSub [0, 2, 3, 10], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 10], .clashSub [0, 2, 3, 12], .split 2 [false], .split 4 [false], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 2, 3, 4, 7, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 10], .clashSub [0, 2, 3, 12], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 12], .clashSub [0, 2, 3, 14], .br [false, true], .clashSub [0, 1, 2, 3, 4], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 10], .clashSub [0, 2, 3, 12], .clashSub [0, 1, 2, 3], .split 2 [false], .clashSub [0, 1, 12], .clashSub [0, 2, 3, 14], .clashSub [1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y y) (f (f x (f (f z w) (f w z))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H3910

/-!
## H3912
Law as stored: x = y*((x*((y*y)*y))*(y*(z*y)))
Program (stored text, orientation law): S(z,y,h1) => C(y,<<x,<<y,y>,y>>,<y,h1>>,x)
Provenance: runs8/sweep/clause.jsonl:3903 (id H3912, kind mask)
-/
namespace Cert_H3912

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.var 1))) (.node (.var 1) (.var 3))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 1)) (.var 1))) (.node (.var 1) (.node (.var 2) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.var 1) (.var 1)) (.var 1))) (.free (.var 1) (.opq (.var 2) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .clash, .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y y) y)) (f y (f z y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3912

/-!
## H3914
Law as stored: x = ((((y*z)*y)*y)*((x*(y*y))*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(x,<y,y>,h2) => C(<<<h1,y>,y>,<h2,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3905 (id H3914, kind mask)
-/
namespace Cert_H3914

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 0), (.node (.var 1) (.var 1)), (.var 4))], head := ((.node (.node (.node (.var 3) (.var 1)) (.var 1)) (.node (.var 4) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.var 1)) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.var 1)) (.free (.opq (.var 0) (.free (.var 1) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 0) (.node (.var 1) (.var 1)))))]
def I : List Ins := [.br [false, false], .clash, .clash, .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 5, 6, 7, 8], .clashSub [0, 1, 2, 3], .clashSub [0, 7, 8, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) y) (f (f x (f y y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3914

/-!
## H3926
Law as stored: x = ((((y*z)*y)*((y*y)*x))*x)*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,y>,<<y,y>,x>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3917 (id H3926, kind mask)
-/
namespace Cert_H3926

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.var 1)) (.free (.free (.var 1) (.var 1)) (.var 0))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 2], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 4, 5, 6], .clashSub [0, 2, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) y) (f (f y y) x)) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3926

/-!
## H3933
Law as stored: x = ((y*y)*((x*((y*(z*x))*y))*x))*y
Program (stored text, orientation law): S(z,x,h1) & S(y,h1,h2) & S(x,<h2,y>,h3) => C(<<y,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:3924 (id H3933, kind mask)
-/
namespace Cert_H3933

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.node (.var 4) (.var 1)), (.var 5))], head := ((.node (.node (.var 1) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 1))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.var 1)) (.free (.opq (.var 0) (.free (.opq (.var 1) (.opq (.var 2) (.var 0))) (.var 1))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 0))))), (.var (.opq (.node (.var 0) (.node (.node (.var 1) (.node (.var 2) (.var 0))) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 1, 2], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 7], .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 9], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 11], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 6, 11], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 4, 5, 6, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y y) (f (f x (f (f y (f z x)) y)) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3933

/-!
## H3948
Law as stored: x = (((((y*y)*z)*(y*y))*y)*x)*y
Program (stored text, orientation law): S(<y,y>,z,h1) => C(<<<h1,<y,y>>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:3938 (id H3948, kind mask)
-/
namespace Cert_H3948

def P : Program := [{ prem := [((.node (.var 1) (.var 1)), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 1)) (.var 2)) (.node (.var 1) (.var 1))) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.free (.var 1) (.var 1)) (.var 2)) (.free (.var 1) (.var 1))) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1], .clashSub [0, 3, 4], .clashSub [0, 1, 2, 4, 5], .split 0 [false], .clashSub [0, 1, 3, 4, 6], .clashSub [0, 3, 5, 6, 9], .clashSub [0, 1], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y y) z) (f y y)) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3948

/-!
## H3949
Law as stored: x = ((((y*x)*z)*((y*y)*x))*(x*y))*y
Program (stored text, orientation law): S(y,x,h1) & S(h1,z,h2) & S(x,y,h3) => C(<<h2,<<y,y>,x>>,h3>,y,x)
Provenance: runs8/sweep/clause.jsonl:3939 (id H3949, kind mask)
-/
namespace Cert_H3949

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 2), (.var 4)), ((.var 0), (.var 1), (.var 5))], head := ((.node (.node (.var 4) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 5)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.var 2)) (.node (.node (.var 1) (.var 1)) (.var 0))) (.node (.var 0) (.var 1))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.opq (.var 1) (.var 0)) (.var 2)) (.free (.free (.var 1) (.var 1)) (.var 0))) (.opq (.var 0) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 2)))), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 7, 10, 11], .split 1 [false], .clashSub [0, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 10, 11, 12, 13, 14], .clashSub [0, 2, 3, 7, 8, 9, 10, 12, 15, 16], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 11, 12], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5, 7], .br [false, true], .clashSub [0, 1, 2, 3, 6, 7, 9], .split 5 [false], .clashSub [0, 2, 3, 8, 10], .clashSub [0, 2, 4, 5, 10, 12], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5, 6], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 8, 9, 10], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 6, 7, 8, 11, 12, 13], .clashSub [0, 2, 3, 5, 6, 7, 8, 9, 10, 13, 14, 15], .split 1 [false], .clashSub [0, 4, 5, 6, 7, 8], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10], .clashSub [1, 2, 8, 9], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .br [false, true], .clashSub [0, 1, 2, 3, 6, 7, 9, 10], .clashSub [1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y x) z) (f (f y y) x)) (f x y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3949

/-!
## H3952
Law as stored: x = y*(x*(y*((z*(x*y))*y)))
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) & S(h2,y,h3) => C(y,<x,<y,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:3942 (id H3952, kind mask)
-/
namespace Cert_H3952

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 5))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 2) (.opq (.var 0) (.var 1))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.node (.var 2) (.node (.var 0) (.var 1))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clash, .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 8], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 11, 12, 13, 14, 16, 17], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 7, 13, 14, 15, 16, 18, 19], .clashSub [0, 1, 4, 5, 6, 8, 9, 15, 16, 17, 18, 20, 21], .clashSub [0, 1, 4, 5, 11, 12, 13, 14, 16, 17], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12], .split 0 [false], .split 0 [false], .split 0 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 6, 9, 10], .clashSub [1, 2, 3, 4, 5, 8, 11, 12], .clashSub [0, 1, 3, 4], .split 0 [false], .split 2 [false], .clashSub [0, 1, 3, 4, 5, 8, 11, 12], .clashSub [1, 2, 3, 5, 6, 7, 10, 13, 14], .split 0 [false], .split 0 [true], .split 0 [false], .clashSub [0, 1, 2, 11, 12, 13, 15, 16], .clashSub [1, 2, 5, 6, 9, 10, 11, 14, 17, 18], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 11, 12, 13, 15, 16, 17, 19, 20], .clashSub [0, 1, 3, 4], .split 0 [false], .clashSub [0, 2, 3, 4, 6, 8, 9, 10, 13, 14, 15, 17, 18, 19, 21, 22], .clashSub [0, 1, 4, 5, 6, 8, 10, 11, 12, 15, 16, 17, 19, 20, 21, 23, 24], .clashSub [0, 1, 4, 6, 7, 8, 11, 12, 13, 15, 16, 17, 19, 20], .clashSub [0, 1, 3, 4, 7, 8, 9, 11, 12, 13, 15, 16], .split 2 [false], .split 3 [false], .split 1 [false], .clashSub [0, 1, 3, 4, 8, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6, 7, 8, 11, 14, 15], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 16, 17], .clashSub [1, 2, 4, 5, 9, 12, 13], .clashSub [0, 1, 3, 4, 7, 8, 9, 11, 12], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 4], .clash, .br [false, false], .clashSub [0, 1, 2], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 9, 10], .clashSub [1, 2, 4, 5, 6, 7, 9, 10, 12], .clashSub [0, 1, 2, 4], .split 0 [false], .split 2 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 9], .clashSub [0, 1, 3, 5], .split 0 [false], .clashSub [0, 2, 3, 5, 7, 8, 9, 11], .clashSub [0, 1, 4, 5, 7, 9, 10, 11, 13], .clashSub [0, 1, 8, 9, 10, 12, 13, 15], .clashSub [0, 1, 4, 5, 6, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f z (f x y)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3952

/-!
## H3953
Law as stored: x = y*((x*((y*z)*((y*y)*x)))*y)
Program (stored text, orientation law): S(y,z,h1) & S(<y,y>,x,h2) & S(h1,h2,h3) => C(y,<<x,h3>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3943 (id H3953, kind mask)
-/
namespace Cert_H3953

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.node (.var 1) (.var 1)), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.var 1)) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 1) (.var 2)) (.opq (.free (.var 1) (.var 1)) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 1)) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.node (.var 1) (.var 1)) (.var 0)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 6], .split 1 [false], .split 1 [false], .clashSub [0, 1, 4, 5, 6], .clashSub [1, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 4, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8, 9], .clashSub [0, 1], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .split 4 [false], .split 4 [false], .clashSub [0, 1, 6, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 8, 9, 10], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 3, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6, 7], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f y z) (f (f y y) x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3953

/-!
## H3976
Law as stored: x = (y*(z*(y*y)))*(((x*y)*x)*y)
Program (stored text, orientation law): S(x,y,h1) => C(<y,<z,<y,y>>>,<<h1,x>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3966 (id H3976, kind mask)
-/
namespace Cert_H3976

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3))], head := ((.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 1)))), (.node (.node (.var 3) (.var 0)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 2) (.node (.var 1) (.var 1)))) (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.var 1)))
def m0 : MTm := (.free (.var 1) (.free (.var 2) (.free (.var 1) (.var 1))))
def m1 : MTm := (.free (.free (.opq (.var 0) (.var 1)) (.var 0)) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1))))]
def I : List Ins := [.clash, .split 0 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .clash, .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 2, 3], .split 0 [false], .clashSub [0, 2, 4], .clashSub [0, 1, 4, 6], .clashSub [0, 1, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f z (f y y))) (f (f (f x y) x) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3976

/-!
## H3980
Law as stored: x = y*((x*((z*(y*y))*(y*x)))*y)
Program (stored text, orientation law): S(y,x,h1) & S(<z,<y,y>>,h1,h2) => C(y,<<x,h2>,y>,x)
Provenance: runs8/sweep/clause.jsonl:3970 (id H3980, kind mask)
-/
namespace Cert_H3980

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.node (.var 2) (.node (.var 1) (.var 1))), (.var 3), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.var 4)) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.node (.var 1) (.var 0)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.free (.var 2) (.free (.var 1) (.var 1))) (.opq (.var 1) (.var 0)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.node (.var 1) (.var 0)))))]
def I : List Ins := [.clash, .split 0 [false], .split 0 [false], .clashSub [0, 3, 4], .clashSub [0, 1, 3, 5, 6], .clashSub [0, 1, 4, 5], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 5, 6], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5, 6, 7], .clashSub [0, 1, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 4, 5, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 5, 6], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f (f z (f y y)) (f y x))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3980

/-!
## H3982
Law as stored: x = (y*(x*x))*((y*(y*z))*(y*y))
Program (stored text, orientation law): S(y,z,h1) & S(y,h1,h2) => C(<y,<x,x>>,<h2,<y,y>>,x)
Provenance: runs8/sweep/clause.jsonl:3972 (id H3982, kind mask)
-/
namespace Cert_H3982

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 3), (.var 4))], head := ((.node (.var 1) (.node (.var 0) (.var 0))), (.node (.var 4) (.node (.var 1) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.var 0) (.var 0))) (.node (.node (.var 1) (.node (.var 1) (.var 2))) (.node (.var 1) (.var 1))))
def m0 : MTm := (.free (.var 1) (.free (.var 0) (.var 0)))
def m1 : MTm := (.free (.opq (.var 1) (.opq (.var 1) (.var 2))) (.free (.var 1) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 2)))))]
def I : List Ins := [.split 1 [false], .clash, .clashSub [0, 2, 3, 4], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 2, 4, 5], .nobr, .nobr, .split 1 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4], .split 1 [false], .split 0 [false], .clashSub [0, 1, 3, 4], .clashSub [0, 2, 3, 5, 6], .clashSub [0, 2, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f x x)) (f (f y (f y z)) (f y y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H3982

#print axioms Cert_H3889.model
#print axioms Cert_H3893.model
#print axioms Cert_H3910.model
#print axioms Cert_H3912.model
#print axioms Cert_H3914.model
#print axioms Cert_H3926.model
#print axioms Cert_H3933.model
#print axioms Cert_H3948.model
#print axioms Cert_H3949.model
#print axioms Cert_H3952.model
#print axioms Cert_H3953.model
#print axioms Cert_H3976.model
#print axioms Cert_H3980.model
#print axioms Cert_H3982.model

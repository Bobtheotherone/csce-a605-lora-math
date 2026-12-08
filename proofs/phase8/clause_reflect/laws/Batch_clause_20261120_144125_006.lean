import ClauseReflect
open ClauseReflect

/-!
# clause batch Batch_clause_20261120_144125_006
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## H0381
Law as stored: x = y*((x*((z*x)*x))*((y*y)*(w*y)))
Program (stored text, orientation law): S(z,x,h1) & S(h1,x,h2) & S(w,y,h3) => C(y,<<x,h2>,<<y,y>,h3>>,x)
Provenance: runs8/sweep/clause.jsonl:427 (id H0381, kind mask)
-/
namespace Cert_H0381

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 4)), ((.var 4), (.var 0), (.var 5)), ((.var 3), (.var 1), (.var 6))], head := ((.var 1), (.node (.node (.var 0) (.var 5)) (.node (.node (.var 1) (.var 1)) (.var 6))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.var 0)) (.var 0))) (.node (.node (.var 1) (.var 1)) (.node (.var 3) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.opq (.var 2) (.var 0)) (.var 0))) (.free (.free (.var 1) (.var 1)) (.opq (.var 3) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.var 0)))), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 5], .clashSub [1, 2, 4, 5, 7], .clashSub [0, 1, 2, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 7], .clashSub [1, 2, 4, 5, 9], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 5], .clashSub [1, 2, 4, 5, 7], .clashSub [0, 1, 2, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 7], .clashSub [1, 2, 4, 5, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .br [false, false], .clashSub [0, 1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 5], .clashSub [1, 2, 4, 5, 7], .clashSub [0, 1, 2, 4, 5], .split 1 [false], .clashSub [0, 2, 3, 7], .clashSub [1, 2, 4, 5, 9]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f z x) x)) (f (f y y) (f w y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0381

/-!
## H0387
Law as stored: x = (y*(((y*y)*((x*y)*z))*(x*x)))*y
Program (stored text, orientation law): S(x,y,h1) & S(h1,z,h2) => C(<y,<<<y,y>,h2>,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:432 (id H0387, kind mask)
-/
namespace Cert_H0387

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 2), (.var 4))], head := ((.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.var 4)) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.var 1)) (.var 2))) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.var 1) (.var 1)) (.opq (.opq (.var 0) (.var 1)) (.var 2))) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 2))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .clashSub [0, 4], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 7], .clashSub [0, 6], .clashSub [0, 1], .clashSub [0, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 4, 9], .br [false, false], .clashSub [0, 6], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 6, 7, 8], .clashSub [0, 1, 2, 4, 9], .clashSub [0, 8], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 8, 9, 10], .clashSub [0, 1, 2, 4, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y y) (f (f x y) z)) (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0387

/-!
## H0396
Law as stored: x = y*(y*(x*(((y*(x*y))*y)*(z*y))))
Program (stored text, orientation law): S(x,y,h1) & S(z,y,h2) => C(y,<y,<x,<<<y,h1>,y>,h2>>>,x)
Provenance: runs8/sweep/clause.jsonl:441 (id H0396, kind mask)
-/
namespace Cert_H0396

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 1) (.var 3)) (.var 1)) (.var 4)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 1) (.node (.var 0) (.var 1))) (.var 1)) (.node (.var 2) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.free (.free (.var 1) (.opq (.var 0) (.var 1))) (.var 1)) (.opq (.var 2) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2, 3], .clashSub [1, 2, 3, 4], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 1, 2, 4, 5], .clashSub [1, 2, 3, 5, 6], .clashSub [0, 1, 2, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f (f y (f x y)) y) (f z y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0396

/-!
## H0398
Law as stored: x = y*((x*(z*x))*(((y*y)*y)*y))
Program (stored text, orientation law): S(z,x,h1) => C(y,<<x,h1>,<<<y,y>,y>,y>>,x)
Provenance: runs8/sweep/clause.jsonl:443 (id H0398, kind mask)
-/
namespace Cert_H0398

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 3))], head := ((.var 1), (.node (.node (.var 0) (.var 3)) (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 1))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 2) (.var 0))) (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.opq (.var 2) (.var 0))) (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 0))))]
def I : List Ins := [.br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 4], .clashSub [0, 1], .clashSub [0, 1, 2], .clashSub [0, 1, 2], .split 0 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f z x)) (f (f (f y y) y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0398

/-!
## H0402
Law as stored: x = (y*(((y*x)*(y*((x*x)*z)))*x))*y
Program (stored text, orientation law): S(y,x,h1) & S(y,<<x,x>,z>,h2) => C(<y,<<h1,h2>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:447 (id H0402, kind mask)
-/
namespace Cert_H0402

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.node (.node (.var 0) (.var 0)) (.var 2)), (.var 4))], head := ((.node (.var 1) (.node (.node (.var 3) (.var 4)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 0)) (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 2)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 1) (.var 0)) (.opq (.var 1) (.free (.free (.var 0) (.var 0)) (.var 2)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.node (.var 0) (.var 0)) (.var 2)))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .br [false, false], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 6], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2, 3, 7], .clashSub [0, 1, 2, 8], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 1], .split 0 [false], .clashSub [0, 1, 3], .split 0 [false], .clashSub [0, 4, 6], .clashSub [0, 1, 3, 5, 6, 8], .br [false, true], .clashSub [0, 1, 2, 5, 6], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 6, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 10, 11], .clashSub [0, 1, 2, 8, 9], .clashSub [1, 2, 3, 4, 6, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y x) (f y (f (f x x) z))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0402

/-!
## H0403
Law as stored: x = y*(y*(x*(((y*z)*y)*(y*(y*y)))))
Program (stored text, orientation law): S(y,z,h1) & S(h1,y,h2) => C(y,<y,<x,<h2,<y,<y,y>>>>>,x)
Provenance: runs8/sweep/clause.jsonl:448 (id H0403, kind mask)
-/
namespace Cert_H0403

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 4) (.node (.var 1) (.node (.var 1) (.var 1)))))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 1) (.var 2)) (.var 1)) (.node (.var 1) (.node (.var 1) (.var 1)))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.opq (.var 1) (.var 2)) (.var 1)) (.free (.var 1) (.free (.var 1) (.var 1))))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1))))]
def I : List Ins := [.nobr, .nobr, .clash, .clashSub [1, 2], .clashSub [1, 2, 3], .split 1 [false], .clashSub [0, 2, 3, 4, 5], .clashSub [1, 2, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f (f y z) y) (f y (f y y))))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0403

/-!
## H0404
Law as stored: x = ((((y*(x*(z*w)))*y)*y)*x)*y
Program (stored text, orientation law): S(z,w,h1) & S(x,h1,h2) & S(y,h2,h3) => C(<<<h3,y>,y>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:449 (id H0404, kind mask)
-/
namespace Cert_H0404

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.node (.var 6) (.var 1)) (.var 1)) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 3)))) (.var 1)) (.var 1)) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.opq (.var 0) (.opq (.var 2) (.var 3)))) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 3))))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 3))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 5, 6], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f (f (f y (f x (f z w))) y) y) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0404

/-!
## H0405
Law as stored: x = ((y*(y*((y*(y*x))*z)))*x)*y
Program (stored text, orientation law): S(y,x,h1) & S(y,h1,h2) & S(h2,z,h3) => C(<<y,<y,h3>>,x>,y,x)
Provenance: runs8/sweep/clause.jsonl:450 (id H0405, kind mask)
-/
namespace Cert_H0405

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 4), (.var 2), (.var 5))], head := ((.node (.node (.var 1) (.node (.var 1) (.var 5))) (.var 0)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 1) (.node (.node (.var 1) (.node (.var 1) (.var 0))) (.var 2)))) (.var 0)) (.var 1))
def m0 : MTm := (.free (.free (.var 1) (.free (.var 1) (.opq (.opq (.var 1) (.opq (.var 1) (.var 0))) (.var 2)))) (.var 0))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 1) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.node (.var 1) (.node (.var 1) (.var 0))) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 5, 6], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7], .clashSub [0, 2, 3, 4, 6, 8, 9], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 6, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 7, 8], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 6, 7, 8], .clashSub [0, 2, 3, 4, 6, 8, 9, 10], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 6, 7, 8], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2], .clashSub [0, 2, 6, 7, 8, 9], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 9], .clashSub [0, 1, 2], .clashSub [0, 2, 8, 9, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f y (f y (f (f y (f y x)) z))) x) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0405

/-!
## H0411
Law as stored: x = y*(x*((y*(z*(x*y)))*(y*y)))
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) => C(y,<x,<<y,h2>,<y,y>>>,x)
Provenance: runs8/sweep/clause.jsonl:456 (id H0411, kind mask)
-/
namespace Cert_H0411

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4))], head := ((.var 1), (.node (.var 0) (.node (.node (.var 1) (.var 4)) (.node (.var 1) (.var 1)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 1)))) (.node (.var 1) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.free (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 1)))) (.free (.var 1) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .clashSub [0, 1], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 7], .split 2 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3, 4, 5, 6, 8, 9], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [1, 2, 3, 5, 6, 7, 8], .clashSub [0, 1, 4, 5, 6, 7], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 9, 10]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f (f y (f z (f x y))) (f y y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0411

/-!
## H0418
Law as stored: x = (((y*(x*y))*y)*((x*z)*x))*y
Program (stored text, orientation law): S(x,y,h1) & S(y,h1,h2) & S(x,z,h3) => C(<<h2,y>,<h3,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:462 (id H0418, kind mask)
-/
namespace Cert_H0418

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 1), (.var 3), (.var 4)), ((.var 0), (.var 2), (.var 5))], head := ((.node (.node (.var 4) (.var 1)) (.node (.var 5) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.var 0) (.var 1))) (.var 1)) (.node (.node (.var 0) (.var 2)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.var 0) (.var 1))) (.var 1)) (.free (.opq (.var 0) (.var 2)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.var 0) (.var 2))))]
def I : List Ins := [.br [false, false], .br [false, true], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clash, .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5, 6, 7], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7, 8, 9], .clashSub [0, 1, 2, 3], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 4, 5, 6, 9, 10], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 6, 7, 8, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f x y)) y) (f (f x z) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0418

/-!
## H0422
Law as stored: x = (((((y*x)*(z*y))*y)*y)*x)*(y*y)
Program (stored text, orientation law): S(y,x,h1) & S(z,y,h2) => C(<<<<h1,h2>,y>,y>,x>,<y,y>,x)
Provenance: runs8/sweep/clause.jsonl:466 (id H0422, kind mask)
-/
namespace Cert_H0422

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 2), (.var 1), (.var 4))], head := ((.node (.node (.node (.node (.var 3) (.var 4)) (.var 1)) (.var 1)) (.var 0)), (.node (.var 1) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.node (.var 1) (.var 0)) (.node (.var 2) (.var 1))) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.var 1)))
def m0 : MTm := (.free (.free (.free (.free (.opq (.var 1) (.var 0)) (.opq (.var 2) (.var 1))) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.free (.var 1) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .clash, .split 0 [false], .clashSub [0, 1, 3, 4, 5], .clashSub [0, 1, 3, 5, 6, 7], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 4, 5], .split 0 [true], .clashSub [0, 1, 3, 6, 7], .split 0 [false], .clashSub [0, 1, 3, 4, 6, 9, 10], .clashSub [1, 3, 5, 6, 8, 11, 12], .split 0 [false], .clashSub [0, 1, 3, 4, 8], .clashSub [0, 2, 3, 4, 5, 6, 10], .split 0 [false], .clashSub [0, 1, 3, 4, 5, 9], .clashSub [0, 2, 3, 5, 6, 7, 11], .clashSub [0, 1], .br [false, true], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 2, 3, 4, 5, 6], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1], .split 2 [false], .clashSub [0, 3, 5], .clashSub [1, 5, 7]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f (f y x) (f z y)) y) y) x) (f y y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0422

/-!
## H0427
Law as stored: x = (y*(((y*x)*((y*y)*z))*(x*x)))*y
Program (stored text, orientation law): S(y,x,h1) => C(<y,<<h1,<<y,y>,z>>,<x,x>>>,y,x)
Provenance: runs8/sweep/clause.jsonl:471 (id H0427, kind mask)
-/
namespace Cert_H0427

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3))], head := ((.node (.var 1) (.node (.node (.var 3) (.node (.node (.var 1) (.var 1)) (.var 2))) (.node (.var 0) (.var 0)))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 0)) (.node (.node (.var 1) (.var 1)) (.var 2))) (.node (.var 0) (.var 0)))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 1) (.var 0)) (.free (.free (.var 1) (.var 1)) (.var 2))) (.free (.var 0) (.var 0))))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clashSub [0, 2], .clash, .clashSub [0, 1], .clashSub [0, 3, 4, 5, 6], .clashSub [0, 1, 2, 4, 7], .clashSub [0, 1], .clashSub [0, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1, 2, 4, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y x) (f (f y y) z)) (f x x))) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0427

/-!
## H0429
Law as stored: x = ((((y*z)*(y*y))*x)*y)*y
Program (stored text, orientation law): S(y,z,h1) => C(<<<h1,<y,y>>,x>,y>,y,x)
Provenance: runs8/sweep/clause.jsonl:473 (id H0429, kind mask)
-/
namespace Cert_H0429

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 3) (.node (.var 1) (.var 1))) (.var 0)) (.var 1)), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 1))) (.var 0)) (.var 1)) (.var 1))
def m0 : MTm := (.free (.free (.free (.opq (.var 1) (.var 2)) (.free (.var 1) (.var 1))) (.var 0)) (.var 1))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.br [false, false], .clashSub [0, 1], .clash, .clashSub [0, 2, 3, 4], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 2, 3, 4, 5, 6, 8], .clashSub [0, 1], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5, 6]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f (f y z) (f y y)) x) y) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0429

/-!
## H0428
Law as stored: x = ((y*(x*(z*w)))*((y*y)*x))*y
Program (stored text, orientation law): S(z,w,h1) & S(x,h1,h2) & S(y,h2,h3) => C(<h3,<<y,y>,x>>,y,x)
Provenance: runs8/sweep/clause.jsonl:476 (id H0428, kind mask)
-/
namespace Cert_H0428

def P : Program := [{ prem := [((.var 2), (.var 3), (.var 4)), ((.var 0), (.var 4), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.var 6) (.node (.node (.var 1) (.var 1)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 3)))) (.node (.node (.var 1) (.var 1)) (.var 0))) (.var 1))
def m0 : MTm := (.free (.opq (.var 1) (.opq (.var 0) (.opq (.var 2) (.var 3)))) (.free (.free (.var 1) (.var 1)) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 3)))), (.var (.opq (.node (.var 0) (.node (.var 2) (.var 3))))), (.var (.opq (.node (.var 1) (.node (.var 0) (.node (.var 2) (.var 3))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5], .br [false, false], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 4, 5, 6], .clashSub [0, 1], .split 2 [false], .clashSub [0, 1, 3], .clashSub [0, 2, 3, 5], .clashSub [0, 1, 2, 3, 4, 5]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f (f y (f x (f z w))) (f (f y y) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0428

/-!
## H0435
Law as stored: x = y*((x*((z*(y*y))*(w*y)))*y)
Program (stored text, orientation law): S(w,y,h1) => C(y,<<x,<<z,<y,y>>,h1>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:478 (id H0435, kind mask)
-/
namespace Cert_H0435

def P : Program := [{ prem := [((.var 3), (.var 1), (.var 4))], head := ((.var 1), (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.var 4))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.node (.var 2) (.node (.var 1) (.var 1))) (.node (.var 3) (.var 1)))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.free (.var 2) (.free (.var 1) (.var 1))) (.opq (.var 3) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 3) (.var 1))))]
def I : List Ins := [.clash, .clashSub [1, 2], .br [false, false], .clash, .clashSub [1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [0, 1, 2, 4, 5, 6], .split 0 [false], .clashSub [0, 2, 3, 7, 8], .clashSub [1, 2, 4, 5, 9, 10], .clashSub [0, 1, 2, 3, 7, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f (f x (f (f z (f y y)) (f w y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_H0435

/-!
## H0437
Law as stored: x = y*(x*(y*(((y*z)*(y*x))*y)))
Program (stored text, orientation law): S(y,z,h1) & S(y,x,h2) & S(h1,h2,h3) & S(h3,y,h4) => C(y,<x,<y,h4>>,x)
Provenance: runs8/sweep/clause.jsonl:481 (id H0437, kind mask)
-/
namespace Cert_H0437

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3)), ((.var 1), (.var 0), (.var 4)), ((.var 3), (.var 4), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 6))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 0))) (.var 1)))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.opq (.var 1) (.var 2)) (.opq (.var 1) (.var 0))) (.var 1))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 0))))), (.var (.opq (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.var 0))) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 5], .br [false, true], .clashSub [0, 1, 2], .clash, .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 9], .clashSub [1, 2, 4, 5, 6, 7, 11], .clashSub [1, 2, 3, 7], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 10, 11], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 7, 8], .clashSub [1, 2, 4, 5, 6, 7, 9, 10], .clashSub [1, 2, 3, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 8, 9], .br [false, false], .clashSub [0, 1, 2], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 3, 5, 10, 11]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f x (f y (f (f (f y z) (f y x)) y))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0437

/-!
## H0441
Law as stored: x = y*(((x*x)*((z*((x*y)*y))*y))*y)
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) & S(z,h2,h3) => C(y,<<<x,x>,<h3,y>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:484 (id H0441, kind mask)
-/
namespace Cert_H0441

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 2), (.var 4), (.var 5))], head := ((.var 1), (.node (.node (.node (.var 0) (.var 0)) (.node (.var 5) (.var 1))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.node (.var 0) (.var 0)) (.node (.node (.var 2) (.node (.node (.var 0) (.var 1)) (.var 1))) (.var 1))) (.var 1)))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.free (.var 0) (.var 0)) (.free (.opq (.var 2) (.opq (.opq (.var 0) (.var 1)) (.var 1))) (.var 1))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.node (.var 0) (.var 1)) (.var 1)))))]
def I : List Ins := [.clash, .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 4, 5, 6, 7, 8], .clashSub [1, 3, 4], .clashSub [1, 4, 10], .clashSub [1, 3, 9], .clashSub [0, 1, 2, 3], .clashSub [2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 1, 2, 7, 8, 9], .clashSub [2, 3, 4, 6], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 6, 8], .clashSub [1, 2, 3, 4, 6], .clashSub [0, 1, 2, 9, 10, 11], .clashSub [0, 1, 2, 4, 5, 6, 7, 8, 10], .clashSub [1, 2, 3, 5, 6, 8], .clashSub [0, 1, 2, 11, 12, 13]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f (f x x) (f (f z (f (f x y) y)) y)) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0441

/-!
## H0442
Law as stored: x = (y*y)*((x*((z*y)*(y*y)))*y)
Program (stored text, orientation law): S(z,y,h1) => C(<y,y>,<<x,<h1,<y,y>>>,y>,x)
Provenance: runs8/sweep/clause.jsonl:485 (id H0442, kind mask)
-/
namespace Cert_H0442

def P : Program := [{ prem := [((.var 2), (.var 1), (.var 3))], head := ((.node (.var 1) (.var 1)), (.node (.node (.var 0) (.node (.var 3) (.node (.var 1) (.var 1)))) (.var 1)), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.var 1)) (.node (.node (.var 0) (.node (.node (.var 2) (.var 1)) (.node (.var 1) (.var 1)))) (.var 1)))
def m0 : MTm := (.free (.var 1) (.var 1))
def m1 : MTm := (.free (.free (.var 0) (.free (.opq (.var 2) (.var 1)) (.free (.var 1) (.var 1)))) (.var 1))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 2) (.var 1))))]
def I : List Ins := [.clash, .br [false, false], .clashSub [0, 1], .clashSub [1, 4], .clashSub [1, 2, 4, 5], .clashSub [0, 1, 2, 3, 6], .clashSub [0, 4], .clashSub [1, 6], .clashSub [1, 2, 4, 6, 7], .clashSub [0, 1, 2, 3, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y y) (f (f x (f (f z y) (f y y))) y) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_H0442

#print axioms Cert_H0381.model
#print axioms Cert_H0387.model
#print axioms Cert_H0396.model
#print axioms Cert_H0398.model
#print axioms Cert_H0402.model
#print axioms Cert_H0403.model
#print axioms Cert_H0404.model
#print axioms Cert_H0405.model
#print axioms Cert_H0411.model
#print axioms Cert_H0418.model
#print axioms Cert_H0422.model
#print axioms Cert_H0427.model
#print axioms Cert_H0429.model
#print axioms Cert_H0428.model
#print axioms Cert_H0435.model
#print axioms Cert_H0437.model
#print axioms Cert_H0441.model
#print axioms Cert_H0442.model

import ClauseReflect
open ClauseReflect

/-!
# vet batch Batch_vet_20261120_143343_000
Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).
Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the
Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.
-/

/-!
## hunt:H0455
Law as stored: x = (y*(((y*z)*(y*(y*(w*y))))*x))*y
Program (stored text, orientation law): S(y,z,h1) & S(w,y,h2) & S(y,h2,h3) & S(y,h3,h4) => C(<y,<<h1,h4>,x>>,y,x)
Provenance: runs8/clause/r10_s0_vet.jsonl:1 (id hunt:H0455, kind symbolic:mask)
-/
namespace Cert_hunt_H0455

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 4)), ((.var 3), (.var 1), (.var 5)), ((.var 1), (.var 5), (.var 6)), ((.var 1), (.var 6), (.var 7))], head := ((.node (.var 1) (.node (.node (.var 4) (.var 7)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 2)) (.node (.var 1) (.node (.var 1) (.node (.var 3) (.var 1))))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.var 1) (.var 2)) (.opq (.var 1) (.opq (.var 1) (.opq (.var 3) (.var 1))))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.var 3) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 3) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 1) (.node (.var 3) (.var 1))))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 5], .split 3 [false], .clashSub [0, 1, 3, 4, 7], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 12], .clashSub [0, 1, 2, 3, 7], .clashSub [1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 7], .split 3 [false], .clashSub [0, 1, 3, 4, 9], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 14], .clashSub [0, 1, 2, 3, 9], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 9], .split 3 [false], .clashSub [0, 1, 3, 4, 11], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 16], .clashSub [0, 1, 2, 3, 11], .clashSub [0, 1, 2, 3, 11], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 13], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 18], .clashSub [0, 1, 2, 3, 13], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 5, 6], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 8, 9], .clashSub [0, 2, 3, 4, 6, 7, 10, 11], .clashSub [0, 2, 3, 5, 6, 9, 10], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .clashSub [1, 2, 3], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 7, 8], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 10, 11], .clashSub [0, 2, 3, 4, 6, 7, 12, 13], .clashSub [0, 2, 3, 5, 6, 11, 12], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 9, 10], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 12, 13], .clashSub [0, 2, 3, 4, 6, 7, 14, 15], .clashSub [0, 2, 3, 5, 6, 13, 14], .clashSub [0, 1, 2, 3, 4], .clashSub [0, 1, 2, 3, 11, 12], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 13, 14], .split 2 [false], .clashSub [0, 1, 2], .clashSub [0, 2, 3, 4, 5, 6, 8, 9, 10, 18, 19], .clashSub [0, 1, 2, 3, 5, 6, 7, 8, 13, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f (f y (f (f (f y z) (f y (f y (f w y)))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_hunt_H0455

/-!
## hunt:H0488
Law as stored: x = (((y*(((x*y)*y)*z))*x)*(y*y))*y
Program (stored text, orientation law): S(x,y,h1) & S(h1,y,h2) & S(h2,z,h3) & S(y,h3,h4) => C(<<h4,x>,<y,y>>,y,x)
Provenance: runs8/clause/r10_s0_vet.jsonl:2 (id hunt:H0488, kind symbolic:mask)
-/
namespace Cert_hunt_H0488

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 2), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.node (.var 6) (.var 0)) (.node (.var 1) (.var 1))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.var 2))) (.var 0)) (.node (.var 1) (.var 1))) (.var 1))
def m0 : MTm := (.free (.free (.opq (.var 1) (.opq (.opq (.opq (.var 0) (.var 1)) (.var 1)) (.var 2))) (.var 0)) (.free (.var 1) (.var 1)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.var 2)))), (.var (.opq (.node (.var 1) (.node (.node (.node (.var 0) (.var 1)) (.var 1)) (.var 2)))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .br [false, true], .clash, .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4], .br [false, true], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 7, 8], .clashSub [0, 2, 3, 5, 6, 7, 9, 10], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3, 4, 6, 7], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4, 6, 7], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 4, 5, 9, 10], .clashSub [0, 2, 3, 6, 7, 11, 12], .clashSub [1, 2, 3, 4], .br [false, true], .clashSub [0, 1, 2, 3, 4, 6, 7, 8], .clashSub [0, 1], .split 3 [false], .clashSub [0, 1, 4, 5, 11, 12], .clashSub [0, 2, 3, 6, 7, 13, 14], .split 3 [false], .clashSub [0, 2, 5, 7], .clashSub [0, 2, 4, 7, 9], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5, 7, 8], .clashSub [0, 1], .clashSub [0, 3, 7, 8, 9, 10, 11], .clashSub [0, 1, 2, 3, 10, 11], .clashSub [0, 1], .clashSub [0, 3, 9, 10, 11, 12, 13], .br [false, false], .clashSub [0, 1, 2, 3, 4, 6, 7, 9, 10], .clashSub [0, 1], .clashSub [0, 3, 9, 10, 11, 12, 13], .clashSub [0, 1, 2, 3, 12, 13], .clashSub [0, 1], .clashSub [0, 3, 11, 12, 13, 14, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y (f (f (f x y) y) z)) x) (f y y)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_hunt_H0488

/-!
## hunt:H1066
Law as stored: x = y*((x*(y*y))*(((x*z)*y)*y))
Program (stored text, orientation law): S(x,z,h1) & S(h1,y,h2) & S(h2,y,h3) => C(y,<<x,<y,y>>,h3>,x)
Provenance: runs8/clause/r10_s0_vet.jsonl:3 (id hunt:H1066, kind lora)
-/
namespace Cert_hunt_H1066

def P : Program := [{ prem := [((.var 0), (.var 2), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 0) (.node (.var 1) (.var 1))) (.node (.node (.node (.var 0) (.var 2)) (.var 1)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 0) (.free (.var 1) (.var 1))) (.opq (.opq (.opq (.var 0) (.var 2)) (.var 1)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1)))), (.var (.opq (.node (.node (.node (.var 0) (.var 2)) (.var 1)) (.var 1))))]
def I : List Ins := [.clash, .split 2 [false], .clashSub [0, 2, 3], .clashSub [1, 2, 4, 5], .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 5, 6], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [0, 1, 2, 4, 9, 10], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 7, 8], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 3, 5, 9, 10], .clashSub [0, 1, 2, 4, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f x (f y y)) (f (f (f x z) y) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_hunt_H1066

/-!
## hunt:H1803
Law as stored: x = (y*(((y*y)*(y*(z*(x*y))))*x))*y
Program (stored text, orientation law): S(x,y,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<y,<<<y,y>,h3>,x>>,y,x)
Provenance: runs8/clause/r10_s0_vet.jsonl:4 (id hunt:H1803, kind symbolic:mask)
-/
namespace Cert_hunt_H1803

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 2), (.var 3), (.var 4)), ((.var 1), (.var 4), (.var 5))], head := ((.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.var 5)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.var 1) (.var 1)) (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 1))))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.free (.var 1) (.var 1)) (.opq (.var 1) (.opq (.var 2) (.opq (.var 0) (.var 1))))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.var 2) (.node (.var 0) (.var 1))))), (.var (.opq (.node (.var 1) (.node (.var 2) (.node (.var 0) (.var 1))))))]
def I : List Ins := [.clash, .br [false, false], .br [false, false], .br [false, true], .clashSub [0, 5], .clashSub [0, 2, 3, 6], .clashSub [0, 1, 2, 3, 7], .clashSub [1, 2, 3, 4], .br [false, false], .clashSub [0, 7], .clashSub [0, 2, 3, 8], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 9], .clashSub [0, 2, 3, 4, 10], .clashSub [0, 1, 2, 3, 11], .br [false, false], .br [false, false], .clashSub [0, 7], .clashSub [0, 2, 3, 8], .clashSub [0, 1, 2, 7, 8], .clashSub [0, 9], .clashSub [0, 2, 3, 4, 10], .clashSub [0, 1, 2, 9, 10], .br [false, false], .clashSub [0, 9], .clashSub [0, 2, 3, 10], .clashSub [0, 1, 2, 9, 10], .clashSub [0, 11], .clashSub [0, 2, 3, 4, 12], .clashSub [0, 1, 2, 11, 12]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f y y) (f y (f z (f x y)))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_hunt_H1803

/-!
## hunt:H2308
Law as stored: x = (y*((((x*y)*x)*(y*(z*y)))*x))*y
Program (stored text, orientation law): S(x,y,h1) & S(h1,x,h2) & S(z,y,h3) & S(y,h3,h4) => C(<y,<<h2,h4>,x>>,y,x)
Provenance: runs8/clause/r10_s0_vet.jsonl:5 (id hunt:H2308, kind symbolic:mask)
-/
namespace Cert_hunt_H2308

def P : Program := [{ prem := [((.var 0), (.var 1), (.var 3)), ((.var 3), (.var 0), (.var 4)), ((.var 2), (.var 1), (.var 5)), ((.var 1), (.var 5), (.var 6))], head := ((.node (.var 1) (.node (.node (.var 4) (.var 6)) (.var 0))), (.var 1), (.var 0)) }]
def t : Term Nat := (.node (.node (.var 1) (.node (.node (.node (.node (.var 0) (.var 1)) (.var 0)) (.node (.var 1) (.node (.var 2) (.var 1)))) (.var 0))) (.var 1))
def m0 : MTm := (.free (.var 1) (.free (.free (.opq (.opq (.var 0) (.var 1)) (.var 0)) (.opq (.var 1) (.opq (.var 2) (.var 1)))) (.var 0)))
def m1 : MTm := (.var 1)
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 0) (.var 1)))), (.var (.opq (.node (.node (.var 0) (.var 1)) (.var 0)))), (.var (.opq (.node (.var 2) (.var 1)))), (.var (.opq (.node (.var 1) (.node (.var 2) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .br [false, true], .clash, .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 3, 6, 7], .clashSub [1, 2, 3], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 8, 9], .clashSub [0, 2, 3, 4, 5, 6, 10, 11], .clashSub [0, 1, 3, 9, 10], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 3, 8, 9], .clashSub [0, 1, 2, 9], .clashSub [0, 1, 2, 3, 10, 11], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 4, 5, 7], .split 3 [false], .clashSub [0, 1, 3, 4, 6, 7, 9], .clashSub [0, 2, 3, 5, 6, 8, 9, 11], .clashSub [0, 1, 2, 3, 4], .clashSub [1, 2, 3], .br [false, false], .clashSub [0, 1, 2, 6, 7, 9], .split 3 [false], .clashSub [0, 1, 3, 4, 8, 9, 11], .clashSub [0, 2, 3, 5, 6, 10, 11, 13], .clashSub [0, 1, 2, 3, 4], .split 0 [false], .split 0 [true], .clashSub [0, 1, 2, 3, 4, 5, 10, 11, 13], .split 0 [false], .split 0 [false], .clashSub [0, 2, 4, 5, 6, 7, 8, 9, 14, 15, 17], .clashSub [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 16, 17, 19], .clashSub [0, 1, 3, 6, 7, 8, 9, 10, 15, 16, 18], .clashSub [0, 1, 3, 4, 5, 6, 11, 12, 14], .split 0 [false], .split 0 [false], .clashSub [0, 1, 2, 4, 5, 6, 11, 12, 14], .clashSub [0, 2, 3, 4, 6, 7, 8, 13, 14, 16], .clashSub [0, 1, 3, 5, 6, 7, 12, 13, 15], .split 15 [false], .clashSub [0, 1, 2, 3, 12, 14], .clashSub [0, 2, 3, 4, 5, 14, 16], .br [false, true], .br [false, false], .br [false, true], .split 3 [false], .clashSub [0, 1, 2, 3, 5, 7, 8], .clashSub [0, 2, 3, 4, 5, 6, 7, 9, 10], .clashSub [0, 1, 2, 5], .clashSub [0, 1, 2, 8, 9], .clashSub [1, 2, 3], .br [false, false], .split 1 [true], .clashSub [0, 1, 2, 3, 7, 8, 9, 10], .split 0 [false], .split 3 [false], .split 0 [false], .clashSub [0, 1, 3, 5, 6, 7, 8, 12, 14, 15], .clashSub [0, 2, 3, 4, 5, 8, 14, 15, 16], .clashSub [0, 2, 4, 5], .clashSub [0, 1, 4, 5, 6, 7, 8, 12, 13, 14, 15], .clashSub [0, 1, 2, 7], .clashSub [0, 1, 2, 10, 11], .split 3 [false], .split 2 [false], .clashSub [0, 1, 2, 3, 4, 5, 10, 12, 13], .split 3 [false], .clashSub [0, 4, 5, 6, 7, 8, 13, 15, 16], .split 2 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 8, 9, 12, 17, 18, 19, 20], .split 0 [false], .split 1 [false], .clashSub [0, 1, 2, 4, 12, 13, 16, 21, 23, 24], .clashSub [0, 2, 3, 4, 6, 14, 15, 18, 23, 25, 26], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4], .clashSub [0, 2, 3, 4, 5, 6, 11, 13, 14], .clashSub [0, 1, 2, 9], .clashSub [0, 1, 2, 12, 13], .clashSub [1, 2, 3, 4]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f y (f (f (f (f x y) x) (f y (f z y))) x)) y :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_hunt_H2308

/-!
## hunt:H2560
Law as stored: x = y*((y*(x*(y*x)))*((x*z)*y))
Program (stored text, orientation law): S(y,x,h1) & S(x,z,h2) & S(h2,y,h3) => C(y,<<y,<x,h1>>,h3>,x)
Provenance: runs8/clause/r10_s0_vet.jsonl:6 (id hunt:H2560, kind symbolic:mask)
-/
namespace Cert_hunt_H2560

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 0), (.var 2), (.var 4)), ((.var 4), (.var 1), (.var 5))], head := ((.var 1), (.node (.node (.var 1) (.node (.var 0) (.var 3))) (.var 5)), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.node (.var 1) (.node (.var 0) (.node (.var 1) (.var 0)))) (.node (.node (.var 0) (.var 2)) (.var 1))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.free (.var 1) (.free (.var 0) (.opq (.var 1) (.var 0)))) (.opq (.opq (.var 0) (.var 2)) (.var 1)))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.var 0) (.var 2)))), (.var (.opq (.node (.node (.var 0) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, false], .split 2 [false], .clash, .clashSub [1, 2, 3, 4, 5], .split 2 [false], .clashSub [0, 2, 3, 4], .clashSub [1, 2, 4, 5, 6], .br [false, false], .br [false, false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 4, 6], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [1, 2, 3, 4, 5, 9], .clashSub [0, 1, 2, 4, 8], .clashSub [0, 1, 2, 4], .clashSub [0, 1, 2, 4, 5], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4, 7, 8], .clashSub [1, 2, 3, 7, 8], .br [false, false], .split 2 [false], .clashSub [0, 1, 2, 3, 7], .clashSub [1, 2, 3, 4, 5, 9], .clashSub [0, 1, 2, 4, 8]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f (f y (f x (f y x))) (f (f x z) y)) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_hunt_H2560

/-!
## hunt:H3521
Law as stored: x = y*(y*(x*(((y*x)*y)*((y*z)*y))))
Program (stored text, orientation law): S(y,x,h1) & S(h1,y,h2) & S(y,z,h3) & S(h3,y,h4) => C(y,<y,<x,<h2,h4>>>,x)
Provenance: runs8/clause/r10_s0_vet.jsonl:7 (id hunt:H3521, kind symbolic:mask)
-/
namespace Cert_hunt_H3521

def P : Program := [{ prem := [((.var 1), (.var 0), (.var 3)), ((.var 3), (.var 1), (.var 4)), ((.var 1), (.var 2), (.var 5)), ((.var 5), (.var 1), (.var 6))], head := ((.var 1), (.node (.var 1) (.node (.var 0) (.node (.var 4) (.var 6)))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 1) (.node (.var 0) (.node (.node (.node (.var 1) (.var 0)) (.var 1)) (.node (.node (.var 1) (.var 2)) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 1) (.free (.var 0) (.free (.opq (.opq (.var 1) (.var 0)) (.var 1)) (.opq (.opq (.var 1) (.var 2)) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 0)))), (.var (.opq (.node (.node (.var 1) (.var 0)) (.var 1)))), (.var (.opq (.node (.var 1) (.var 2)))), (.var (.opq (.node (.node (.var 1) (.var 2)) (.var 1))))]
def I : List Ins := [.br [false, false], .br [false, true], .br [false, false], .br [false, true], .clash, .clashSub [0, 1, 2, 5, 6], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [1, 2, 3], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 9], .clashSub [0, 1, 2, 7, 8], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [1, 2, 3, 4, 5, 6, 7], .clashSub [0, 1, 2, 4, 8], .clashSub [0, 1, 2, 9, 10], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 5, 7], .clashSub [1, 2, 3, 4, 5, 6, 7, 9], .clashSub [1, 2, 3], .br [false, false], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .clashSub [0, 3, 4, 5], .clashSub [0, 1, 3], .clashSub [0, 1, 4, 5, 6], .clashSub [0, 1, 2, 5, 6, 7, 8], .clashSub [0, 1, 2, 8, 9], .clashSub [1, 2, 3], .br [false, false], .split 0 [false], .split 0 [false], .clashSub [0, 2, 3, 4, 8], .clashSub [0, 1, 3], .clashSub [0, 1, 3, 4, 5, 9], .clashSub [0, 1, 2, 7, 8, 9, 10], .clashSub [0, 1, 2, 10, 11], .clashSub [0, 1, 2, 4, 8], .clashSub [0, 1, 2, 9, 10, 11, 12], .clashSub [0, 1, 2, 12, 13], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4, 6], .clashSub [0, 1, 2, 5, 7, 9, 10], .clashSub [0, 1, 2, 10, 11], .clashSub [1, 2, 3], .br [false, false], .split 1 [false], .clashSub [0, 1, 2, 3, 7, 9], .clashSub [1, 2, 3, 4, 5, 9, 11], .clashSub [0, 1, 2, 7, 9, 11, 12], .clashSub [0, 1, 2, 12, 13], .clashSub [0, 1, 2, 4, 8, 10], .clashSub [0, 1, 2, 9, 11, 13, 14], .clashSub [0, 1, 2, 14, 15]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f y (f y (f x (f (f (f y x) y) (f (f y z) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_hunt_H3521

/-!
## open_all:O0798
Law as stored: x = ((y*x)*((y*y)*((x*x)*(z*x))))*y
Program (stored text, orientation law): S(y,x,h1) & S(z,x,h2) => C(<h1,<<y,y>,<<x,x>,h2>>>,y,x)
Provenance: runs8/clause/r10_s0_vet.jsonl:8 (id open_all:O0798, kind symbolic:mask)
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
## open_all:O1593
Law as stored: x = y*(x*(y*((z*x)*((x*(w*y))*y))))
Program (stored text, orientation law): S(z,x,h1) & S(w,y,h2) & S(x,h2,h3) & S(h3,y,h4) & S(h1,h4,h5) => C(y,<x,<y,h5>>,x)
Provenance: runs8/clause/r10_s0_vet.jsonl:9 (id open_all:O1593, kind symbolic:mask)
-/
namespace Cert_open_all_O1593

def P : Program := [{ prem := [((.var 2), (.var 0), (.var 4)), ((.var 3), (.var 1), (.var 5)), ((.var 0), (.var 5), (.var 6)), ((.var 6), (.var 1), (.var 7)), ((.var 4), (.var 7), (.var 8))], head := ((.var 1), (.node (.var 0) (.node (.var 1) (.var 8))), (.var 0)) }]
def t : Term Nat := (.node (.var 1) (.node (.var 0) (.node (.var 1) (.node (.node (.var 2) (.var 0)) (.node (.node (.var 0) (.node (.var 3) (.var 1))) (.var 1))))))
def m0 : MTm := (.var 1)
def m1 : MTm := (.free (.var 0) (.free (.var 1) (.opq (.opq (.var 2) (.var 0)) (.opq (.opq (.var 0) (.opq (.var 3) (.var 1))) (.var 1)))))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.law 3)), (.var (.opq (.node (.var 2) (.var 0)))), (.var (.opq (.node (.var 3) (.var 1)))), (.var (.opq (.node (.var 0) (.node (.var 3) (.var 1))))), (.var (.opq (.node (.node (.var 0) (.node (.var 3) (.var 1))) (.var 1)))), (.var (.opq (.node (.node (.var 2) (.var 0)) (.node (.node (.var 0) (.node (.var 3) (.var 1))) (.var 1)))))]
def I : List Ins := [.br [false, false], .br [false, false], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 7], .split 0 [false], .split 3 [false], .clashSub [0, 1, 4, 5, 6, 7], .split 2 [false], .clashSub [0, 1, 2, 4, 7, 8, 9, 10], .clashSub [1, 2, 3, 4, 6, 9, 10, 11, 12], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 8, 9, 10, 11], .clashSub [1, 2, 3, 4, 10, 11, 12, 13], .clashSub [0, 1, 3, 9, 10, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 9, 10, 11, 12], .clashSub [1, 2, 3, 4, 11, 12, 13, 14], .clashSub [1, 2, 3, 4], .br [false, false], .br [false, true], .split 0 [false], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10], .split 2 [false], .clashSub [0, 1, 2, 4, 5, 6, 7, 10, 11, 12, 13], .clashSub [1, 2, 4, 5, 7, 8, 9, 10], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 6, 7, 8, 9], .clashSub [1, 2, 3, 4, 9, 10, 11, 13, 14, 15, 16], .split 1 [false], .clashSub [0, 1, 2, 3, 4, 8, 9, 10, 11, 13, 14, 15, 16], .clashSub [1, 2, 4, 5, 10, 11, 12, 13], .split 0 [false], .clashSub [0, 1, 2, 7, 8, 9, 12, 13, 14, 15], .clashSub [1, 2, 3, 4, 9, 10, 11, 14, 15, 16, 17], .clashSub [0, 1, 2, 3, 9], .clashSub [1, 2, 3, 5, 6, 7, 8], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 11], .clashSub [1, 2, 3, 5, 7, 8, 9, 10], .br [false, false], .br [false, false], .br [false, false], .split 0 [false], .split 3 [false], .clashSub [0, 1, 2, 3, 4, 5, 6, 10], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 13], .clashSub [1, 2, 4, 5, 7, 8, 9, 10], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 6, 7, 8, 9], .clashSub [1, 2, 3, 4, 8, 9, 10, 11, 12, 16], .clashSub [0, 1, 3, 7, 8, 9, 10, 11, 12, 14, 15], .split 0 [false], .clashSub [0, 1, 2, 8, 9, 10, 11, 15], .clashSub [1, 2, 3, 4, 10, 11, 12, 13, 17], .clashSub [0, 1, 2, 3, 9], .clashSub [0, 1, 2, 4, 5, 6, 7, 9], .split 0 [false], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 9, 10, 12], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 16], .clashSub [1, 2, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18], .split 3 [false], .clashSub [0, 2, 3, 5, 6, 7, 9, 10, 11, 12, 14], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 8, 9, 10, 11, 12, 13, 14, 18], .clashSub [1, 2, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 11], .clashSub [0, 1, 2, 4, 5, 7], .split 0 [false], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 10, 11, 13], .clashSub [1, 2, 3, 4, 6, 8, 9, 10, 12, 13, 15], .split 3 [false], .clashSub [0, 2, 3, 5, 6, 7, 9, 10, 12], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 8, 9, 10, 12, 13, 15], .clashSub [1, 2, 3, 4, 7, 8, 10, 11, 12, 14, 15, 17], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 3, 11], .clashSub [1, 2, 3, 5, 6, 7, 9, 10], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 13], .clashSub [1, 2, 3, 5, 7, 8, 9, 11, 12], .br [false, false], .br [false, false], .br [false, true], .br [false, true], .clashSub [0, 1, 2, 3, 4, 5], .clashSub [0, 1, 2, 3, 7, 9], .split 0 [false], .split 3 [false], .clashSub [0, 1, 4, 5, 6, 7], .split 2 [false], .clashSub [0, 1, 2, 4, 7, 8, 9, 10], .clashSub [1, 2, 3, 4, 6, 9, 10, 11, 12], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 2, 8, 9, 10, 11], .clashSub [1, 2, 3, 4, 10, 11, 12, 13], .clashSub [0, 1, 3, 9, 10, 11, 12], .split 0 [false], .clashSub [0, 1, 2, 9, 10, 11, 12], .clashSub [1, 2, 3, 4, 11, 12, 13, 14], .clashSub [1, 2, 3, 4], .br [false, false], .br [false, true], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 8, 9, 10, 12, 13, 14, 15, 17], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6, 7, 10, 11, 12, 13, 15], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 9, 10], .clashSub [1, 2, 3, 4, 10, 11, 12, 14, 15, 16, 17, 19], .split 0 [false], .clashSub [0, 1, 2, 3, 4, 9, 10, 11, 12, 14, 15, 16, 17, 19], .clashSub [1, 2, 4, 5, 11, 12, 13, 14], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 10, 11], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14], .clashSub [1, 2, 4, 5, 13, 14, 15, 16], .split 3 [false], .clashSub [0, 2, 3, 5, 6, 7, 9, 10, 11, 12, 14], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 12, 13, 14, 15, 17], .clashSub [1, 2, 4, 5, 9, 10, 11, 12], .clashSub [0, 1, 2, 3, 9, 11], .clashSub [1, 2, 3, 5, 6, 7, 8, 10], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 11, 13], .clashSub [0, 1, 2, 4, 5, 7], .clashSub [0, 1, 2, 3, 5, 6, 8, 10, 11, 12], .br [false, false], .br [false, false], .br [false, false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 5, 6, 7, 8], .clashSub [1, 2, 3, 4, 7, 8, 9, 10, 11, 15, 17], .clashSub [0, 1, 3, 6, 7, 8, 9, 10, 11, 13, 14, 16], .clashSub [0, 1, 3, 6, 7, 8, 9, 13, 15], .split 0 [false], .split 0 [false], .split 0 [false], .clashSub [0, 1, 7, 8, 9, 10], .clashSub [1, 2, 3, 4, 9, 10, 11, 12, 13, 17, 19], .clashSub [0, 1, 3, 8, 9, 10, 11, 12, 13, 15, 16, 18], .split 1 [false], .clashSub [0, 1, 2, 5, 6, 7, 8, 9, 10, 11], .split 0 [false], .clashSub [0, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14], .clashSub [1, 2, 4, 5, 13, 14, 15, 16], .split 3 [false], .clashSub [0, 2, 3, 4, 5, 6, 7, 8, 12, 14], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 8, 9, 10, 11, 15, 17], .clashSub [1, 2, 4, 5, 9, 10, 11, 12], .clashSub [0, 1, 2, 3, 9, 11], .clashSub [0, 1, 2, 4, 5, 6, 7, 9], .split 1 [false], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17], .clashSub [1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 16], .clashSub [0, 1, 3, 4], .clashSub [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 15, 17], .split 1 [false], .split 1 [false], .split 1 [false], .clashSub [0, 1, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19], .clashSub [1, 2, 3, 4, 9, 10, 11, 13, 14, 15, 16, 18], .split 1 [false], .clashSub [0, 2, 3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21], .clashSub [1, 2, 4, 5, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23], .clashSub [0, 1, 4, 5, 7, 8, 9, 10, 11, 12, 13, 17, 19], .br [false, false], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 11, 13], .clashSub [0, 1, 2, 4, 5, 7], .split 0 [false], .split 3 [false], .clashSub [0, 1, 3, 4, 5, 7, 8, 10], .split 2 [false], .clashSub [0, 1, 2, 4, 6, 7, 8, 10, 11, 13], .clashSub [1, 2, 3, 4, 6, 8, 9, 10, 12, 13, 15], .split 3 [false], .clashSub [0, 2, 3, 5, 6, 7, 9, 10, 12], .split 2 [false], .clashSub [0, 1, 2, 5, 6, 8, 9, 10, 12, 13, 15], .clashSub [1, 2, 3, 4, 7, 8, 10, 11, 12, 14, 15, 17], .br [false, false], .br [false, true], .clashSub [0, 1, 2, 3, 4, 6, 7, 9], .clashSub [0, 1, 2, 3, 11, 13], .clashSub [1, 2, 3, 5, 6, 7, 9, 10, 12], .br [false, true], .clashSub [0, 1, 2, 3, 5], .clashSub [0, 1, 2, 3, 13, 15], .clashSub [1, 2, 3, 5, 7, 8, 9, 11, 12, 14]]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z w : M, x = f y (f x (f y (f (f z x) (f (f x (f w y)) y)))) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z w =>
    law_holds cert (fun i => [x, y, z, w].getD i x)⟩

end Cert_open_all_O1593

#print axioms Cert_hunt_H0455.model
#print axioms Cert_hunt_H0488.model
#print axioms Cert_hunt_H1066.model
#print axioms Cert_hunt_H1803.model
#print axioms Cert_hunt_H2308.model
#print axioms Cert_hunt_H2560.model
#print axioms Cert_hunt_H3521.model
#print axioms Cert_open_all_O0798.model
#print axioms Cert_open_all_O1593.model

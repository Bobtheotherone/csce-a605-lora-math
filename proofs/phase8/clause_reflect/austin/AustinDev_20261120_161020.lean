import ClauseReflectF
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# B2Austin dev E28770
Complete Austin certificates, one kernel check per law (swarm role B2).
Statements are written first, from the frozen-list law text, before any part.
Model half: ClauseReflect reflection certificate (B2); finite-collapse half: G1's `fc` part, verbatim.
-/

namespace B2Austin

/-- E28770: x = (((y*y)*y)*x)*(y*z) -/
abbrev Austin_E28770 : Prop :=
  (∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧ ∀ x y z : M, x = f (f (f (f y y) y) x) (f y z)) ∧
  (∀ (M : Type) [Finite M] (op : M → M → M), (∀ x y z : M, x = op (op (op (op y y) y) x) (op y z)) → ∀ a b : M, a = b)

end B2Austin

namespace ClauseReflect

namespace Cert_E28770

def P : Program := [{ prem := [((.var 1), (.var 2), (.var 3))], head := ((.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)), (.var 3), (.var 0)) }]
def t : Term Nat := (.node (.node (.node (.node (.var 1) (.var 1)) (.var 1)) (.var 0)) (.node (.var 1) (.var 2)))
def m0 : MTm := (.free (.free (.free (.var 1) (.var 1)) (.var 1)) (.var 0))
def m1 : MTm := (.opq (.var 1) (.var 2))
def τ : List (Term UV) := [(.var (.law 0)), (.var (.law 1)), (.var (.law 2)), (.var (.opq (.node (.var 1) (.var 2))))]
def I : List Ins := [.split 0 [false], .clash, .clashSub [0, 2, 3, 4], .split 0 [false], .clash, .clashSub [0, 2, 3, 4, 5], .clashSub [0, 2, 3], .nobr]

theorem cert : check 1000000 1000000 P 0 t m0 m1 0 τ I = true := by decide +kernel

theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
    ∀ x y z : M, x = f (f (f (f y y) y) x) (f y z) :=
  ⟨Tree, op P, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun x y z =>
    law_holds cert (fun i => [x, y, z].getD i x)⟩

end Cert_E28770

end ClauseReflect

namespace B2Austin.Collapse_E28770
theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y y) y) x) (op y z))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 p1 s t : M), op s (op p0 p1) = op t (op p0 p1) → s = t := by
    intro p0 p1
    exact (Finite.injective_iff_surjective (f := fun s => op s (op p0 p1))).mpr (fun q => ⟨_, (h q p0 p1).symm⟩)
  have e484 : b = (op (op (op (op a a) a) b) (op a a)) := h b a a
  have e2420 : (op b b) = (op (op (op (op a a) a) (op b b)) (op a a)) := h (op b b) a a
  have e6315 : (op b (op b b)) = (op (op (op (op b b) b) (op b (op b b))) (op b b)) := h (op b (op b b)) b b
  have e10648 : b = (op (op (op b b) b) (op b (op b b))) := hinjR (op (op (op a a) a) (op b b)) (op a a) _ _ ((congrArg (op b) e2420.symm).trans (e6315.trans (congrArg (op (op (op (op b b) b) (op b (op b b)))) e2420)))
  have e1927 : (op a b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op a b)) (op (op (op b b) b) (op b (op b b)))) := h (op a b) (op (op b b) b) (op b (op b b))
  have e11348 : a = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op a b)) := hinjR (op (op (op a a) a) b) (op a a) _ _ ((congrArg (op a) e484.symm).trans (e1927.trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op a b))) (e10648.symm.trans e484))))
  have e10635 : (op (op b b) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b)) (op (op (op b b) b) (op a (op b b)))) := h (op (op b b) b) (op (op b b) b) (op a (op b b))
  have e10639 : (op (op b b) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b)) (op (op (op b b) b) (op b (op b b)))) := h (op (op b b) b) (op (op b b) b) (op b (op b b))
  have e10980 : (op b b) = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b)) := hinjR (op (op (op a a) a) b) (op a a) _ _ ((congrArg (op (op b b)) e484.symm).trans (e10639.trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b))) (e10648.symm.trans e484))))
  have e4379 : (op a (op b b)) = (op (op (op (op b b) b) (op a (op b b))) (op b b)) := h (op a (op b b)) b b
  have e10824 : a = (op (op (op b b) b) (op a (op b b))) := hinjR (op (op (op a a) a) (op b b)) (op a a) _ _ ((congrArg (op a) e2420.symm).trans (e4379.trans (congrArg (op (op (op (op b b) b) (op a (op b b)))) e2420)))
  have e10981 : (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b)) (op (op (op b b) b) (op a (op b b)))) = (op (op b b) a) := congr (congrArg op e10980.symm) e10824.symm
  have e11014 : (op (op (op b b) b) (op (op b b) b)) = (op (op (op b b) a) (op (op b b) a)) := congr (congrArg op (e10635.trans e10981)) (e10635.trans e10981)
  have e10998 : (op (op (op b b) b) (op (op b b) a)) = (op (op (op b b) a) (op (op b b) a)) := congrArg (fun t => op t (op (op b b) a)) (e10635.trans e10981)
  have e10515 : (op (op b b) b) = (op (op (op (op (op (op a a) b) (op (op a a) b)) (op (op a a) b)) (op (op b b) b)) (op (op (op a a) b) (op (op b b) b))) := h (op (op b b) b) (op (op a a) b) (op (op b b) b)
  have e7731 : (op (op a a) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a a) b)) (op (op (op b b) b) (op a (op b b)))) := h (op (op a a) b) (op (op b b) b) (op a (op b b))
  have e7735 : (op (op a a) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a a) b)) (op (op (op b b) b) (op b (op b b)))) := h (op (op a a) b) (op (op b b) b) (op b (op b b))
  have e11184 : (op a a) = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a a) b)) := hinjR (op (op (op a a) a) b) (op a a) _ _ ((congrArg (op (op a a)) e484.symm).trans (e7735.trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a a) b))) (e10648.symm.trans e484))))
  have e11185 : (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a a) b)) (op (op (op b b) b) (op a (op b b)))) = (op (op a a) a) := congr (congrArg op e11184.symm) e10824.symm
  have e11216 : (op (op (op a a) b) (op (op a a) b)) = (op (op (op a a) a) (op (op a a) a)) := congr (congrArg op (e7731.trans e11185)) (e7731.trans e11185)
  have e11217 : (op (op (op (op a a) b) (op (op a a) b)) (op (op a a) b)) = (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) := congr (congrArg op e11216) (e7731.trans e11185)
  have e11218 : (op (op (op (op (op a a) b) (op (op a a) b)) (op (op a a) b)) (op (op b b) b)) = (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b b) a)) := congr (congrArg op e11217) (e10635.trans e10981)
  have e10989 : (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b b) b)) = (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b b) a)) := congrArg (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a))) (e10635.trans e10981)
  have e0 : a = (op (op (op (op a a) a) a) (op a a)) := h a a a
  have e1452 : (op a b) = (op (op (op (op a a) a) (op a b)) (op a a)) := h (op a b) a a
  have e3389 : (op a (op a b)) = (op (op (op (op a a) a) (op a (op a b))) (op a b)) := h (op a (op a b)) a b
  have e10904 : a = (op (op (op a a) a) (op a (op a b))) := hinjR (op (op (op a a) a) (op a b)) (op a a) _ _ ((congrArg (op a) e1452.symm).trans (e3389.trans (congrArg (op (op (op (op a a) a) (op a (op a b)))) e1452)))
  have e10908 : (op (op (op (op a a) a) (op a (op a b))) (op a a)) = (op a (op a a)) := congrArg (fun t => op t (op a a)) e10904.symm
  have e3388 : (op a (op a b)) = (op (op (op (op a a) a) (op a (op a b))) (op a a)) := h (op a (op a b)) a a
  have e10933 : (op (op (op a a) a) (op a (op a a))) = (op (op (op a a) a) (op a (op a b))) := congrArg (op (op (op a a) a)) (e10908.symm.trans e3388.symm)
  have e10478 : (op (op b b) b) = (op (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b b) b)) (op (op (op a a) a) (op a (op a a)))) := h (op (op b b) b) (op (op a a) a) (op a (op a a))
  have e11051 : (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b b) b)) = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b)) := hinjR (op (op (op a a) a) a) (op a a) _ _ ((congrArg (op (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b b) b))) ((e0.symm.trans e10904).trans e10933.symm)).trans ((e10478.symm.trans e10635).trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b))) (e10824.symm.trans e0))))
  have e2891 : (op b b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op b b)) (op (op (op b b) b) (op a (op b b)))) := h (op b b) (op (op b b) b) (op a (op b b))
  have e2895 : (op b b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op b b)) (op (op (op b b) b) (op b (op b b)))) := h (op b b) (op (op b b) b) (op b (op b b))
  have e11248 : b = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op b b)) := hinjR (op (op (op a a) a) b) (op a a) _ _ ((congrArg (op b) e484.symm).trans (e2895.trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op b b))) (e10648.symm.trans e484))))
  have e11249 : (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op b b)) (op (op (op b b) b) (op a (op b b)))) = (op b a) := congr (congrArg op e11248.symm) e10824.symm
  have e9671 : (op (op b a) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b a) b)) (op (op (op b b) b) (op b (op b b)))) := h (op (op b a) b) (op (op b b) b) (op b (op b b))
  have e11052 : (op b a) = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b a) b)) := hinjR (op (op (op a a) a) b) (op a a) _ _ ((congrArg (op (op b a)) e484.symm).trans (e9671.trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b a) b))) (e10648.symm.trans e484))))
  have e9510 : (op (op b a) b) = (op (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b a) b)) (op (op (op a a) a) (op a (op a a)))) := h (op (op b a) b) (op (op a a) a) (op a (op a a))
  have e9667 : (op (op b a) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b a) b)) (op (op (op b b) b) (op a (op b b)))) := h (op (op b a) b) (op (op b b) b) (op a (op b b))
  have e11119 : (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b a) b)) = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b a) b)) := hinjR (op (op (op a a) a) a) (op a a) _ _ ((congrArg (op (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b a) b))) ((e0.symm.trans e10904).trans e10933.symm)).trans ((e9510.symm.trans e9667).trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b a) b))) (e10824.symm.trans e0))))
  have e11053 : (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b a) b)) (op (op (op b b) b) (op a (op b b)))) = (op (op b a) a) := congr (congrArg op e11052.symm) e10824.symm
  have e11060 : (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b a) b)) = (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b a) a)) := congrArg (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a))) (e9667.trans e11053)
  have e11202 : (op (op (op a a) b) (op (op b b) b)) = (op (op (op a a) a) (op (op b b) a)) := congr (congrArg op (e7731.trans e11185)) (e10635.trans e10981)
  have e11250 : (op (op (op (op (op (op a a) b) (op (op a a) b)) (op (op a a) b)) (op (op b b) b)) (op (op (op a a) b) (op (op b b) b))) = (op (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b a) a)) (op (op (op a a) a) (op (op b b) a))) := congr (congrArg op ((((((((e11218.trans e10989.symm).trans e11051).trans e10980.symm).trans e2891).trans e11249).trans e11052).trans e11119.symm).trans e11060)) e11202
  have e9040 : (op (op b a) a) = (op (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b a) a)) (op (op (op a a) a) (op (op b b) a))) := h (op (op b a) a) (op (op a a) a) (op (op b b) a)
  have e11261 : (op (op (op b b) b) (op (op b b) a)) = (op (op (op b a) a) (op (op b a) a)) := congr (congrArg op ((e10515.trans e11250).trans e9040.symm)) ((((e10981.symm.trans e10635.symm).trans e10515).trans e11250).trans e9040.symm)
  have e11262 : (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) = (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) := congr (congrArg op ((e11014.trans e10998.symm).trans e11261)) ((e10515.trans e11250).trans e9040.symm)
  have e8703 : (op (op a b) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a b) b)) (op (op (op b b) b) (op b (op b b)))) := h (op (op a b) b) (op (op b b) b) (op b (op b b))
  have e11120 : (op a b) = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a b) b)) := hinjR (op (op (op a a) a) b) (op a a) _ _ ((congrArg (op (op a b)) e484.symm).trans (e8703.trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a b) b))) (e10648.symm.trans e484))))
  have e8667 : (op (op a b) b) = (op (op (op (op (op (op b a) b) (op (op b a) b)) (op (op b a) b)) (op (op a b) b)) (op (op (op b a) b) (op (op b b) b))) := h (op (op a b) b) (op (op b a) b) (op (op b b) b)
  have e11086 : (op (op (op b a) b) (op (op b a) b)) = (op (op (op b a) a) (op (op b a) a)) := congr (congrArg op (e9667.trans e11053)) (e9667.trans e11053)
  have e11087 : (op (op (op (op b a) b) (op (op b a) b)) (op (op b a) b)) = (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) := congr (congrArg op e11086) (e9667.trans e11053)
  have e8699 : (op (op a b) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a b) b)) (op (op (op b b) b) (op a (op b b)))) := h (op (op a b) b) (op (op b b) b) (op a (op b b))
  have e11121 : (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a b) b)) (op (op (op b b) b) (op a (op b b)))) = (op (op a b) a) := congr (congrArg op e11120.symm) e10824.symm
  have e11123 : (op (op (op (op (op b a) b) (op (op b a) b)) (op (op b a) b)) (op (op a b) b)) = (op (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) (op (op a b) a)) := congr (congrArg op e11087) (e8699.trans e11121)
  have e11264 : (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a b) b)) = (op (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) (op (op a b) a)) := congr (congrArg op e11262) (e8699.trans e11121)
  have e1923 : (op a b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op a b)) (op (op (op b b) b) (op a (op b b)))) := h (op a b) (op (op b b) b) (op a (op b b))
  have e11349 : (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op a b)) (op (op (op b b) b) (op a (op b b)))) = (op a a) := congr (congrArg op e11348.symm) e10824.symm
  have e11015 : (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) = (op (op (op (op b b) a) (op (op b b) a)) (op (op b b) a)) := congr (congrArg op e11014) (e10635.trans e10981)
  have e11186 : (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a a) b)) = (op (op (op (op (op b b) a) (op (op b b) a)) (op (op b b) a)) (op (op a a) a)) := congr (congrArg op e11015) (e7731.trans e11185)
  have e11288 : (op (op (op b a) b) (op (op b b) b)) = (op (op (op b a) a) (op (op b a) a)) := congr (congrArg op (e9667.trans e11053)) ((e10515.trans e11250).trans e9040.symm)
  have e11350 : (op (op (op (op (op (op b a) b) (op (op b a) b)) (op (op b a) b)) (op (op a b) b)) (op (op (op b a) b) (op (op b b) b))) = (op (op (op (op (op (op b b) a) (op (op b b) a)) (op (op b b) a)) (op (op a a) a)) (op (op (op b b) a) (op (op b b) a))) := congr (congrArg op ((((((e11123.trans e11264.symm).trans e11120.symm).trans e1923).trans e11349).trans e11184).trans e11186)) ((e11288.trans e11261.symm).trans e10998)
  have e7236 : (op (op a a) a) = (op (op (op (op (op (op b b) a) (op (op b b) a)) (op (op b b) a)) (op (op a a) a)) (op (op (op b b) a) (op (op b b) a))) := h (op (op a a) a) (op (op b b) a) (op (op b b) a)
  have e5325 : (op b (op a b)) = (op (op (op (op a a) a) (op b (op a b))) (op a b)) := h (op b (op a b)) a b
  have e10738 : b = (op (op (op a a) a) (op b (op a b))) := hinjR (op (op (op a a) a) (op a b)) (op a a) _ _ ((congrArg (op b) e1452.symm).trans (e5325.trans (congrArg (op (op (op (op a a) a) (op b (op a b)))) e1452)))
  have e10739 : (op (op (op (op a a) a) (op b (op a b))) (op a (op b b))) = (op b (op a (op b b))) := congrArg (fun t => op t (op a (op b b))) e10738.symm
  have e5329 : (op b (op a b)) = (op (op (op (op a a) a) (op b (op a b))) (op a (op b b))) := h (op b (op a b)) a (op b b)
  have e5324 : (op b (op a b)) = (op (op (op (op a a) a) (op b (op a b))) (op a a)) := h (op b (op a b)) a a
  have e10743 : (op (op (op (op a a) a) (op b (op a b))) (op a a)) = (op b (op a a)) := congrArg (fun t => op t (op a a)) e10738.symm
  have e10770 : (op (op (op a a) a) (op b (op a a))) = (op (op (op a a) a) (op b (op a b))) := congrArg (op (op (op a a) a)) (e10743.symm.trans e5324.symm)
  have e515 : b = (op (op (op (op b b) b) b) (op b (op a (op b b)))) := h b b (op a (op b b))
  have e11504 : (op (op a a) a) = (op (op (op b b) b) b) := hinjR b (op a a) _ _ ((congrArg (op (op (op a a) a)) (Eq.refl (op b (op a a)))).trans (((e10770.trans e10738.symm).trans e515).trans (congrArg (op (op (op (op b b) b) b)) (((e10739.symm.trans e5329.symm).trans e5324).trans e10743))))
  have e5808 : (op b (op b a)) = (op (op (op (op a a) a) (op b (op b a))) (op a a)) := h (op b (op b a)) a a
  have e10649 : (op (op (op (op b b) b) (op b (op b b))) (op b (op b b))) = (op b (op b (op b b))) := congrArg (fun t => op t (op b (op b b))) e10648.symm
  have e6319 : (op b (op b b)) = (op (op (op (op b b) b) (op b (op b b))) (op b (op b b))) := h (op b (op b b)) b (op b b)
  have e6314 : (op b (op b b)) = (op (op (op (op b b) b) (op b (op b b))) (op b a)) := h (op b (op b b)) b a
  have e10653 : (op (op (op (op b b) b) (op b (op b b))) (op b a)) = (op b (op b a)) := congrArg (fun t => op t (op b a)) e10648.symm
  have e10674 : (op (op (op b b) b) (op b (op b a))) = (op (op (op b b) b) (op b (op b b))) := congrArg (op (op (op b b) b)) (e10653.symm.trans e6314.symm)
  have e519 : b = (op (op (op (op b b) b) b) (op b (op b (op b b)))) := h b b (op b (op b b))
  have e11433 : (op (op b b) b) = (op (op (op b b) b) b) := hinjR (op (op (op a a) a) (op b (op b a))) (op a a) _ _ ((congrArg (op (op (op b b) b)) e5808.symm).trans (((e10674.trans e10648.symm).trans e519).trans (congrArg (op (op (op (op b b) b) b)) ((((e10649.symm.trans e6319.symm).trans e6314).trans e10653).trans e5808))))
  have e11505 : (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a b) b)) = (op (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) (op (op b a) a)) := congr (congrArg op e11262) (((((((e8667.trans e11350).trans e7236.symm).trans e11504).trans e11433.symm).trans e10515).trans e11250).trans e9040.symm)
  have e11263 : (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b)) = (op (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) (op (op b a) a)) := congr (congrArg op e11262) ((e10515.trans e11250).trans e9040.symm)
  have e11532 : (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op a b)) = (op (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) (op b a)) := congr (congrArg op e11262) (((((e11120.trans e11505).trans e11263.symm).trans e10980.symm).trans e2891).trans e11249)
  have e11270 : (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op b b)) = (op (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) (op b a)) := congr (congrArg op e11262) (e2891.trans e11249)
  exact (((e11348.trans e11532).trans e11270.symm).trans e11248.symm)
end B2Austin.Collapse_E28770

theorem B2Austin.austin_E28770 : _root_.B2Austin.Austin_E28770 :=
  ⟨_root_.ClauseReflect.Cert_E28770.model, _root_.B2Austin.Collapse_E28770.finite_collapse⟩

#print axioms B2Austin.austin_E28770

import Mathlib.Data.Fintype.Card

/-! Finite-collapse certificate (role A1, p8/fincollapse_lean.py). Law: x = y*(x*(x*(y*(z*z))))

-/

namespace FC_one_last

theorem fin_inv {M : Type} [Finite M] (g h : M → M) (H : ∀ b, g (h b) = b) (b : M) : h (g b) = b := by
  have hinj : Function.Injective h := fun a c hac => (H a).symm.trans ((congrArg g hac).trans (H c))
  obtain ⟨c, rfl⟩ := Finite.surjective_of_injective hinj b
  exact congrArg h (H c)

theorem no_nontrivial_finite (M : Type) [Mul M] [Finite M]
    (h : ∀ x y z : M, x = (y * (x * (x * (y * (z * z)))))) :
    ∀ a b : M, a = b := by
  intro a b
  have e0 : ∀ v0 v1 v2 : M, v0 = (v1 * (v0 * (v0 * (v1 * (v2 * v2))))) :=
    fun v0 v1 v2 => (h v0 v1 v2)
  have e1 : ∀ v0 v1 v2 : M, v0 = (v1 * (v0 * (v0 * (v1 * (v2 * v2))))) := by
    intro v0 v1 v2
    exact (e0 v0 v1 v2)
  have e2 : ∀ v0 v1 v2 : M, ((v1 * v0) * ((v1 * v0) * (v1 * (v2 * v2)))) = v0 :=
    fun v0 v1 v2 => fin_inv (fun uu : M => (v1 * uu)) (fun bb : M => (bb * (bb * (v1 * (v2 * v2))))) (fun bb : M => (e1 bb v1 v2).symm) v0
  have e3 : ∀ v0 v1 v2 : M, ((v0 * v1) * ((v0 * v1) * (v0 * (v2 * v2)))) = v1 := by
    intro v0 v1 v2
    exact (e2 v1 v0 v2)
  have e5 : ∀ v0 : M, (v0 * v0) = ((v0 * v0) * (v0 * v0)) := by
    intro v0
    calc (v0 * v0) = ((v0 * v0) * ((v0 * v0) * ((v0 * v0) * ((v0 * v0) * ((v0 * v0) * (v0 * v0)))))) := (e1 (v0 * v0) (v0 * v0) (v0 * v0))
      _ = ((v0 * v0) * (v0 * v0)) := (congrArg (fun qq : M => ((v0 * v0) * qq)) (e1 (v0 * v0) (v0 * v0) v0)).symm
  have e6 : ∀ v0 v1 : M, v0 = ((v1 * v1) * (v0 * (v0 * (v1 * v1)))) := by
    intro v0 v1
    calc v0 = ((v1 * v1) * (v0 * (v0 * ((v1 * v1) * (v1 * v1))))) := (e1 v0 (v1 * v1) v1)
      _ = ((v1 * v1) * (v0 * (v0 * (v1 * v1)))) := (congrArg (fun qq : M => ((v1 * v1) * (v0 * (v0 * qq)))) (e5 v1)).symm
  have e7 : ∀ v0 v1 : M, (((v1 * v1) * v0) * (((v1 * v1) * v0) * (v1 * v1))) = v0 :=
    fun v0 v1 => fin_inv (fun uu : M => ((v1 * v1) * uu)) (fun bb : M => (bb * (bb * (v1 * v1)))) (fun bb : M => (e6 bb v1).symm) v0
  have e8 : ∀ v0 v1 : M, (((v0 * v0) * v1) * (((v0 * v0) * v1) * (v0 * v0))) = v1 := by
    intro v0 v1
    exact (e7 v1 v0)
  have e11 : ∀ v0 v1 v2 : M, v0 = ((v1 * (v2 * v2)) * (v0 * (v0 * (v2 * v2)))) := by
    intro v0 v1 v2
    calc v0 = ((v1 * (v2 * v2)) * (v0 * (v0 * ((v1 * (v2 * v2)) * ((v1 * (v2 * v2)) * (v1 * (v2 * v2))))))) := (e1 v0 (v1 * (v2 * v2)) (v1 * (v2 * v2)))
      _ = ((v1 * (v2 * v2)) * (v0 * (v0 * (v2 * v2)))) := congrArg (fun qq : M => ((v1 * (v2 * v2)) * (v0 * (v0 * qq)))) (e3 v1 (v2 * v2) v2)
  have e13 : ∀ v0 v1 v2 : M, ((v0 * v0) * v1) = ((v2 * (v0 * v0)) * v1) := by
    intro v0 v1 v2
    calc ((v0 * v0) * v1) = ((v2 * (v0 * v0)) * (((v0 * v0) * v1) * (((v0 * v0) * v1) * (v0 * v0)))) := (e11 ((v0 * v0) * v1) v2 v0)
      _ = ((v2 * (v0 * v0)) * v1) := congrArg (fun qq : M => ((v2 * (v0 * v0)) * qq)) (e8 v0 v1)
  have e14 : ∀ v0 v1 : M, (v0 * (v1 * v1)) = (v1 * v1) := by
    intro v0 v1
    calc (v0 * (v1 * v1)) = (a * ((v0 * (v1 * v1)) * ((v0 * (v1 * v1)) * (a * (a * a))))) := (e1 (v0 * (v1 * v1)) a a)
      _ = (a * ((v1 * v1) * ((v0 * (v1 * v1)) * (a * (a * a))))) := (congrArg (fun qq : M => (a * qq)) (e13 v1 ((v0 * (v1 * v1)) * (a * (a * a))) v0)).symm
      _ = (a * ((v1 * v1) * ((v1 * v1) * (a * (a * a))))) := (congrArg (fun qq : M => (a * ((v1 * v1) * qq))) (e13 v1 (a * (a * a)) v0)).symm
      _ = (v1 * v1) := (e1 (v1 * v1) a a).symm
  have e16 : ∀ v0 v1 : M, v0 = (v1 * v1) := by
    intro v0 v1
    calc v0 = (a * (v0 * (v0 * (a * (v1 * v1))))) := (e1 v0 a v1)
      _ = (a * (v0 * (v0 * (v1 * v1)))) := congrArg (fun qq : M => (a * (v0 * (v0 * qq)))) (e14 a v1)
      _ = (a * (v0 * (v1 * v1))) := congrArg (fun qq : M => (a * (v0 * qq))) (e14 v0 v1)
      _ = (a * (v1 * v1)) := congrArg (fun qq : M => (a * qq)) (e14 v0 v1)
      _ = (v1 * v1) := (e14 a v1)
  exact (e16 a a).trans (e16 b a).symm

end FC_one_last

#print axioms FC_one_last.no_nontrivial_finite

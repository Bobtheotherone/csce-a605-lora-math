import Mathlib.Data.Fintype.Card

/-! A1 probe (2026-11-20): the finite-inverse lemma used by every finite-collapse certificate. -/

namespace FinCollapseProbe

theorem fin_inv {M : Type} [Finite M] (g h : M → M) (H : ∀ b, g (h b) = b) (b : M) : h (g b) = b := by
  have hinj : Function.Injective h := fun a c hac => (H a).symm.trans ((congrArg g hac).trans (H c))
  obtain ⟨c, rfl⟩ := Finite.surjective_of_injective hinj b
  exact congrArg h (H c)

-- sanity: x = y * z collapses even without finiteness
theorem probe (M : Type) [Mul M] [Finite M] (h : ∀ x y z : M, x = y * z) : ∀ a b : M, a = b := by
  intro a b
  exact (h a a a).trans (h b a a).symm

end FinCollapseProbe

#print axioms FinCollapseProbe.fin_inv
#print axioms FinCollapseProbe.probe

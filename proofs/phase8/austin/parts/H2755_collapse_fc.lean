import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((y*z)*((y*x)*(y*y)))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:16:38.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 0, "universe": 2, "instances": 8, "truncated": false, "nodes": 26, "merges": 22, "passes": 2, "seconds": 0.0}; 10 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op y z) (op (op y x) (op y y))) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e2 : a = (op (op (op b a) (op (op b a) (op b b))) b) := h a b a
  have e3 : a = (op (op (op b b) (op (op b a) (op b b))) b) := h a b b
  have e10 : (op (op b a) (op (op b a) (op b b))) = (op (op b b) (op (op b a) (op b b))) := hinjR b _ _ ((congrArg (op (op (op b a) (op (op b a) (op b b)))) (Eq.refl b)).trans ((e2.symm.trans e3).trans (congrArg (op (op (op b b) (op (op b a) (op b b)))) (Eq.refl b))))
  have e6 : b = (op (op (op b a) (op (op b b) (op b b))) b) := h b b a
  have e7 : b = (op (op (op b b) (op (op b b) (op b b))) b) := h b b b
  have e8 : (op (op b a) (op (op b b) (op b b))) = (op (op b b) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op (op (op b a) (op (op b b) (op b b)))) (Eq.refl b)).trans ((e6.symm.trans e7).trans (congrArg (op (op (op b b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e12 : (op b a) = (op b b) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op b a)) (Eq.refl (op (op b b) (op b b)))).trans (e8.trans (congrArg (op (op b b)) (Eq.refl (op (op b b) (op b b))))))
  have e13 : (op (op b a) (op b b)) = (op (op b b) (op b b)) := congrArg (fun t => op t (op b b)) e12
  have e14 : (op (op b b) (op (op b a) (op b b))) = (op (op b b) (op (op b b) (op b b))) := congrArg (op (op b b)) e13
  have e15 : (op (op (op b a) (op (op b a) (op b b))) b) = (op (op (op b b) (op (op b b) (op b b))) b) := congrArg (fun t => op t b) (e10.trans e14)
  exact ((e2.trans e15).trans e7.symm)

import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*((x*y)*((x*z)*(y*y)))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:19:57.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 676, "merges": 666, "passes": 2, "seconds": 0.03}; 25 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op (op x y) (op (op x z) (op y y))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e155 : (op b a) = (op b (op (op (op b a) b) (op (op (op b a) (op b b)) (op b b)))) := h (op b a) b (op b b)
  have e267 : a = (op (op (op b a) b) (op (op (op b a) (op b b)) (op b b))) := hinjL b _ _ ((congrArg (fun t => op t a) (Eq.refl b)).trans (e155.trans (congrArg (fun t => op t (op (op (op b a) b) (op (op (op b a) (op b b)) (op b b)))) (Eq.refl b))))
  have e211 : (op b b) = (op (op b b) (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b))))) := h (op b b) (op b b) b
  have e42 : b = (op b (op (op b b) (op (op b a) (op b b)))) := h b b a
  have e43 : b = (op b (op (op b b) (op (op b b) (op b b)))) := h b b b
  have e364 : (op (op b b) (op (op b a) (op b b))) = (op (op b b) (op (op b b) (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op b b) (op (op b a) (op b b)))) (Eq.refl b)).trans ((e42.symm.trans e43).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e544 : (op (op b a) (op b b)) = (op (op b b) (op b b)) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b a) (op b b))) (Eq.refl (op b b))).trans (e364.trans (congrArg (fun t => op t (op (op b b) (op b b))) (Eq.refl (op b b)))))
  have e210 : (op b b) = (op (op b b) (op (op (op b b) (op b b)) (op (op (op b b) a) (op (op b b) (op b b))))) := h (op b b) (op b b) a
  have e220 : (op (op (op b b) (op b b)) (op (op (op b b) a) (op (op b b) (op b b)))) = (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op (op b b) a) (op (op b b) (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e211).trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e404 : (op (op (op b b) a) (op (op b b) (op b b))) = (op (op (op b b) b) (op (op b b) (op b b))) := hinjL (op (op b b) (op b b)) _ _ ((congrArg (fun t => op t (op (op (op b b) a) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b)))).trans (e220.trans (congrArg (fun t => op t (op (op (op b b) b) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b))))))
  have e215 : (op b b) = (op (op b b) (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op b b) (op b b)) (op (op (op b b) a) (op (op b b) (op b b)))) = (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op (op b b) a) (op (op b b) (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e400 : (op (op (op b b) a) (op (op b b) (op b b))) = (op (op (op b b) (op b b)) (op (op b b) (op b b))) := hinjL (op (op b b) (op b b)) _ _ ((congrArg (fun t => op t (op (op (op b b) a) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b)))).trans (e216.trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b))))))
  have e545 : (op (op (op b b) (op b b)) (op (op b b) (op b b))) = (op (op (op b a) (op b b)) (op (op b b) (op b b))) := congrArg (fun t => op t (op (op b b) (op b b))) e544.symm
  have e174 : (op b a) = (op (op b b) (op (op (op b a) (op b b)) (op (op (op b a) a) (op (op b b) (op b b))))) := h (op b a) (op b b) a
  have e179 : (op b a) = (op (op b b) (op (op (op b a) (op b b)) (op (op (op b a) (op b b)) (op (op b b) (op b b))))) := h (op b a) (op b b) (op b b)
  have e247 : (op (op (op b a) (op b b)) (op (op (op b a) a) (op (op b b) (op b b)))) = (op (op (op b a) (op b b)) (op (op (op b a) (op b b)) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b a) (op b b)) (op (op (op b a) a) (op (op b b) (op b b))))) (Eq.refl (op b b))).trans ((e174.symm.trans e179).trans (congrArg (fun t => op t (op (op (op b a) (op b b)) (op (op (op b a) (op b b)) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e430 : (op (op (op b a) a) (op (op b b) (op b b))) = (op (op (op b a) (op b b)) (op (op b b) (op b b))) := hinjL (op (op b a) (op b b)) _ _ ((congrArg (fun t => op t (op (op (op b a) a) (op (op b b) (op b b)))) (Eq.refl (op (op b a) (op b b)))).trans (e247.trans (congrArg (fun t => op t (op (op (op b a) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op (op b a) (op b b))))))
  have e546 : (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b)))) = (op (op (op b a) (op b b)) (op (op (op b a) a) (op (op b b) (op b b)))) := congr (congrArg op e544.symm) (((e404.symm.trans e400).trans e545).trans e430.symm)
  have e547 : (op (op b b) (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b))))) = (op (op b b) (op (op (op b a) (op b b)) (op (op (op b a) (op b b)) (op (op b b) (op b b))))) := congrArg (op (op b b)) (e546.trans e247)
  have e557 : (op (op b b) b) = (op (op b a) b) := congrArg (fun t => op t b) ((e211.trans e547).trans e179.symm)
  have e548 : (op (op (op b b) (op b b)) (op b b)) = (op (op (op b a) (op b b)) (op b b)) := congrArg (fun t => op t (op b b)) e544.symm
  have e558 : (op (op (op b b) b) (op (op (op b b) (op b b)) (op b b))) = (op (op (op b a) b) (op (op (op b a) (op b b)) (op b b))) := congr (congrArg op e557) e548
  have e191 : (op b b) = (op b (op (op (op b b) b) (op (op (op b b) (op b b)) (op b b)))) := h (op b b) b (op b b)
  have e236 : b = (op (op (op b b) b) (op (op (op b b) (op b b)) (op b b))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e191.trans (congrArg (fun t => op t (op (op (op b b) b) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl b))))
  exact ((e267.trans e558.symm).trans e236.symm)

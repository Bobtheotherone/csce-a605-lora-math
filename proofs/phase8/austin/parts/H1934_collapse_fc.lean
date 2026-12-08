import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*(y*(x*(y*(z*y))))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:10:37.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 710, "merges": 709, "passes": 4, "seconds": 0.01}; 87 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op y (op x (op y (op z y)))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e150 : (op b a) = (op b (op b (op (op b a) (op b (op a b))))) := h (op b a) b a
  have e273 : a = (op b (op (op b a) (op b (op a b)))) := hinjL b _ _ ((congrArg (fun t => op t a) (Eq.refl b)).trans (e150.trans (congrArg (fun t => op t (op b (op (op b a) (op b (op a b))))) (Eq.refl b))))
  have e6 : a = (op b (op b (op a (op b (op a b))))) := h a b a
  have e457 : (op b (op a (op b (op a b)))) = (op (op b a) (op b (op a b))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op a (op b (op a b))))) (Eq.refl b)).trans ((e6.symm.trans e273).trans (congrArg (fun t => op t (op (op b a) (op b (op a b)))) (Eq.refl b))))
  have e155 : (op b a) = (op b (op b (op (op b a) (op b (op (op b b) b))))) := h (op b a) b (op b b)
  have e268 : a = (op b (op (op b a) (op b (op (op b b) b)))) := hinjL b _ _ ((congrArg (fun t => op t a) (Eq.refl b)).trans (e155.trans (congrArg (fun t => op t (op b (op (op b a) (op b (op (op b b) b))))) (Eq.refl b))))
  have e452 : (op b (op a (op b (op a b)))) = (op (op b a) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op a (op b (op a b))))) (Eq.refl b)).trans ((e6.symm.trans e268).trans (congrArg (fun t => op t (op (op b a) (op b (op (op b b) b)))) (Eq.refl b))))
  have e175 : (op b a) = (op (op b b) (op (op b b) (op (op b a) (op (op b b) (op b (op b b)))))) := h (op b a) (op b b) b
  have e42 : b = (op b (op b (op b (op b (op a b))))) := h b b a
  have e187 : (op b b) = (op b (op b (op (op b b) (op b (op b b))))) := h (op b b) b b
  have e240 : b = (op b (op (op b b) (op b (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e187.trans (congrArg (fun t => op t (op b (op (op b b) (op b (op b b))))) (Eq.refl b))))
  have e528 : (op b (op b (op b (op a b)))) = (op (op b b) (op b (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op b (op b (op a b))))) (Eq.refl b)).trans ((e42.symm.trans e240).trans (congrArg (fun t => op t (op (op b b) (op b (op b b)))) (Eq.refl b))))
  have e186 : (op b b) = (op b (op b (op (op b b) (op b (op a b))))) := h (op b b) b a
  have e242 : b = (op b (op (op b b) (op b (op a b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e186.trans (congrArg (fun t => op t (op b (op (op b b) (op b (op a b))))) (Eq.refl b))))
  have e426 : (op b (op b (op b (op a b)))) = (op (op b b) (op b (op a b))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op b (op b (op a b))))) (Eq.refl b)).trans ((e42.symm.trans e242).trans (congrArg (fun t => op t (op (op b b) (op b (op a b)))) (Eq.refl b))))
  have e610 : (op b (op b b)) = (op b (op a b)) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b (op b b))) (Eq.refl (op b b))).trans ((e528.symm.trans e426).trans (congrArg (fun t => op t (op b (op a b))) (Eq.refl (op b b)))))
  have e191 : (op b b) = (op b (op b (op (op b b) (op b (op (op b b) b))))) := h (op b b) b (op b b)
  have e236 : b = (op b (op (op b b) (op b (op (op b b) b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e191.trans (congrArg (fun t => op t (op b (op (op b b) (op b (op (op b b) b))))) (Eq.refl b))))
  have e422 : (op b (op b (op b (op a b)))) = (op (op b b) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op b (op b (op a b))))) (Eq.refl b)).trans ((e42.symm.trans e236).trans (congrArg (fun t => op t (op (op b b) (op b (op (op b b) b)))) (Eq.refl b))))
  have e606 : (op b (op b b)) = (op b (op (op b b) b)) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b (op b b))) (Eq.refl (op b b))).trans ((e528.symm.trans e422).trans (congrArg (fun t => op t (op b (op (op b b) b))) (Eq.refl (op b b)))))
  have e636 : (op a b) = (op (op b b) b) := hinjL b _ _ ((congrArg (fun t => op t (op a b)) (Eq.refl b)).trans ((e610.symm.trans e606).trans (congrArg (fun t => op t (op (op b b) b)) (Eq.refl b))))
  have e127 : (op a b) = (op (op a b) (op (op a b) (op (op a b) (op (op a b) (op b (op a b)))))) := h (op a b) (op a b) b
  have e54 : b = (op (op a b) (op (op a b) (op b (op (op a b) (op a (op a b)))))) := h b (op a b) a
  have e55 : b = (op (op a b) (op (op a b) (op b (op (op a b) (op b (op a b)))))) := h b (op a b) b
  have e356 : (op (op a b) (op b (op (op a b) (op a (op a b))))) = (op (op a b) (op b (op (op a b) (op b (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op a b) (op b (op (op a b) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e54.symm.trans e55).trans (congrArg (fun t => op t (op (op a b) (op b (op (op a b) (op b (op a b)))))) (Eq.refl (op a b)))))
  have e56 : b = (op (op a b) (op (op a b) (op b (op (op a b) (op (op a a) (op a b)))))) := h b (op a b) (op a a)
  have e355 : (op (op a b) (op b (op (op a b) (op a (op a b))))) = (op (op a b) (op b (op (op a b) (op (op a a) (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op a b) (op b (op (op a b) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e54.symm.trans e56).trans (congrArg (fun t => op t (op (op a b) (op b (op (op a b) (op (op a a) (op a b)))))) (Eq.refl (op a b)))))
  have e538 : (op b (op (op a b) (op a (op a b)))) = (op b (op (op a b) (op (op a a) (op a b)))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op b (op (op a b) (op a (op a b))))) (Eq.refl (op a b))).trans (e355.trans (congrArg (fun t => op t (op b (op (op a b) (op (op a a) (op a b))))) (Eq.refl (op a b)))))
  have e539 : (op b (op (op a b) (op a (op a b)))) = (op b (op (op a b) (op b (op a b)))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op b (op (op a b) (op a (op a b))))) (Eq.refl (op a b))).trans (e356.trans (congrArg (fun t => op t (op b (op (op a b) (op b (op a b))))) (Eq.refl (op a b)))))
  have e114 : (op a b) = (op b (op b (op (op a b) (op b (op a b))))) := h (op a b) b a
  have e119 : (op a b) = (op b (op b (op (op a b) (op b (op (op b b) b))))) := h (op a b) b (op b b)
  have e299 : (op b (op (op a b) (op b (op a b)))) = (op b (op (op a b) (op b (op (op b b) b)))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op (op a b) (op b (op a b))))) (Eq.refl b)).trans ((e114.symm.trans e119).trans (congrArg (fun t => op t (op b (op (op a b) (op b (op (op b b) b))))) (Eq.refl b))))
  have e198 : (op b b) = (op (op a b) (op (op a b) (op (op b b) (op (op a b) (op a (op a b)))))) := h (op b b) (op a b) a
  have e200 : (op b b) = (op (op a b) (op (op a b) (op (op b b) (op (op a b) (op (op a a) (op a b)))))) := h (op b b) (op a b) (op a a)
  have e229 : (op (op a b) (op (op b b) (op (op a b) (op a (op a b))))) = (op (op a b) (op (op b b) (op (op a b) (op (op a a) (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op a b) (op (op b b) (op (op a b) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e198.symm.trans e200).trans (congrArg (fun t => op t (op (op a b) (op (op b b) (op (op a b) (op (op a a) (op a b)))))) (Eq.refl (op a b)))))
  have e415 : (op (op b b) (op (op a b) (op a (op a b)))) = (op (op b b) (op (op a b) (op (op a a) (op a b)))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a b) (op a (op a b))))) (Eq.refl (op a b))).trans (e229.trans (congrArg (fun t => op t (op (op b b) (op (op a b) (op (op a a) (op a b))))) (Eq.refl (op a b)))))
  have e599 : (op (op a b) (op a (op a b))) = (op (op a b) (op (op a a) (op a b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a b) (op a (op a b)))) (Eq.refl (op b b))).trans (e415.trans (congrArg (fun t => op t (op (op a b) (op (op a a) (op a b)))) (Eq.refl (op b b)))))
  have e630 : (op a (op a b)) = (op (op a a) (op a b)) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op a (op a b))) (Eq.refl (op a b))).trans (e599.trans (congrArg (fun t => op t (op (op a a) (op a b))) (Eq.refl (op a b)))))
  have e203 : (op b b) = (op (op a b) (op (op a b) (op (op b b) (op (op a b) (op (op b b) (op a b)))))) := h (op b b) (op a b) (op b b)
  have e226 : (op (op a b) (op (op b b) (op (op a b) (op a (op a b))))) = (op (op a b) (op (op b b) (op (op a b) (op (op b b) (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op a b) (op (op b b) (op (op a b) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e198.symm.trans e203).trans (congrArg (fun t => op t (op (op a b) (op (op b b) (op (op a b) (op (op b b) (op a b)))))) (Eq.refl (op a b)))))
  have e412 : (op (op b b) (op (op a b) (op a (op a b)))) = (op (op b b) (op (op a b) (op (op b b) (op a b)))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a b) (op a (op a b))))) (Eq.refl (op a b))).trans (e226.trans (congrArg (fun t => op t (op (op b b) (op (op a b) (op (op b b) (op a b))))) (Eq.refl (op a b)))))
  have e596 : (op (op a b) (op a (op a b))) = (op (op a b) (op (op b b) (op a b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a b) (op a (op a b)))) (Eq.refl (op b b))).trans (e412.trans (congrArg (fun t => op t (op (op a b) (op (op b b) (op a b)))) (Eq.refl (op b b)))))
  have e627 : (op a (op a b)) = (op (op b b) (op a b)) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op a (op a b))) (Eq.refl (op a b))).trans (e596.trans (congrArg (fun t => op t (op (op b b) (op a b))) (Eq.refl (op a b)))))
  have e241 : (op (op b b) (op b (op (op b b) (op b (op b b))))) = (op (op b b) b) := congrArg (op (op b b)) e240.symm
  have e637 : (op (op b b) (op (op b b) (op b (op (op b b) (op b (op b b)))))) = (op (op b b) (op a b)) := congrArg (op (op b b)) (e241.trans e636.symm)
  have e67 : b = (op (op b b) (op (op b b) (op b (op (op b b) (op b (op b b)))))) := h b (op b b) b
  have e638 : (op (op a b) (op (op a a) (op a b))) = (op (op a b) b) := congrArg (op (op a b)) (((e630.symm.trans e627).trans e637.symm).trans e67.symm)
  have e199 : (op b b) = (op (op a b) (op (op a b) (op (op b b) (op (op a b) (op b (op a b)))))) := h (op b b) (op a b) b
  have e230 : (op (op a b) (op (op b b) (op (op a b) (op a (op a b))))) = (op (op a b) (op (op b b) (op (op a b) (op b (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op a b) (op (op b b) (op (op a b) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e198.symm.trans e199).trans (congrArg (fun t => op t (op (op a b) (op (op b b) (op (op a b) (op b (op a b)))))) (Eq.refl (op a b)))))
  have e416 : (op (op b b) (op (op a b) (op a (op a b)))) = (op (op b b) (op (op a b) (op b (op a b)))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a b) (op a (op a b))))) (Eq.refl (op a b))).trans (e230.trans (congrArg (fun t => op t (op (op b b) (op (op a b) (op b (op a b))))) (Eq.refl (op a b)))))
  have e600 : (op (op a b) (op a (op a b))) = (op (op a b) (op b (op a b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a b) (op a (op a b)))) (Eq.refl (op b b))).trans (e416.trans (congrArg (fun t => op t (op (op a b) (op b (op a b)))) (Eq.refl (op b b)))))
  have e483 : (op (op a b) (op b (op a b))) = (op (op a b) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op b (op a b)))) (Eq.refl b)).trans (e299.trans (congrArg (fun t => op t (op (op a b) (op b (op (op b b) b)))) (Eq.refl b))))
  have e639 : (op b (op (op a b) b)) = (op b (op (op a b) (op b (op (op b b) b)))) := congrArg (op b) (((e638.symm.trans e599.symm).trans e600).trans e483)
  have e189 : (op b b) = (op b (op b (op (op b b) (op b (op (op a b) b))))) := h (op b b) b (op a b)
  have e238 : b = (op b (op (op b b) (op b (op (op a b) b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e189.trans (congrArg (fun t => op t (op b (op (op b b) (op b (op (op a b) b))))) (Eq.refl b))))
  have e424 : (op b (op b (op b (op a b)))) = (op (op b b) (op b (op (op a b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op b (op b (op a b))))) (Eq.refl b)).trans ((e42.symm.trans e238).trans (congrArg (fun t => op t (op (op b b) (op b (op (op a b) b)))) (Eq.refl b))))
  have e608 : (op b (op b b)) = (op b (op (op a b) b)) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b (op b b))) (Eq.refl (op b b))).trans ((e528.symm.trans e424).trans (congrArg (fun t => op t (op b (op (op a b) b))) (Eq.refl (op b b)))))
  have e617 : (op a (op a b)) = (op b (op (op b b) b)) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op a (op a b))) (Eq.refl (op a b))).trans ((e600.trans e483).trans (congrArg (fun t => op t (op b (op (op b b) b))) (Eq.refl (op a b)))))
  have e640 : (op (op a b) (op b (op (op a b) (op (op a a) (op a b))))) = (op (op a b) b) := congrArg (op (op a b)) (((((((((e538.symm.trans e539).trans e299).trans e639.symm).trans e608.symm).trans e606).trans e617.symm).trans e627).trans e637.symm).trans e67.symm)
  have e641 : (op (op a b) (op (op a b) (op b (op (op a b) (op b (op a b)))))) = (op (op a b) (op (op a b) (op b (op a b)))) := congrArg (op (op a b)) (((((e356.symm.trans e355).trans e640).trans e638.symm).trans e599.symm).trans e600)
  have e642 : (op (op a b) (op (op a b) (op (op a b) (op b (op a b))))) = (op (op a b) b) := congrArg (op (op a b)) (e641.symm.trans e55.symm)
  have e643 : (op (op a b) (op (op a b) (op (op a b) (op (op a b) (op b (op a b)))))) = (op (op a b) (op (op a b) (op b (op a b)))) := congrArg (op (op a b)) (((e642.trans e638.symm).trans e599.symm).trans e600)
  have e644 : (op b (op (op b b) b)) = (op b b) := congrArg (op b) ((((e636.symm.trans e127).trans e643).trans e641.symm).trans e55.symm)
  have e174 : (op b a) = (op (op b b) (op (op b b) (op (op b a) (op (op b b) (op a (op b b)))))) := h (op b a) (op b b) a
  have e252 : (op (op b b) (op (op b a) (op (op b b) (op a (op b b))))) = (op (op b b) (op (op b a) (op (op b b) (op b (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b a) (op (op b b) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e174.symm.trans e175).trans (congrArg (fun t => op t (op (op b b) (op (op b a) (op (op b b) (op b (op b b)))))) (Eq.refl (op b b)))))
  have e210 : (op b b) = (op (op b b) (op (op b b) (op (op b b) (op (op b b) (op a (op b b)))))) := h (op b b) (op b b) a
  have e212 : (op b b) = (op (op b b) (op (op b b) (op (op b b) (op (op b b) (op (op a a) (op b b)))))) := h (op b b) (op b b) (op a a)
  have e219 : (op (op b b) (op (op b b) (op (op b b) (op a (op b b))))) = (op (op b b) (op (op b b) (op (op b b) (op (op a a) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b b) (op (op b b) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e210.symm.trans e212).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op b b) (op (op a a) (op b b)))))) (Eq.refl (op b b)))))
  have e405 : (op (op b b) (op (op b b) (op a (op b b)))) = (op (op b b) (op (op b b) (op (op a a) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b b) (op a (op b b))))) (Eq.refl (op b b))).trans (e219.trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op a a) (op b b))))) (Eq.refl (op b b)))))
  have e589 : (op (op b b) (op a (op b b))) = (op (op b b) (op (op a a) (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op a (op b b)))) (Eq.refl (op b b))).trans (e405.trans (congrArg (fun t => op t (op (op b b) (op (op a a) (op b b)))) (Eq.refl (op b b)))))
  have e211 : (op b b) = (op (op b b) (op (op b b) (op (op b b) (op (op b b) (op b (op b b)))))) := h (op b b) (op b b) b
  have e220 : (op (op b b) (op (op b b) (op (op b b) (op a (op b b))))) = (op (op b b) (op (op b b) (op (op b b) (op b (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b b) (op (op b b) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e210.symm.trans e211).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op b b) (op b (op b b)))))) (Eq.refl (op b b)))))
  have e406 : (op (op b b) (op (op b b) (op a (op b b)))) = (op (op b b) (op (op b b) (op b (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b b) (op a (op b b))))) (Eq.refl (op b b))).trans (e220.trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op b (op b b))))) (Eq.refl (op b b)))))
  have e590 : (op (op b b) (op a (op b b))) = (op (op b b) (op b (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op a (op b b)))) (Eq.refl (op b b))).trans (e406.trans (congrArg (fun t => op t (op (op b b) (op b (op b b)))) (Eq.refl (op b b)))))
  have e653 : (op (op b b) (op b (op (op b b) b))) = (op b b) := congr (congrArg op ((((e644.symm.trans e617.symm).trans e627).trans e637.symm).trans e67.symm)) (((e617.symm.trans e627).trans e637.symm).trans e67.symm)
  have e654 : (op (op b a) (op (op b b) (op (op a a) (op b b)))) = (op (op b a) b) := congrArg (op (op b a)) (((((((((e589.symm.trans e590).trans e528.symm).trans e422).trans e653).trans e644.symm).trans e617.symm).trans e627).trans e637.symm).trans e67.symm)
  have e176 : (op b a) = (op (op b b) (op (op b b) (op (op b a) (op (op b b) (op (op a a) (op b b)))))) := h (op b a) (op b b) (op a a)
  have e251 : (op (op b b) (op (op b a) (op (op b b) (op a (op b b))))) = (op (op b b) (op (op b a) (op (op b b) (op (op a a) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b a) (op (op b b) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e174.symm.trans e176).trans (congrArg (fun t => op t (op (op b b) (op (op b a) (op (op b b) (op (op a a) (op b b)))))) (Eq.refl (op b b)))))
  have e435 : (op (op b a) (op (op b b) (op a (op b b)))) = (op (op b a) (op (op b b) (op (op a a) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b a) (op (op b b) (op a (op b b))))) (Eq.refl (op b b))).trans (e251.trans (congrArg (fun t => op t (op (op b a) (op (op b b) (op (op a a) (op b b))))) (Eq.refl (op b b)))))
  have e655 : (op b (op (op b a) b)) = (op (op b b) (op (op b a) (op (op b b) (op a (op b b))))) := congr (congrArg op ((((e67.trans e637).trans e627.symm).trans e617).trans e644)) (e654.symm.trans e435.symm)
  have e190 : (op b b) = (op b (op b (op (op b b) (op b (op (op b a) b))))) := h (op b b) b (op b a)
  have e237 : b = (op b (op (op b b) (op b (op (op b a) b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e190.trans (congrArg (fun t => op t (op b (op (op b b) (op b (op (op b a) b))))) (Eq.refl b))))
  have e423 : (op b (op b (op b (op a b)))) = (op (op b b) (op b (op (op b a) b))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op b (op b (op a b))))) (Eq.refl b)).trans ((e42.symm.trans e237).trans (congrArg (fun t => op t (op (op b b) (op b (op (op b a) b)))) (Eq.refl b))))
  have e607 : (op b (op b b)) = (op b (op (op b a) b)) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b (op b b))) (Eq.refl (op b b))).trans ((e528.symm.trans e423).trans (congrArg (fun t => op t (op b (op (op b a) b))) (Eq.refl (op b b)))))
  have e656 : (op (op b b) (op (op b b) (op (op b a) (op (op b b) (op b (op b b)))))) = (op b b) := congr (congrArg op ((((e644.symm.trans e617.symm).trans e627).trans e637.symm).trans e67.symm)) (((((((e252.symm.trans e655.symm).trans e607.symm).trans e606).trans e617.symm).trans e627).trans e637.symm).trans e67.symm)
  have e664 : (op (op b a) (op b (op (op b b) b))) = (op b b) := congr (congrArg op ((((((e175.trans e656).trans e644.symm).trans e617.symm).trans e627).trans e637.symm).trans e67.symm)) (((e617.symm.trans e627).trans e637.symm).trans e67.symm)
  have e665 : (op b (op (op b a) (op b (op a b)))) = (op b b) := congrArg (op b) (((((((e457.symm.trans e452).trans e664).trans e644.symm).trans e617.symm).trans e627).trans e637.symm).trans e67.symm)
  exact ((((((e273.trans e665).trans e644.symm).trans e617.symm).trans e627).trans e637.symm).trans e67.symm)

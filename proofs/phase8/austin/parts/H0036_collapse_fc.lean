import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (y*y)*((x*y)*((z*(y*y))*y))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:03:24.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 22702, "merges": 22655, "passes": 2, "seconds": 0.38}; 25 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op y y) (op (op x y) (op (op z (op y y)) y)))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op (op p0 p0) s = op (op p0 p0) t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op (op p0 p0))).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e131 : a = (op (op (op b b) (op b b)) (op (op a (op b b)) (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b)))) := h a (op b b) (op (op b b) b)
  have e594 : b = (op (op (op b b) (op b b)) (op (op b (op b b)) (op (op a (op (op b b) (op b b))) (op b b)))) := h b (op b b) a
  have e595 : b = (op (op (op b b) (op b b)) (op (op b (op b b)) (op (op b (op (op b b) (op b b))) (op b b)))) := h b (op b b) b
  have e20248 : (op (op b (op b b)) (op (op a (op (op b b) (op b b))) (op b b))) = (op (op b (op b b)) (op (op b (op (op b b) (op b b))) (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b (op b b)) (op (op a (op (op b b) (op b b))) (op b b)))) (Eq.refl (op (op b b) (op b b)))).trans ((e594.symm.trans e595).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b (op (op b b) (op b b))) (op b b)))) (Eq.refl (op (op b b) (op b b))))))
  have e615 : b = (op (op (op b b) (op b b)) (op (op b (op b b)) (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b)))) := h b (op b b) (op (op b b) b)
  have e20228 : (op (op b (op b b)) (op (op a (op (op b b) (op b b))) (op b b))) = (op (op b (op b b)) (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b (op b b)) (op (op a (op (op b b) (op b b))) (op b b)))) (Eq.refl (op (op b b) (op b b)))).trans ((e594.symm.trans e615).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b)))) (Eq.refl (op (op b b) (op b b))))))
  have e6315 : (op b (op b b)) = (op (op b b) (op (op (op b (op b b)) b) (op (op b (op b b)) b))) := h (op b (op b b)) b b
  have e6314 : (op b (op b b)) = (op (op b b) (op (op (op b (op b b)) b) (op (op a (op b b)) b))) := h (op b (op b b)) b a
  have e14788 : (op (op (op b (op b b)) b) (op (op a (op b b)) b)) = (op (op (op b (op b b)) b) (op (op b (op b b)) b)) := hinjL b _ _ ((congrArg (fun t => op t (op (op (op b (op b b)) b) (op (op a (op b b)) b))) (Eq.refl (op b b))).trans ((e6314.symm.trans e6315).trans (congrArg (fun t => op t (op (op (op b (op b b)) b) (op (op b (op b b)) b))) (Eq.refl (op b b)))))
  have e6335 : (op b (op b b)) = (op (op b b) (op (op (op b (op b b)) b) (op (op (op (op b b) b) (op b b)) b))) := h (op b (op b b)) b (op (op b b) b)
  have e14768 : (op (op (op b (op b b)) b) (op (op a (op b b)) b)) = (op (op (op b (op b b)) b) (op (op (op (op b b) b) (op b b)) b)) := hinjL b _ _ ((congrArg (fun t => op t (op (op (op b (op b b)) b) (op (op a (op b b)) b))) (Eq.refl (op b b))).trans ((e6314.symm.trans e6335).trans (congrArg (fun t => op t (op (op (op b (op b b)) b) (op (op (op (op b b) b) (op b b)) b))) (Eq.refl (op b b)))))
  have e506 : b = (op (op b b) (op (op b b) (op (op a (op b b)) b))) := h b b a
  have e507 : b = (op (op b b) (op (op b b) (op (op b (op b b)) b))) := h b b b
  have e20332 : (op (op b b) (op (op a (op b b)) b)) = (op (op b b) (op (op b (op b b)) b)) := hinjL b _ _ ((congrArg (fun t => op t (op (op b b) (op (op a (op b b)) b))) (Eq.refl (op b b))).trans ((e506.symm.trans e507).trans (congrArg (fun t => op t (op (op b b) (op (op b (op b b)) b))) (Eq.refl (op b b)))))
  have e21256 : (op (op a (op b b)) b) = (op (op b (op b b)) b) := hinjL b _ _ ((congrArg (fun t => op t (op (op a (op b b)) b)) (Eq.refl (op b b))).trans (e20332.trans (congrArg (fun t => op t (op (op b (op b b)) b)) (Eq.refl (op b b)))))
  have e527 : b = (op (op b b) (op (op b b) (op (op (op (op b b) b) (op b b)) b))) := h b b (op (op b b) b)
  have e20312 : (op (op b b) (op (op a (op b b)) b)) = (op (op b b) (op (op (op (op b b) b) (op b b)) b)) := hinjL b _ _ ((congrArg (fun t => op t (op (op b b) (op (op a (op b b)) b))) (Eq.refl (op b b))).trans ((e506.symm.trans e527).trans (congrArg (fun t => op t (op (op b b) (op (op (op (op b b) b) (op b b)) b))) (Eq.refl (op b b)))))
  have e21236 : (op (op a (op b b)) b) = (op (op (op (op b b) b) (op b b)) b) := hinjL b _ _ ((congrArg (fun t => op t (op (op a (op b b)) b)) (Eq.refl (op b b))).trans (e20312.trans (congrArg (fun t => op t (op (op (op (op b b) b) (op b b)) b)) (Eq.refl (op b b)))))
  have e21257 : (op (op (op b (op b b)) b) (op (op (op (op b b) b) (op b b)) b)) = (op (op (op a (op b b)) b) (op (op a (op b b)) b)) := congr (congrArg op e21256.symm) e21236.symm
  have e4378 : (op a (op b b)) = (op (op b b) (op (op (op a (op b b)) b) (op (op a (op b b)) b))) := h (op a (op b b)) b a
  have e4399 : (op a (op b b)) = (op (op b b) (op (op (op a (op b b)) b) (op (op (op (op b b) b) (op b b)) b))) := h (op a (op b b)) b (op (op b b) b)
  have e16616 : (op (op (op a (op b b)) b) (op (op a (op b b)) b)) = (op (op (op a (op b b)) b) (op (op (op (op b b) b) (op b b)) b)) := hinjL b _ _ ((congrArg (fun t => op t (op (op (op a (op b b)) b) (op (op a (op b b)) b))) (Eq.refl (op b b))).trans ((e4378.symm.trans e4399).trans (congrArg (fun t => op t (op (op (op a (op b b)) b) (op (op (op (op b b) b) (op b b)) b))) (Eq.refl (op b b)))))
  have e21258 : (op (op b b) (op (op (op b (op b b)) b) (op (op b (op b b)) b))) = (op (op b b) (op (op (op a (op b b)) b) (op (op (op (op b b) b) (op b b)) b))) := congrArg (op (op b b)) (((e14788.symm.trans e14768).trans e21257).trans e16616)
  have e21315 : (op (op b (op b b)) (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b))) = (op (op a (op b b)) (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b))) := congrArg (fun t => op t (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b))) ((e6315.trans e21258).trans e4399.symm)
  have e21316 : (op (op (op b b) (op b b)) (op (op b (op b b)) (op (op b (op (op b b) (op b b))) (op b b)))) = (op (op (op b b) (op b b)) (op (op a (op b b)) (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b)))) := congrArg (op (op (op b b) (op b b))) ((e20248.symm.trans e20228).trans e21315)
  exact ((e131.trans e21316.symm).trans e595.symm)

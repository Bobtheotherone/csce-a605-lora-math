import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*((x*(y*y))*(y*(z*y)))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:16:38.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 522, "merges": 521, "passes": 3, "seconds": 0.01}; 45 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op (op x (op y y)) (op y (op z y))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e7 : a = (op b (op (op a (op b b)) (op b (op b b)))) := h a b b
  have e6 : a = (op b (op (op a (op b b)) (op b (op a b)))) := h a b a
  have e394 : (op (op a (op b b)) (op b (op a b))) = (op (op a (op b b)) (op b (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op b (op a b)))) (Eq.refl b)).trans ((e6.symm.trans e7).trans (congrArg (fun t => op t (op (op a (op b b)) (op b (op b b)))) (Eq.refl b))))
  have e11 : a = (op b (op (op a (op b b)) (op b (op (op b b) b)))) := h a b (op b b)
  have e390 : (op (op a (op b b)) (op b (op a b))) = (op (op a (op b b)) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op b (op a b)))) (Eq.refl b)).trans ((e6.symm.trans e11).trans (congrArg (fun t => op t (op (op a (op b b)) (op b (op (op b b) b)))) (Eq.refl b))))
  have e210 : (op b b) = (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op a (op b b))))) := h (op b b) (op b b) a
  have e215 : (op b b) = (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op (op b b) (op b b))))) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op a (op b b)))) = (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op a (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (fun t => op t (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e400 : (op (op b b) (op a (op b b))) = (op (op b b) (op (op b b) (op b b))) := hinjL (op (op b b) (op (op b b) (op b b))) _ _ ((congrArg (fun t => op t (op (op b b) (op a (op b b)))) (Eq.refl (op (op b b) (op (op b b) (op b b))))).trans (e216.trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op (op b b) (op b b)))))))
  have e430 : (op a (op b b)) = (op (op b b) (op b b)) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op b b))) (Eq.refl (op b b))).trans (e400.trans (congrArg (fun t => op t (op (op b b) (op b b))) (Eq.refl (op b b)))))
  have e431 : (op (op a (op b b)) (op b (op (op b b) b))) = (op (op (op b b) (op b b)) (op b (op (op b b) b))) := congrArg (fun t => op t (op b (op (op b b) b))) e430
  have e191 : (op b b) = (op b (op (op (op b b) (op b b)) (op b (op (op b b) b)))) := h (op b b) b (op b b)
  have e236 : b = (op (op (op b b) (op b b)) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e191.trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op b (op (op b b) b)))) (Eq.refl b))))
  have e432 : (op b (op (op a (op b b)) (op b (op b b)))) = (op b b) := congrArg (op b) (((e394.symm.trans e390).trans e431).trans e236.symm)
  have e60 : b = (op (op b a) (op (op b (op (op b a) (op b a))) (op (op b a) (op a (op b a))))) := h b (op b a) a
  have e61 : b = (op (op b a) (op (op b (op (op b a) (op b a))) (op (op b a) (op b (op b a))))) := h b (op b a) b
  have e349 : (op (op b (op (op b a) (op b a))) (op (op b a) (op a (op b a)))) = (op (op b (op (op b a) (op b a))) (op (op b a) (op b (op b a)))) := hinjL (op b a) _ _ ((congrArg (fun t => op t (op (op b (op (op b a) (op b a))) (op (op b a) (op a (op b a))))) (Eq.refl (op b a))).trans ((e60.symm.trans e61).trans (congrArg (fun t => op t (op (op b (op (op b a) (op b a))) (op (op b a) (op b (op b a))))) (Eq.refl (op b a)))))
  have e65 : b = (op (op b a) (op (op b (op (op b a) (op b a))) (op (op b a) (op (op b b) (op b a))))) := h b (op b a) (op b b)
  have e345 : (op (op b (op (op b a) (op b a))) (op (op b a) (op a (op b a)))) = (op (op b (op (op b a) (op b a))) (op (op b a) (op (op b b) (op b a)))) := hinjL (op b a) _ _ ((congrArg (fun t => op t (op (op b (op (op b a) (op b a))) (op (op b a) (op a (op b a))))) (Eq.refl (op b a))).trans ((e60.symm.trans e65).trans (congrArg (fun t => op t (op (op b (op (op b a) (op b a))) (op (op b a) (op (op b b) (op b a))))) (Eq.refl (op b a)))))
  have e460 : (op b (op b b)) = (op b a) := congrArg (op b) (e432.symm.trans e7.symm)
  have e186 : (op b b) = (op b (op (op (op b b) (op b b)) (op b (op a b)))) := h (op b b) b a
  have e241 : b = (op (op (op b b) (op b b)) (op b (op a b))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e186.trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op b (op a b)))) (Eq.refl b))))
  have e420 : (op b (op a b)) = (op b (op (op b b) b)) := hinjL (op (op b b) (op b b)) _ _ ((congrArg (fun t => op t (op b (op a b))) (Eq.refl (op (op b b) (op b b)))).trans ((e241.symm.trans e236).trans (congrArg (fun t => op t (op b (op (op b b) b))) (Eq.refl (op (op b b) (op b b))))))
  have e187 : (op b b) = (op b (op (op (op b b) (op b b)) (op b (op b b)))) := h (op b b) b b
  have e240 : b = (op (op (op b b) (op b b)) (op b (op b b))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e187.trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op b (op b b)))) (Eq.refl b))))
  have e424 : (op b (op a b)) = (op b (op b b)) := hinjL (op (op b b) (op b b)) _ _ ((congrArg (fun t => op t (op b (op a b))) (Eq.refl (op (op b b) (op b b)))).trans ((e241.symm.trans e240).trans (congrArg (fun t => op t (op b (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e463 : (op (op b (op b b)) (op b (op (op b b) b))) = (op (op b a) (op b a)) := congr (congrArg op e460) ((e420.symm.trans e424).trans e460)
  have e464 : (op b (op (op b a) (op b a))) = (op b (op (op b (op b b)) (op b (op (op b b) b)))) := congrArg (op b) e463.symm
  have e47 : b = (op b (op (op b (op b b)) (op b (op (op b b) b)))) := h b b (op b b)
  have e204 : (op b b) = (op (op b a) (op (op (op b b) (op (op b a) (op b a))) (op (op b a) (op a (op b a))))) := h (op b b) (op b a) a
  have e209 : (op b b) = (op (op b a) (op (op (op b b) (op (op b a) (op b a))) (op (op b a) (op (op b b) (op b a))))) := h (op b b) (op b a) (op b b)
  have e221 : (op (op (op b b) (op (op b a) (op b a))) (op (op b a) (op a (op b a)))) = (op (op (op b b) (op (op b a) (op b a))) (op (op b a) (op (op b b) (op b a)))) := hinjL (op b a) _ _ ((congrArg (fun t => op t (op (op (op b b) (op (op b a) (op b a))) (op (op b a) (op a (op b a))))) (Eq.refl (op b a))).trans ((e204.symm.trans e209).trans (congrArg (fun t => op t (op (op (op b b) (op (op b a) (op b a))) (op (op b a) (op (op b b) (op b a))))) (Eq.refl (op b a)))))
  have e405 : (op (op b a) (op a (op b a))) = (op (op b a) (op (op b b) (op b a))) := hinjL (op (op b b) (op (op b a) (op b a))) _ _ ((congrArg (fun t => op t (op (op b a) (op a (op b a)))) (Eq.refl (op (op b b) (op (op b a) (op b a))))).trans (e221.trans (congrArg (fun t => op t (op (op b a) (op (op b b) (op b a)))) (Eq.refl (op (op b b) (op (op b a) (op b a)))))))
  have e206 : (op b b) = (op (op b a) (op (op (op b b) (op (op b a) (op b a))) (op (op b a) (op (op a a) (op b a))))) := h (op b b) (op b a) (op a a)
  have e224 : (op (op (op b b) (op (op b a) (op b a))) (op (op b a) (op a (op b a)))) = (op (op (op b b) (op (op b a) (op b a))) (op (op b a) (op (op a a) (op b a)))) := hinjL (op b a) _ _ ((congrArg (fun t => op t (op (op (op b b) (op (op b a) (op b a))) (op (op b a) (op a (op b a))))) (Eq.refl (op b a))).trans ((e204.symm.trans e206).trans (congrArg (fun t => op t (op (op (op b b) (op (op b a) (op b a))) (op (op b a) (op (op a a) (op b a))))) (Eq.refl (op b a)))))
  have e408 : (op (op b a) (op a (op b a))) = (op (op b a) (op (op a a) (op b a))) := hinjL (op (op b b) (op (op b a) (op b a))) _ _ ((congrArg (fun t => op t (op (op b a) (op a (op b a)))) (Eq.refl (op (op b b) (op (op b a) (op b a))))).trans (e224.trans (congrArg (fun t => op t (op (op b a) (op (op a a) (op b a)))) (Eq.refl (op (op b b) (op (op b a) (op b a)))))))
  have e446 : (op (op b b) (op b b)) = (op a a) := congr (congrArg op (e432.symm.trans e7.symm)) (e432.symm.trans e7.symm)
  have e461 : (op (op (op b b) (op b b)) (op b (op b b))) = (op (op a a) (op b a)) := congr (congrArg op e446) e460
  have e462 : (op (op b a) (op (op a a) (op b a))) = (op (op b a) b) := congrArg (op (op b a)) (e461.symm.trans e240.symm)
  have e465 : (op (op b (op (op b a) (op b a))) (op (op b a) (op (op b b) (op b a)))) = (op b (op (op b a) b)) := congr (congrArg op (e464.trans e47.symm)) ((e405.symm.trans e408).trans e462)
  have e190 : (op b b) = (op b (op (op (op b b) (op b b)) (op b (op (op b a) b)))) := h (op b b) b (op b a)
  have e237 : b = (op (op (op b b) (op b b)) (op b (op (op b a) b))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e190.trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op b (op (op b a) b)))) (Eq.refl b))))
  have e421 : (op b (op a b)) = (op b (op (op b a) b)) := hinjL (op (op b b) (op b b)) _ _ ((congrArg (fun t => op t (op b (op a b))) (Eq.refl (op (op b b) (op b b)))).trans ((e241.symm.trans e237).trans (congrArg (fun t => op t (op b (op (op b a) b))) (Eq.refl (op (op b b) (op b b))))))
  have e466 : (op (op b a) (op (op b (op (op b a) (op b a))) (op (op b a) (op b (op b a))))) = (op (op b a) (op b a)) := congrArg (op (op b a)) (((((e349.symm.trans e345).trans e465).trans e421.symm).trans e424).trans e460)
  have e470 : (op b (op (op b a) (op b a))) = (op b b) := congrArg (op b) (e466.symm.trans e61.symm)
  exact ((((e7.trans e432).trans e470.symm).trans e464).trans e47.symm)

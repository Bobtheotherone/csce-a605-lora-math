import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((y*z)*y)*((y*y)*x))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:06:35.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 522, "merges": 521, "passes": 3, "seconds": 0.01}; 45 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y z) y) (op (op y y) x)) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e7 : a = (op (op (op (op b b) b) (op (op b b) a)) b) := h a b b
  have e6 : a = (op (op (op (op b a) b) (op (op b b) a)) b) := h a b a
  have e394 : (op (op (op b a) b) (op (op b b) a)) = (op (op (op b b) b) (op (op b b) a)) := hinjR b _ _ ((congrArg (op (op (op (op b a) b) (op (op b b) a))) (Eq.refl b)).trans ((e6.symm.trans e7).trans (congrArg (op (op (op (op b b) b) (op (op b b) a))) (Eq.refl b))))
  have e11 : a = (op (op (op (op b (op b b)) b) (op (op b b) a)) b) := h a b (op b b)
  have e390 : (op (op (op b a) b) (op (op b b) a)) = (op (op (op b (op b b)) b) (op (op b b) a)) := hinjR b _ _ ((congrArg (op (op (op (op b a) b) (op (op b b) a))) (Eq.refl b)).trans ((e6.symm.trans e11).trans (congrArg (op (op (op (op b (op b b)) b) (op (op b b) a))) (Eq.refl b))))
  have e210 : (op b b) = (op (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) := h (op b b) (op b b) a
  have e215 : (op b b) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b)))))
  have e400 : (op (op (op b b) a) (op b b)) = (op (op (op b b) (op b b)) (op b b)) := hinjR (op (op (op b b) (op b b)) (op b b)) _ _ ((congrArg (op (op (op (op b b) a) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op b b)))).trans (e216.trans (congrArg (op (op (op (op b b) (op b b)) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op b b))))))
  have e430 : (op (op b b) a) = (op (op b b) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op b b))).trans (e400.trans (congrArg (op (op (op b b) (op b b))) (Eq.refl (op b b)))))
  have e431 : (op (op (op b (op b b)) b) (op (op b b) a)) = (op (op (op b (op b b)) b) (op (op b b) (op b b))) := congrArg (op (op (op b (op b b)) b)) e430
  have e191 : (op b b) = (op (op (op (op b (op b b)) b) (op (op b b) (op b b))) b) := h (op b b) b (op b b)
  have e236 : b = (op (op (op b (op b b)) b) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e191.trans (congrArg (op (op (op (op b (op b b)) b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e432 : (op (op (op (op b b) b) (op (op b b) a)) b) = (op b b) := congrArg (fun t => op t b) (((e394.symm.trans e390).trans e431).trans e236.symm)
  have e54 : b = (op (op (op (op (op a b) a) (op a b)) (op (op (op a b) (op a b)) b)) (op a b)) := h b (op a b) a
  have e55 : b = (op (op (op (op (op a b) b) (op a b)) (op (op (op a b) (op a b)) b)) (op a b)) := h b (op a b) b
  have e354 : (op (op (op (op a b) a) (op a b)) (op (op (op a b) (op a b)) b)) = (op (op (op (op a b) b) (op a b)) (op (op (op a b) (op a b)) b)) := hinjR (op a b) _ _ ((congrArg (op (op (op (op (op a b) a) (op a b)) (op (op (op a b) (op a b)) b))) (Eq.refl (op a b))).trans ((e54.symm.trans e55).trans (congrArg (op (op (op (op (op a b) b) (op a b)) (op (op (op a b) (op a b)) b))) (Eq.refl (op a b)))))
  have e59 : b = (op (op (op (op (op a b) (op b b)) (op a b)) (op (op (op a b) (op a b)) b)) (op a b)) := h b (op a b) (op b b)
  have e350 : (op (op (op (op a b) a) (op a b)) (op (op (op a b) (op a b)) b)) = (op (op (op (op a b) (op b b)) (op a b)) (op (op (op a b) (op a b)) b)) := hinjR (op a b) _ _ ((congrArg (op (op (op (op (op a b) a) (op a b)) (op (op (op a b) (op a b)) b))) (Eq.refl (op a b))).trans ((e54.symm.trans e59).trans (congrArg (op (op (op (op (op a b) (op b b)) (op a b)) (op (op (op a b) (op a b)) b))) (Eq.refl (op a b)))))
  have e198 : (op b b) = (op (op (op (op (op a b) a) (op a b)) (op (op (op a b) (op a b)) (op b b))) (op a b)) := h (op b b) (op a b) a
  have e203 : (op b b) = (op (op (op (op (op a b) (op b b)) (op a b)) (op (op (op a b) (op a b)) (op b b))) (op a b)) := h (op b b) (op a b) (op b b)
  have e226 : (op (op (op (op a b) a) (op a b)) (op (op (op a b) (op a b)) (op b b))) = (op (op (op (op a b) (op b b)) (op a b)) (op (op (op a b) (op a b)) (op b b))) := hinjR (op a b) _ _ ((congrArg (op (op (op (op (op a b) a) (op a b)) (op (op (op a b) (op a b)) (op b b)))) (Eq.refl (op a b))).trans ((e198.symm.trans e203).trans (congrArg (op (op (op (op (op a b) (op b b)) (op a b)) (op (op (op a b) (op a b)) (op b b)))) (Eq.refl (op a b)))))
  have e410 : (op (op (op a b) a) (op a b)) = (op (op (op a b) (op b b)) (op a b)) := hinjR (op (op (op a b) (op a b)) (op b b)) _ _ ((congrArg (op (op (op (op a b) a) (op a b))) (Eq.refl (op (op (op a b) (op a b)) (op b b)))).trans (e226.trans (congrArg (op (op (op (op a b) (op b b)) (op a b))) (Eq.refl (op (op (op a b) (op a b)) (op b b))))))
  have e200 : (op b b) = (op (op (op (op (op a b) (op a a)) (op a b)) (op (op (op a b) (op a b)) (op b b))) (op a b)) := h (op b b) (op a b) (op a a)
  have e229 : (op (op (op (op a b) a) (op a b)) (op (op (op a b) (op a b)) (op b b))) = (op (op (op (op a b) (op a a)) (op a b)) (op (op (op a b) (op a b)) (op b b))) := hinjR (op a b) _ _ ((congrArg (op (op (op (op (op a b) a) (op a b)) (op (op (op a b) (op a b)) (op b b)))) (Eq.refl (op a b))).trans ((e198.symm.trans e200).trans (congrArg (op (op (op (op (op a b) (op a a)) (op a b)) (op (op (op a b) (op a b)) (op b b)))) (Eq.refl (op a b)))))
  have e413 : (op (op (op a b) a) (op a b)) = (op (op (op a b) (op a a)) (op a b)) := hinjR (op (op (op a b) (op a b)) (op b b)) _ _ ((congrArg (op (op (op (op a b) a) (op a b))) (Eq.refl (op (op (op a b) (op a b)) (op b b)))).trans (e229.trans (congrArg (op (op (op (op a b) (op a a)) (op a b))) (Eq.refl (op (op (op a b) (op a b)) (op b b))))))
  have e460 : (op (op b b) b) = (op a b) := congrArg (fun t => op t b) (e432.symm.trans e7.symm)
  have e446 : (op (op b b) (op b b)) = (op a a) := congr (congrArg op (e432.symm.trans e7.symm)) (e432.symm.trans e7.symm)
  have e461 : (op (op (op b b) b) (op (op b b) (op b b))) = (op (op a b) (op a a)) := congr (congrArg op e460) e446
  have e187 : (op b b) = (op (op (op (op b b) b) (op (op b b) (op b b))) b) := h (op b b) b b
  have e240 : b = (op (op (op b b) b) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e187.trans (congrArg (op (op (op (op b b) b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e462 : (op (op (op a b) (op a a)) (op a b)) = (op b (op a b)) := congrArg (fun t => op t (op a b)) (e461.symm.trans e240.symm)
  have e186 : (op b b) = (op (op (op (op b a) b) (op (op b b) (op b b))) b) := h (op b b) b a
  have e241 : b = (op (op (op b a) b) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e186.trans (congrArg (op (op (op (op b a) b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e420 : (op (op b a) b) = (op (op b (op b b)) b) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op (op b a) b)) (Eq.refl (op (op b b) (op b b)))).trans ((e241.symm.trans e236).trans (congrArg (op (op (op b (op b b)) b)) (Eq.refl (op (op b b) (op b b))))))
  have e424 : (op (op b a) b) = (op (op b b) b) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op (op b a) b)) (Eq.refl (op (op b b) (op b b)))).trans ((e241.symm.trans e240).trans (congrArg (op (op (op b b) b)) (Eq.refl (op (op b b) (op b b))))))
  have e463 : (op (op (op b (op b b)) b) (op (op b b) b)) = (op (op a b) (op a b)) := congr (congrArg op ((e420.symm.trans e424).trans e460)) e460
  have e464 : (op (op (op a b) (op a b)) b) = (op (op (op (op b (op b b)) b) (op (op b b) b)) b) := congrArg (fun t => op t b) e463.symm
  have e47 : b = (op (op (op (op b (op b b)) b) (op (op b b) b)) b) := h b b (op b b)
  have e465 : (op (op (op (op a b) (op b b)) (op a b)) (op (op (op a b) (op a b)) b)) = (op (op b (op a b)) b) := congr (congrArg op ((e410.symm.trans e413).trans e462)) (e464.trans e47.symm)
  have e189 : (op b b) = (op (op (op (op b (op a b)) b) (op (op b b) (op b b))) b) := h (op b b) b (op a b)
  have e238 : b = (op (op (op b (op a b)) b) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e189.trans (congrArg (op (op (op (op b (op a b)) b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e422 : (op (op b a) b) = (op (op b (op a b)) b) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op (op b a) b)) (Eq.refl (op (op b b) (op b b)))).trans ((e241.symm.trans e238).trans (congrArg (op (op (op b (op a b)) b)) (Eq.refl (op (op b b) (op b b))))))
  have e466 : (op (op (op (op (op a b) b) (op a b)) (op (op (op a b) (op a b)) b)) (op a b)) = (op (op a b) (op a b)) := congrArg (fun t => op t (op a b)) (((((e354.symm.trans e350).trans e465).trans e422.symm).trans e424).trans e460)
  have e470 : (op (op (op a b) (op a b)) b) = (op b b) := congrArg (fun t => op t b) (e466.symm.trans e55.symm)
  exact ((((e7.trans e432).trans e470.symm).trans e464).trans e47.symm)

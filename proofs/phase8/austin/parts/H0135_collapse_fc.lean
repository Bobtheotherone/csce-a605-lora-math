import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((((y*y)*(y*z))*(y*x))*y)*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:03:48.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 718, "merges": 706, "passes": 3, "seconds": 0.01}; 33 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op (op y y) (op y z)) (op y x)) y) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e11 : a = (op (op (op (op (op b b) (op b (op b b))) (op b a)) b) b) := h a b (op b b)
  have e42 : b = (op (op (op (op (op b b) (op b a)) (op b b)) b) b) := h b b a
  have e186 : (op b b) = (op (op (op (op (op b b) (op b a)) (op b (op b b))) b) b) := h (op b b) b a
  have e241 : b = (op (op (op (op b b) (op b a)) (op b (op b b))) b) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e186.trans (congrArg (op (op (op (op (op b b) (op b a)) (op b (op b b))) b)) (Eq.refl b))))
  have e425 : (op (op (op (op b b) (op b a)) (op b b)) b) = (op (op (op b b) (op b a)) (op b (op b b))) := hinjR b _ _ ((congrArg (op (op (op (op (op b b) (op b a)) (op b b)) b)) (Eq.refl b)).trans ((e42.symm.trans e241).trans (congrArg (op (op (op (op b b) (op b a)) (op b (op b b)))) (Eq.refl b))))
  have e43 : b = (op (op (op (op (op b b) (op b b)) (op b b)) b) b) := h b b b
  have e364 : (op (op (op (op b b) (op b a)) (op b b)) b) = (op (op (op (op b b) (op b b)) (op b b)) b) := hinjR b _ _ ((congrArg (op (op (op (op (op b b) (op b a)) (op b b)) b)) (Eq.refl b)).trans ((e42.symm.trans e43).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) b)) (Eq.refl b))))
  have e548 : (op (op (op b b) (op b a)) (op b b)) = (op (op (op b b) (op b b)) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op b b) (op b a)) (op b b))) (Eq.refl b)).trans (e364.trans (congrArg (op (op (op (op b b) (op b b)) (op b b))) (Eq.refl b))))
  have e47 : b = (op (op (op (op (op b b) (op b (op b b))) (op b b)) b) b) := h b b (op b b)
  have e360 : (op (op (op (op b b) (op b a)) (op b b)) b) = (op (op (op (op b b) (op b (op b b))) (op b b)) b) := hinjR b _ _ ((congrArg (op (op (op (op (op b b) (op b a)) (op b b)) b)) (Eq.refl b)).trans ((e42.symm.trans e47).trans (congrArg (op (op (op (op (op b b) (op b (op b b))) (op b b)) b)) (Eq.refl b))))
  have e544 : (op (op (op b b) (op b a)) (op b b)) = (op (op (op b b) (op b (op b b))) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op b b) (op b a)) (op b b))) (Eq.refl b)).trans (e360.trans (congrArg (op (op (op (op b b) (op b (op b b))) (op b b))) (Eq.refl b))))
  have e211 : (op b b) = (op (op (op (op (op (op b b) (op b b)) (op (op b b) b)) (op (op b b) (op b b))) (op b b)) (op b b)) := h (op b b) (op b b) b
  have e210 : (op b b) = (op (op (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b b))) (op b b)) (op b b)) := h (op b b) (op b b) a
  have e220 : (op (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b b))) (op b b)) = (op (op (op (op (op b b) (op b b)) (op (op b b) b)) (op (op b b) (op b b))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b b))) (op b b))) (Eq.refl (op b b))).trans ((e210.symm.trans e211).trans (congrArg (op (op (op (op (op (op b b) (op b b)) (op (op b b) b)) (op (op b b) (op b b))) (op b b))) (Eq.refl (op b b)))))
  have e404 : (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b b))) = (op (op (op (op b b) (op b b)) (op (op b b) b)) (op (op b b) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b b)))) (Eq.refl (op b b))).trans (e220.trans (congrArg (op (op (op (op (op b b) (op b b)) (op (op b b) b)) (op (op b b) (op b b)))) (Eq.refl (op b b)))))
  have e215 : (op b b) = (op (op (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b b))) (op b b)) (op b b)) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b b))) (op b b)) = (op (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b b))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b b))) (op b b))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (op (op (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b b))) (op b b))) (Eq.refl (op b b)))))
  have e400 : (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b b))) = (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b b)))) (Eq.refl (op b b))).trans (e216.trans (congrArg (op (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b b)))) (Eq.refl (op b b)))))
  have e584 : (op (op (op b b) (op b b)) (op (op b b) a)) = (op (op (op b b) (op b b)) (op (op b b) (op b b))) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op (op (op b b) (op b b)) (op (op b b) a))) (Eq.refl (op (op b b) (op b b)))).trans (e400.trans (congrArg (op (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b))))))
  have e187 : (op b b) = (op (op (op (op (op b b) (op b b)) (op b (op b b))) b) b) := h (op b b) b b
  have e240 : b = (op (op (op (op b b) (op b b)) (op b (op b b))) b) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e187.trans (congrArg (op (op (op (op (op b b) (op b b)) (op b (op b b))) b)) (Eq.refl b))))
  have e424 : (op (op (op (op b b) (op b a)) (op b b)) b) = (op (op (op b b) (op b b)) (op b (op b b))) := hinjR b _ _ ((congrArg (op (op (op (op (op b b) (op b a)) (op b b)) b)) (Eq.refl b)).trans ((e42.symm.trans e240).trans (congrArg (op (op (op (op b b) (op b b)) (op b (op b b)))) (Eq.refl b))))
  have e608 : (op (op b b) (op b a)) = (op (op b b) (op b b)) := hinjR (op b (op b b)) _ _ ((congrArg (op (op (op b b) (op b a))) (Eq.refl (op b (op b b)))).trans ((e425.symm.trans e424).trans (congrArg (op (op (op b b) (op b b))) (Eq.refl (op b (op b b))))))
  have e609 : (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b b))) = (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b a))) := congr (congrArg op e584.symm) e608.symm
  have e174 : (op b a) = (op (op (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b a))) (op b b)) (op b b)) := h (op b a) (op b b) a
  have e179 : (op b a) = (op (op (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b a))) (op b b)) (op b b)) := h (op b a) (op b b) (op b b)
  have e247 : (op (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b a))) (op b b)) = (op (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b a))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b a))) (op b b))) (Eq.refl (op b b))).trans ((e174.symm.trans e179).trans (congrArg (op (op (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b a))) (op b b))) (Eq.refl (op b b)))))
  have e431 : (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b a))) = (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b a))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) (op (op b b) a)) (op (op b b) (op b a)))) (Eq.refl (op b b))).trans (e247.trans (congrArg (op (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b a)))) (Eq.refl (op b b)))))
  have e610 : (op (op (op (op (op b b) (op b b)) (op (op b b) b)) (op (op b b) (op b b))) (op b b)) = (op (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b a))) (op b b)) := congrArg (fun t => op t (op b b)) (((e404.symm.trans e400).trans e609).trans e431)
  have e611 : (op (op (op (op (op (op b b) (op b b)) (op (op b b) b)) (op (op b b) (op b b))) (op b b)) (op b b)) = (op (op (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b a))) (op b b)) (op b b)) := congrArg (fun t => op t (op b b)) e610
  have e612 : (op (op (op b b) (op b (op b b))) (op b b)) = (op (op (op b b) (op b (op b b))) (op b a)) := congrArg (op (op (op b b) (op b (op b b)))) ((e211.trans e611).trans e179.symm)
  have e613 : (op (op (op (op b b) (op b b)) (op b b)) b) = (op (op (op (op b b) (op b (op b b))) (op b a)) b) := congrArg (fun t => op t b) ((e548.symm.trans e544).trans e612)
  have e614 : (op (op (op (op b b) (op b a)) (op b (op b b))) b) = (op (op (op (op (op b b) (op b (op b b))) (op b a)) b) b) := congrArg (fun t => op t b) ((e425.symm.trans e364).trans e613)
  exact ((e11.trans e614.symm).trans e241.symm)

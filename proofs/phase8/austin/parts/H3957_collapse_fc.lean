import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((((y*y)*z)*y)*(y*x))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:19:56.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 526, "merges": 525, "passes": 3, "seconds": 0.02}; 47 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op (op y y) z) y) (op y x)) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e13 : a = (op (op (op (op (op (op a a) (op a a)) b) (op a a)) (op (op a a) a)) (op a a)) := h a (op a a) b
  have e12 : a = (op (op (op (op (op (op a a) (op a a)) a) (op a a)) (op (op a a) a)) (op a a)) := h a (op a a) a
  have e389 : (op (op (op (op (op a a) (op a a)) a) (op a a)) (op (op a a) a)) = (op (op (op (op (op a a) (op a a)) b) (op a a)) (op (op a a) a)) := hinjR (op a a) _ _ ((congrArg (op (op (op (op (op (op a a) (op a a)) a) (op a a)) (op (op a a) a))) (Eq.refl (op a a))).trans ((e12.symm.trans e13).trans (congrArg (op (op (op (op (op (op a a) (op a a)) b) (op a a)) (op (op a a) a))) (Eq.refl (op a a)))))
  have e17 : a = (op (op (op (op (op (op a a) (op a a)) (op b b)) (op a a)) (op (op a a) a)) (op a a)) := h a (op a a) (op b b)
  have e385 : (op (op (op (op (op a a) (op a a)) a) (op a a)) (op (op a a) a)) = (op (op (op (op (op a a) (op a a)) (op b b)) (op a a)) (op (op a a) a)) := hinjR (op a a) _ _ ((congrArg (op (op (op (op (op (op a a) (op a a)) a) (op a a)) (op (op a a) a))) (Eq.refl (op a a))).trans ((e12.symm.trans e17).trans (congrArg (op (op (op (op (op (op a a) (op a a)) (op b b)) (op a a)) (op (op a a) a))) (Eq.refl (op a a)))))
  have e192 : (op b b) = (op (op (op (op (op (op a a) (op a a)) a) (op a a)) (op (op a a) (op b b))) (op a a)) := h (op b b) (op a a) a
  have e197 : (op b b) = (op (op (op (op (op (op a a) (op a a)) (op b b)) (op a a)) (op (op a a) (op b b))) (op a a)) := h (op b b) (op a a) (op b b)
  have e231 : (op (op (op (op (op a a) (op a a)) a) (op a a)) (op (op a a) (op b b))) = (op (op (op (op (op a a) (op a a)) (op b b)) (op a a)) (op (op a a) (op b b))) := hinjR (op a a) _ _ ((congrArg (op (op (op (op (op (op a a) (op a a)) a) (op a a)) (op (op a a) (op b b)))) (Eq.refl (op a a))).trans ((e192.symm.trans e197).trans (congrArg (op (op (op (op (op (op a a) (op a a)) (op b b)) (op a a)) (op (op a a) (op b b)))) (Eq.refl (op a a)))))
  have e415 : (op (op (op (op a a) (op a a)) a) (op a a)) = (op (op (op (op a a) (op a a)) (op b b)) (op a a)) := hinjR (op (op a a) (op b b)) _ _ ((congrArg (op (op (op (op (op a a) (op a a)) a) (op a a))) (Eq.refl (op (op a a) (op b b)))).trans (e231.trans (congrArg (op (op (op (op (op a a) (op a a)) (op b b)) (op a a))) (Eq.refl (op (op a a) (op b b))))))
  have e215 : (op b b) = (op (op (op (op (op (op b b) (op b b)) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b)) := h (op b b) (op b b) (op b b)
  have e30 : a = (op (op (op (op (op (op b b) (op b b)) a) (op b b)) (op (op b b) a)) (op b b)) := h a (op b b) a
  have e31 : a = (op (op (op (op (op (op b b) (op b b)) b) (op b b)) (op (op b b) a)) (op b b)) := h a (op b b) b
  have e374 : (op (op (op (op (op b b) (op b b)) a) (op b b)) (op (op b b) a)) = (op (op (op (op (op b b) (op b b)) b) (op b b)) (op (op b b) a)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) (op b b)) a) (op b b)) (op (op b b) a))) (Eq.refl (op b b))).trans ((e30.symm.trans e31).trans (congrArg (op (op (op (op (op (op b b) (op b b)) b) (op b b)) (op (op b b) a))) (Eq.refl (op b b)))))
  have e35 : a = (op (op (op (op (op (op b b) (op b b)) (op b b)) (op b b)) (op (op b b) a)) (op b b)) := h a (op b b) (op b b)
  have e370 : (op (op (op (op (op b b) (op b b)) a) (op b b)) (op (op b b) a)) = (op (op (op (op (op b b) (op b b)) (op b b)) (op b b)) (op (op b b) a)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) (op b b)) a) (op b b)) (op (op b b) a))) (Eq.refl (op b b))).trans ((e30.symm.trans e35).trans (congrArg (op (op (op (op (op (op b b) (op b b)) (op b b)) (op b b)) (op (op b b) a))) (Eq.refl (op b b)))))
  have e210 : (op b b) = (op (op (op (op (op (op b b) (op b b)) a) (op b b)) (op (op b b) (op b b))) (op b b)) := h (op b b) (op b b) a
  have e216 : (op (op (op (op (op b b) (op b b)) a) (op b b)) (op (op b b) (op b b))) = (op (op (op (op (op b b) (op b b)) (op b b)) (op b b)) (op (op b b) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) (op b b)) a) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (op (op (op (op (op (op b b) (op b b)) (op b b)) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op b b)))))
  have e400 : (op (op (op (op b b) (op b b)) a) (op b b)) = (op (op (op (op b b) (op b b)) (op b b)) (op b b)) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op b b))) (Eq.refl (op (op b b) (op b b)))).trans (e216.trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e211 : (op b b) = (op (op (op (op (op (op b b) (op b b)) b) (op b b)) (op (op b b) (op b b))) (op b b)) := h (op b b) (op b b) b
  have e220 : (op (op (op (op (op b b) (op b b)) a) (op b b)) (op (op b b) (op b b))) = (op (op (op (op (op b b) (op b b)) b) (op b b)) (op (op b b) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) (op b b)) a) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op b b))).trans ((e210.symm.trans e211).trans (congrArg (op (op (op (op (op (op b b) (op b b)) b) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op b b)))))
  have e404 : (op (op (op (op b b) (op b b)) a) (op b b)) = (op (op (op (op b b) (op b b)) b) (op b b)) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op b b))) (Eq.refl (op (op b b) (op b b)))).trans (e220.trans (congrArg (op (op (op (op (op b b) (op b b)) b) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e186 : (op b b) = (op (op (op (op (op b b) a) b) (op b (op b b))) b) := h (op b b) b a
  have e241 : b = (op (op (op (op b b) a) b) (op b (op b b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e186.trans (congrArg (op (op (op (op (op b b) a) b) (op b (op b b)))) (Eq.refl b))))
  have e191 : (op b b) = (op (op (op (op (op b b) (op b b)) b) (op b (op b b))) b) := h (op b b) b (op b b)
  have e236 : b = (op (op (op (op b b) (op b b)) b) (op b (op b b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e191.trans (congrArg (op (op (op (op (op b b) (op b b)) b) (op b (op b b)))) (Eq.refl b))))
  have e420 : (op (op (op b b) a) b) = (op (op (op b b) (op b b)) b) := hinjR (op b (op b b)) _ _ ((congrArg (op (op (op (op b b) a) b)) (Eq.refl (op b (op b b)))).trans ((e241.symm.trans e236).trans (congrArg (op (op (op (op b b) (op b b)) b)) (Eq.refl (op b (op b b))))))
  have e450 : (op (op b b) a) = (op (op b b) (op b b)) := hinjR b _ _ ((congrArg (op (op (op b b) a)) (Eq.refl b)).trans (e420.trans (congrArg (op (op (op b b) (op b b))) (Eq.refl b))))
  have e451 : (op (op (op (op (op b b) (op b b)) (op b b)) (op b b)) (op (op b b) a)) = (op (op (op (op (op b b) (op b b)) b) (op b b)) (op (op b b) (op b b))) := congr (congrArg op (e400.symm.trans e404)) e450
  have e452 : (op (op (op (op (op (op b b) (op b b)) b) (op b b)) (op (op b b) a)) (op b b)) = (op (op (op (op (op (op b b) (op b b)) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b)) := congrArg (fun t => op t (op b b)) ((((e374.symm.trans e370).trans e451).trans e220.symm).trans e216)
  have e461 : (op (op b b) (op b b)) = (op a a) := congr (congrArg op ((e215.trans e452.symm).trans e31.symm)) ((e215.trans e452.symm).trans e31.symm)
  have e465 : (op (op (op b b) (op b b)) (op b b)) = (op (op a a) a) := congr (congrArg op e461) ((e215.trans e452.symm).trans e31.symm)
  have e431 : (op (op (op b b) (op b b)) a) = (op (op (op b b) (op b b)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) (op b b)) a)) (Eq.refl (op b b))).trans (e400.trans (congrArg (op (op (op (op b b) (op b b)) (op b b))) (Eq.refl (op b b)))))
  have e42 : b = (op (op (op (op (op b b) a) b) (op b b)) b) := h b b a
  have e47 : b = (op (op (op (op (op b b) (op b b)) b) (op b b)) b) := h b b (op b b)
  have e360 : (op (op (op (op b b) a) b) (op b b)) = (op (op (op (op b b) (op b b)) b) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op (op b b) a) b) (op b b))) (Eq.refl b)).trans ((e42.symm.trans e47).trans (congrArg (op (op (op (op (op b b) (op b b)) b) (op b b))) (Eq.refl b))))
  have e46 : b = (op (op (op (op (op b b) (op b a)) b) (op b b)) b) := h b b (op b a)
  have e361 : (op (op (op (op b b) a) b) (op b b)) = (op (op (op (op b b) (op b a)) b) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op (op b b) a) b) (op b b))) (Eq.refl b)).trans ((e42.symm.trans e46).trans (congrArg (op (op (op (op (op b b) (op b a)) b) (op b b))) (Eq.refl b))))
  have e430 : (op (op (op b b) (op b b)) a) = (op (op (op b b) (op b a)) b) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) (op b b)) a)) (Eq.refl (op b b))).trans (((e404.trans e360.symm).trans e361).trans (congrArg (op (op (op (op b b) (op b a)) b)) (Eq.refl (op b b)))))
  have e190 : (op b b) = (op (op (op (op (op b b) (op b a)) b) (op b (op b b))) b) := h (op b b) b (op b a)
  have e237 : b = (op (op (op (op b b) (op b a)) b) (op b (op b b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e190.trans (congrArg (op (op (op (op (op b b) (op b a)) b) (op b (op b b)))) (Eq.refl b))))
  have e421 : (op (op (op b b) a) b) = (op (op (op b b) (op b a)) b) := hinjR (op b (op b b)) _ _ ((congrArg (op (op (op (op b b) a) b)) (Eq.refl (op b (op b b)))).trans ((e241.symm.trans e237).trans (congrArg (op (op (op (op b b) (op b a)) b)) (Eq.refl (op b (op b b))))))
  have e462 : (op (op (op b b) a) b) = (op (op a a) b) := congrArg (fun t => op t b) (e450.trans e461)
  have e466 : (op (op (op (op (op a a) (op a a)) (op b b)) (op a a)) (op (op a a) a)) = (op (op (op (op (op a a) (op a a)) a) (op a a)) (op (op a a) b)) := congr (congrArg op e415.symm) ((((e465.symm.trans e431.symm).trans e430).trans e421.symm).trans e462)
  have e48 : b = (op (op (op (op (op (op a a) (op a a)) a) (op a a)) (op (op a a) b)) (op a a)) := h b (op a a) a
  have e53 : b = (op (op (op (op (op (op a a) (op a a)) (op b b)) (op a a)) (op (op a a) b)) (op a a)) := h b (op a a) (op b b)
  have e355 : (op (op (op (op (op a a) (op a a)) a) (op a a)) (op (op a a) b)) = (op (op (op (op (op a a) (op a a)) (op b b)) (op a a)) (op (op a a) b)) := hinjR (op a a) _ _ ((congrArg (op (op (op (op (op (op a a) (op a a)) a) (op a a)) (op (op a a) b))) (Eq.refl (op a a))).trans ((e48.symm.trans e53).trans (congrArg (op (op (op (op (op (op a a) (op a a)) (op b b)) (op a a)) (op (op a a) b))) (Eq.refl (op a a)))))
  have e467 : (op (op (op (op (op (op a a) (op a a)) b) (op a a)) (op (op a a) a)) (op a a)) = (op (op (op (op (op (op a a) (op a a)) (op b b)) (op a a)) (op (op a a) b)) (op a a)) := congrArg (fun t => op t (op a a)) (((e389.symm.trans e385).trans e466).trans e355)
  exact ((e13.trans e467).trans e53.symm)

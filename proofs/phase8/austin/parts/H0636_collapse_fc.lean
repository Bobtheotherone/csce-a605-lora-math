import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((((y*z)*y)*((y*y)*x))*y)*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:05:19.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 738, "merges": 737, "passes": 4, "seconds": 0.01}; 60 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op (op y z) y) (op (op y y) x)) y) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e114 : (op a b) = (op (op (op (op (op b a) b) (op (op b b) (op a b))) b) b) := h (op a b) b a
  have e303 : a = (op (op (op (op b a) b) (op (op b b) (op a b))) b) := hinjR b _ _ ((congrArg (op a) (Eq.refl b)).trans (e114.trans (congrArg (op (op (op (op (op b a) b) (op (op b b) (op a b))) b)) (Eq.refl b))))
  have e6 : a = (op (op (op (op (op b a) b) (op (op b b) a)) b) b) := h a b a
  have e487 : (op (op (op (op b a) b) (op (op b b) a)) b) = (op (op (op b a) b) (op (op b b) (op a b))) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) (op (op b b) a)) b)) (Eq.refl b)).trans ((e6.symm.trans e303).trans (congrArg (op (op (op (op b a) b) (op (op b b) (op a b)))) (Eq.refl b))))
  have e7 : a = (op (op (op (op (op b b) b) (op (op b b) a)) b) b) := h a b b
  have e394 : (op (op (op (op b a) b) (op (op b b) a)) b) = (op (op (op (op b b) b) (op (op b b) a)) b) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) (op (op b b) a)) b)) (Eq.refl b)).trans ((e6.symm.trans e7).trans (congrArg (op (op (op (op (op b b) b) (op (op b b) a)) b)) (Eq.refl b))))
  have e578 : (op (op (op b a) b) (op (op b b) a)) = (op (op (op b b) b) (op (op b b) a)) := hinjR b _ _ ((congrArg (op (op (op (op b a) b) (op (op b b) a))) (Eq.refl b)).trans (e394.trans (congrArg (op (op (op (op b b) b) (op (op b b) a))) (Eq.refl b))))
  have e11 : a = (op (op (op (op (op b (op b b)) b) (op (op b b) a)) b) b) := h a b (op b b)
  have e390 : (op (op (op (op b a) b) (op (op b b) a)) b) = (op (op (op (op b (op b b)) b) (op (op b b) a)) b) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) (op (op b b) a)) b)) (Eq.refl b)).trans ((e6.symm.trans e11).trans (congrArg (op (op (op (op (op b (op b b)) b) (op (op b b) a)) b)) (Eq.refl b))))
  have e574 : (op (op (op b a) b) (op (op b b) a)) = (op (op (op b (op b b)) b) (op (op b b) a)) := hinjR b _ _ ((congrArg (op (op (op (op b a) b) (op (op b b) a))) (Eq.refl b)).trans (e390.trans (congrArg (op (op (op (op b (op b b)) b) (op (op b b) a))) (Eq.refl b))))
  have e210 : (op b b) = (op (op (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) (op b b)) := h (op b b) (op b b) a
  have e215 : (op b b) = (op (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) (op b b)) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (op (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b))) (Eq.refl (op b b)))))
  have e400 : (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b))).trans (e216.trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b)))))
  have e584 : (op (op (op b b) a) (op b b)) = (op (op (op b b) (op b b)) (op b b)) := hinjR (op (op (op b b) (op b b)) (op b b)) _ _ ((congrArg (op (op (op (op b b) a) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op b b)))).trans (e400.trans (congrArg (op (op (op (op b b) (op b b)) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op b b))))))
  have e614 : (op (op b b) a) = (op (op b b) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op b b))).trans (e584.trans (congrArg (op (op (op b b) (op b b))) (Eq.refl (op b b)))))
  have e615 : (op (op (op b (op b b)) b) (op (op b b) a)) = (op (op (op b (op b b)) b) (op (op b b) (op b b))) := congrArg (op (op (op b (op b b)) b)) e614
  have e42 : b = (op (op (op (op (op b a) b) (op (op b b) b)) b) b) := h b b a
  have e191 : (op b b) = (op (op (op (op (op b (op b b)) b) (op (op b b) (op b b))) b) b) := h (op b b) b (op b b)
  have e236 : b = (op (op (op (op b (op b b)) b) (op (op b b) (op b b))) b) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e191.trans (congrArg (op (op (op (op (op b (op b b)) b) (op (op b b) (op b b))) b)) (Eq.refl b))))
  have e420 : (op (op (op (op b a) b) (op (op b b) b)) b) = (op (op (op b (op b b)) b) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) (op (op b b) b)) b)) (Eq.refl b)).trans ((e42.symm.trans e236).trans (congrArg (op (op (op (op b (op b b)) b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e47 : b = (op (op (op (op (op b (op b b)) b) (op (op b b) b)) b) b) := h b b (op b b)
  have e360 : (op (op (op (op b a) b) (op (op b b) b)) b) = (op (op (op (op b (op b b)) b) (op (op b b) b)) b) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) (op (op b b) b)) b)) (Eq.refl b)).trans ((e42.symm.trans e47).trans (congrArg (op (op (op (op (op b (op b b)) b) (op (op b b) b)) b)) (Eq.refl b))))
  have e616 : (op (op (op (op b b) b) (op (op b b) a)) b) = (op (op (op (op (op b (op b b)) b) (op (op b b) b)) b) b) := congrArg (fun t => op t b) ((((e578.symm.trans e574).trans e615).trans e420.symm).trans e360)
  have e617 : (op (op (op (op b a) b) (op (op b b) (op a b))) b) = (op b b) := congrArg (fun t => op t b) (((e487.symm.trans e394).trans e616).trans e47.symm)
  have e150 : (op b a) = (op (op (op (op (op b a) b) (op (op b b) (op b a))) b) b) := h (op b a) b a
  have e151 : (op b a) = (op (op (op (op (op b b) b) (op (op b b) (op b a))) b) b) := h (op b a) b b
  have e271 : (op (op (op (op b a) b) (op (op b b) (op b a))) b) = (op (op (op (op b b) b) (op (op b b) (op b a))) b) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) (op (op b b) (op b a))) b)) (Eq.refl b)).trans ((e150.symm.trans e151).trans (congrArg (op (op (op (op (op b b) b) (op (op b b) (op b a))) b)) (Eq.refl b))))
  have e455 : (op (op (op b a) b) (op (op b b) (op b a))) = (op (op (op b b) b) (op (op b b) (op b a))) := hinjR b _ _ ((congrArg (op (op (op (op b a) b) (op (op b b) (op b a)))) (Eq.refl b)).trans (e271.trans (congrArg (op (op (op (op b b) b) (op (op b b) (op b a)))) (Eq.refl b))))
  have e155 : (op b a) = (op (op (op (op (op b (op b b)) b) (op (op b b) (op b a))) b) b) := h (op b a) b (op b b)
  have e267 : (op (op (op (op b a) b) (op (op b b) (op b a))) b) = (op (op (op (op b (op b b)) b) (op (op b b) (op b a))) b) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) (op (op b b) (op b a))) b)) (Eq.refl b)).trans ((e150.symm.trans e155).trans (congrArg (op (op (op (op (op b (op b b)) b) (op (op b b) (op b a))) b)) (Eq.refl b))))
  have e451 : (op (op (op b a) b) (op (op b b) (op b a))) = (op (op (op b (op b b)) b) (op (op b b) (op b a))) := hinjR b _ _ ((congrArg (op (op (op (op b a) b) (op (op b b) (op b a)))) (Eq.refl b)).trans (e267.trans (congrArg (op (op (op (op b (op b b)) b) (op (op b b) (op b a)))) (Eq.refl b))))
  have e186 : (op b b) = (op (op (op (op (op b a) b) (op (op b b) (op b b))) b) b) := h (op b b) b a
  have e241 : b = (op (op (op (op b a) b) (op (op b b) (op b b))) b) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e186.trans (congrArg (op (op (op (op (op b a) b) (op (op b b) (op b b))) b)) (Eq.refl b))))
  have e425 : (op (op (op (op b a) b) (op (op b b) b)) b) = (op (op (op b a) b) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) (op (op b b) b)) b)) (Eq.refl b)).trans ((e42.symm.trans e241).trans (congrArg (op (op (op (op b a) b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e604 : (op (op b a) b) = (op (op b (op b b)) b) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op (op b a) b)) (Eq.refl (op (op b b) (op b b)))).trans ((e425.symm.trans e420).trans (congrArg (op (op (op b (op b b)) b)) (Eq.refl (op (op b b) (op b b))))))
  have e187 : (op b b) = (op (op (op (op (op b b) b) (op (op b b) (op b b))) b) b) := h (op b b) b b
  have e240 : b = (op (op (op (op b b) b) (op (op b b) (op b b))) b) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e187.trans (congrArg (op (op (op (op (op b b) b) (op (op b b) (op b b))) b)) (Eq.refl b))))
  have e424 : (op (op (op (op b a) b) (op (op b b) b)) b) = (op (op (op b b) b) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) (op (op b b) b)) b)) (Eq.refl b)).trans ((e42.symm.trans e240).trans (congrArg (op (op (op (op b b) b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e608 : (op (op b a) b) = (op (op b b) b) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op (op b a) b)) (Eq.refl (op (op b b) (op b b)))).trans ((e425.symm.trans e424).trans (congrArg (op (op (op b b) b)) (Eq.refl (op (op b b) (op b b))))))
  have e655 : (op (op b b) b) = (op a b) := congrArg (fun t => op t b) (e617.symm.trans e303.symm)
  have e214 : (op b b) = (op (op (op (op (op (op b b) (op b a)) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) (op b b)) := h (op b b) (op b b) (op b a)
  have e217 : (op (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) = (op (op (op (op (op b b) (op b a)) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b))) (Eq.refl (op b b))).trans ((e210.symm.trans e214).trans (congrArg (op (op (op (op (op (op b b) (op b a)) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b))) (Eq.refl (op b b)))))
  have e401 : (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b))) = (op (op (op (op b b) (op b a)) (op b b)) (op (op (op b b) (op b b)) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b))).trans (e217.trans (congrArg (op (op (op (op (op b b) (op b a)) (op b b)) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b)))))
  have e585 : (op (op (op b b) a) (op b b)) = (op (op (op b b) (op b a)) (op b b)) := hinjR (op (op (op b b) (op b b)) (op b b)) _ _ ((congrArg (op (op (op (op b b) a) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op b b)))).trans (e401.trans (congrArg (op (op (op (op b b) (op b a)) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op b b))))))
  have e661 : (op (op b b) a) = (op (op b b) (op b a)) := hinjR (op b b) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op b b))).trans (e585.trans (congrArg (op (op (op b b) (op b a))) (Eq.refl (op b b)))))
  have e636 : (op (op b b) (op b b)) = (op a a) := congr (congrArg op (e617.symm.trans e303.symm)) (e617.symm.trans e303.symm)
  have e662 : (op (op (op b (op b b)) b) (op (op b b) (op b a))) = (op (op a b) (op a a)) := congr (congrArg op ((e604.symm.trans e608).trans e655)) ((e661.symm.trans e614).trans e636)
  have e213 : (op b b) = (op (op (op (op (op (op b b) (op a b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) (op b b)) := h (op b b) (op b b) (op a b)
  have e218 : (op (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) = (op (op (op (op (op b b) (op a b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b))) (Eq.refl (op b b))).trans ((e210.symm.trans e213).trans (congrArg (op (op (op (op (op (op b b) (op a b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b))) (Eq.refl (op b b)))))
  have e402 : (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b))) = (op (op (op (op b b) (op a b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b))).trans (e218.trans (congrArg (op (op (op (op (op b b) (op a b)) (op b b)) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b)))))
  have e586 : (op (op (op b b) a) (op b b)) = (op (op (op b b) (op a b)) (op b b)) := hinjR (op (op (op b b) (op b b)) (op b b)) _ _ ((congrArg (op (op (op (op b b) a) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op b b)))).trans (e402.trans (congrArg (op (op (op (op b b) (op a b)) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op b b))))))
  have e694 : (op (op b b) a) = (op (op b b) (op a b)) := hinjR (op b b) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op b b))).trans (e586.trans (congrArg (op (op (op b b) (op a b))) (Eq.refl (op b b)))))
  have e695 : (op (op (op b (op b b)) b) (op (op b b) (op a b))) = (op (op a b) (op a a)) := congr (congrArg op ((e604.symm.trans e608).trans e655)) ((e694.symm.trans e614).trans e636)
  have e119 : (op a b) = (op (op (op (op (op b (op b b)) b) (op (op b b) (op a b))) b) b) := h (op a b) b (op b b)
  have e298 : a = (op (op (op (op b (op b b)) b) (op (op b b) (op a b))) b) := hinjR b _ _ ((congrArg (op a) (Eq.refl b)).trans (e119.trans (congrArg (op (op (op (op (op b (op b b)) b) (op (op b b) (op a b))) b)) (Eq.refl b))))
  have e482 : (op (op (op (op b a) b) (op (op b b) a)) b) = (op (op (op b (op b b)) b) (op (op b b) (op a b))) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) (op (op b b) a)) b)) (Eq.refl b)).trans ((e6.symm.trans e298).trans (congrArg (op (op (op (op b (op b b)) b) (op (op b b) (op a b)))) (Eq.refl b))))
  have e696 : (op (op (op (op b b) b) (op (op b b) (op b a))) b) = (op b b) := congrArg (fun t => op t b) (((((((e455.symm.trans e451).trans e662).trans e695.symm).trans e482.symm).trans e394).trans e616).trans e47.symm)
  have e656 : (op (op (op b b) b) (op (op b b) (op b b))) = (op (op a b) (op a a)) := congr (congrArg op e655) e636
  have e663 : (op (op (op (op b b) b) (op (op b b) (op b a))) b) = (op (op (op (op (op b (op b b)) b) (op (op b b) b)) b) b) := congrArg (fun t => op t b) (((((e455.symm.trans e451).trans e662).trans e656.symm).trans e424.symm).trans e360)
  exact ((((e303.trans e617).trans e696.symm).trans e663).trans e47.symm)

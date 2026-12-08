import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((y*z)*((y*y)*(y*x)))*y)*(y*y)`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:17:47.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 718, "merges": 717, "passes": 3, "seconds": 0.01}; 36 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y z) (op (op y y) (op y x))) y) (op y y))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s (op p0 p0) = op t (op p0 p0) → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s (op p0 p0))).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e31 : a = (op (op (op (op (op b b) b) (op (op (op b b) (op b b)) (op (op b b) a))) (op b b)) (op (op b b) (op b b))) := h a (op b b) b
  have e30 : a = (op (op (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) a))) (op b b)) (op (op b b) (op b b))) := h a (op b b) a
  have e370 : (op (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) a))) (op b b)) = (op (op (op (op b b) b) (op (op (op b b) (op b b)) (op (op b b) a))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) a))) (op b b))) (Eq.refl (op (op b b) (op b b)))).trans ((e30.symm.trans e31).trans (congrArg (op (op (op (op (op b b) b) (op (op (op b b) (op b b)) (op (op b b) a))) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e450 : (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) a))) = (op (op (op b b) b) (op (op (op b b) (op b b)) (op (op b b) a))) := hinjR b _ _ ((congrArg (op (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) a)))) (Eq.refl (op b b))).trans (e370.trans (congrArg (op (op (op (op b b) b) (op (op (op b b) (op b b)) (op (op b b) a)))) (Eq.refl (op b b)))))
  have e35 : a = (op (op (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) a))) (op b b)) (op (op b b) (op b b))) := h a (op b b) (op b b)
  have e366 : (op (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) a))) (op b b)) = (op (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) a))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) a))) (op b b))) (Eq.refl (op (op b b) (op b b)))).trans ((e30.symm.trans e35).trans (congrArg (op (op (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) a))) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e446 : (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) a))) = (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) a))) := hinjR b _ _ ((congrArg (op (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) a)))) (Eq.refl (op b b))).trans (e366.trans (congrArg (op (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) a)))) (Eq.refl (op b b)))))
  have e210 : (op b b) = (op (op (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (op b b)) (op (op b b) (op b b))) := h (op b b) (op b b) a
  have e215 : (op b b) = (op (op (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (op b b)) (op (op b b) (op b b))) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (op b b)) = (op (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (op b b))) (Eq.refl (op (op b b) (op b b)))).trans ((e210.symm.trans e215).trans (congrArg (op (op (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e396 : (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) = (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) := hinjR b _ _ ((congrArg (op (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) (Eq.refl (op b b))).trans (e216.trans (congrArg (op (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e456 : (op (op b b) a) = (op (op b b) (op b b)) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op (op (op b b) (op b b)) (op (op b b) (op b b))))).trans (e396.trans (congrArg (op (op (op b b) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op (op b b) (op b b)))))))
  have e457 : (op (op (op b b) (op b b)) (op (op b b) a)) = (op (op (op b b) (op b b)) (op (op b b) (op b b))) := congrArg (op (op (op b b) (op b b))) e456
  have e458 : (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) a))) = (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) := congrArg (op (op (op b b) (op b b))) e457
  have e459 : (op (op (op (op b b) b) (op (op (op b b) (op b b)) (op (op b b) a))) (op b b)) = (op (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (op b b)) := congrArg (fun t => op t (op b b)) ((e450.symm.trans e446).trans e458)
  have e460 : (op (op (op (op (op b b) b) (op (op (op b b) (op b b)) (op (op b b) a))) (op b b)) (op (op b b) (op b b))) = (op (op (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (op b b)) (op (op b b) (op b b))) := congrArg (fun t => op t (op (op b b) (op b b))) e459
  have e191 : (op b b) = (op (op (op (op b (op b b)) (op (op b b) (op b (op b b)))) b) (op b b)) := h (op b b) b (op b b)
  have e42 : b = (op (op (op (op b a) (op (op b b) (op b b))) b) (op b b)) := h b b a
  have e43 : b = (op (op (op (op b b) (op (op b b) (op b b))) b) (op b b)) := h b b b
  have e360 : (op (op (op b a) (op (op b b) (op b b))) b) = (op (op (op b b) (op (op b b) (op b b))) b) := hinjR b _ _ ((congrArg (op (op (op (op b a) (op (op b b) (op b b))) b)) (Eq.refl (op b b))).trans ((e42.symm.trans e43).trans (congrArg (op (op (op (op b b) (op (op b b) (op b b))) b)) (Eq.refl (op b b)))))
  have e47 : b = (op (op (op (op b (op b b)) (op (op b b) (op b b))) b) (op b b)) := h b b (op b b)
  have e356 : (op (op (op b a) (op (op b b) (op b b))) b) = (op (op (op b (op b b)) (op (op b b) (op b b))) b) := hinjR b _ _ ((congrArg (op (op (op (op b a) (op (op b b) (op b b))) b)) (Eq.refl (op b b))).trans ((e42.symm.trans e47).trans (congrArg (op (op (op (op b (op b b)) (op (op b b) (op b b))) b)) (Eq.refl (op b b)))))
  have e497 : (op b a) = (op b (op b b)) := congrArg (op b) ((e31.trans e460).trans e215.symm)
  have e512 : (op a a) = (op (op b b) (op b b)) := congr (congrArg op ((e31.trans e460).trans e215.symm)) ((e31.trans e460).trans e215.symm)
  have e561 : (op (op b (op b b)) (op (op b b) (op b b))) = (op (op b a) (op a a)) := congr (congrArg op e497.symm) e512.symm
  have e499 : (op (op b b) (op b (op b b))) = (op (op b b) (op b a)) := congrArg (op (op b b)) e497.symm
  have e214 : (op b b) = (op (op (op (op (op b b) (op b a)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (op b b)) (op (op b b) (op b b))) := h (op b b) (op b b) (op b a)
  have e217 : (op (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (op b b)) = (op (op (op (op b b) (op b a)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (op b b))) (Eq.refl (op (op b b) (op b b)))).trans ((e210.symm.trans e214).trans (congrArg (op (op (op (op (op b b) (op b a)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e397 : (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) = (op (op (op b b) (op b a)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) := hinjR b _ _ ((congrArg (op (op (op (op b b) a) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) (Eq.refl (op b b))).trans (e217.trans (congrArg (op (op (op (op b b) (op b a)) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e563 : (op (op b b) a) = (op (op b b) (op b a)) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op (op (op b b) (op b b)) (op (op b b) (op b b))))).trans (e397.trans (congrArg (op (op (op b b) (op b a))) (Eq.refl (op (op (op b b) (op b b)) (op (op b b) (op b b)))))))
  have e564 : (op (op b (op b b)) (op (op b b) (op b (op b b)))) = (op (op b a) (op a a)) := congr (congrArg op e497.symm) (((e499.trans e563.symm).trans e456).trans e512.symm)
  have e498 : (op (op b (op b b)) (op (op b b) (op b (op b b)))) = (op (op b a) (op (op b b) (op b (op b b)))) := congrArg (fun t => op t (op (op b b) (op b (op b b)))) e497.symm
  have e565 : (op (op (op b (op b b)) (op (op b b) (op b b))) b) = (op (op (op b a) (op (op b b) (op b (op b b)))) b) := congrArg (fun t => op t b) ((e561.trans e564.symm).trans e498)
  have e186 : (op b b) = (op (op (op (op b a) (op (op b b) (op b (op b b)))) b) (op b b)) := h (op b b) b a
  have e236 : (op (op (op b a) (op (op b b) (op b (op b b)))) b) = (op (op (op b (op b b)) (op (op b b) (op b (op b b)))) b) := hinjR b _ _ ((congrArg (op (op (op (op b a) (op (op b b) (op b (op b b)))) b)) (Eq.refl (op b b))).trans ((e186.symm.trans e191).trans (congrArg (op (op (op (op b (op b b)) (op (op b b) (op b (op b b)))) b)) (Eq.refl (op b b)))))
  have e566 : (op (op (op (op b b) (op (op b b) (op b b))) b) (op b b)) = (op (op (op (op b (op b b)) (op (op b b) (op b (op b b)))) b) (op b b)) := congrArg (fun t => op t (op b b)) (((e360.symm.trans e356).trans e565).trans e236)
  exact (((((e31.trans e460).trans e215.symm).trans e191).trans e566.symm).trans e43.symm)

import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((((y*z)*y)*x)*y)*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:05:50.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 710, "merges": 709, "passes": 4, "seconds": 0.03}; 87 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op (op y z) y) x) y) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e114 : (op a b) = (op (op (op (op (op b a) b) (op a b)) b) b) := h (op a b) b a
  have e304 : a = (op (op (op (op b a) b) (op a b)) b) := hinjR b _ _ ((congrArg (op a) (Eq.refl b)).trans (e114.trans (congrArg (op (op (op (op (op b a) b) (op a b)) b)) (Eq.refl b))))
  have e6 : a = (op (op (op (op (op b a) b) a) b) b) := h a b a
  have e488 : (op (op (op (op b a) b) a) b) = (op (op (op b a) b) (op a b)) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) a) b)) (Eq.refl b)).trans ((e6.symm.trans e304).trans (congrArg (op (op (op (op b a) b) (op a b))) (Eq.refl b))))
  have e119 : (op a b) = (op (op (op (op (op b (op b b)) b) (op a b)) b) b) := h (op a b) b (op b b)
  have e299 : a = (op (op (op (op b (op b b)) b) (op a b)) b) := hinjR b _ _ ((congrArg (op a) (Eq.refl b)).trans (e119.trans (congrArg (op (op (op (op (op b (op b b)) b) (op a b)) b)) (Eq.refl b))))
  have e483 : (op (op (op (op b a) b) a) b) = (op (op (op b (op b b)) b) (op a b)) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) a) b)) (Eq.refl b)).trans ((e6.symm.trans e299).trans (congrArg (op (op (op (op b (op b b)) b) (op a b))) (Eq.refl b))))
  have e204 : (op b b) = (op (op (op (op (op (op b a) a) (op b a)) (op b b)) (op b a)) (op b a)) := h (op b b) (op b a) a
  have e205 : (op b b) = (op (op (op (op (op (op b a) b) (op b a)) (op b b)) (op b a)) (op b a)) := h (op b b) (op b a) b
  have e225 : (op (op (op (op (op b a) a) (op b a)) (op b b)) (op b a)) = (op (op (op (op (op b a) b) (op b a)) (op b b)) (op b a)) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op (op b a) a) (op b a)) (op b b)) (op b a))) (Eq.refl (op b a))).trans ((e204.symm.trans e205).trans (congrArg (op (op (op (op (op (op b a) b) (op b a)) (op b b)) (op b a))) (Eq.refl (op b a)))))
  have e411 : (op (op (op (op b a) a) (op b a)) (op b b)) = (op (op (op (op b a) b) (op b a)) (op b b)) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op b a) a) (op b a)) (op b b))) (Eq.refl (op b a))).trans (e225.trans (congrArg (op (op (op (op (op b a) b) (op b a)) (op b b))) (Eq.refl (op b a)))))
  have e595 : (op (op (op b a) a) (op b a)) = (op (op (op b a) b) (op b a)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b a) a) (op b a))) (Eq.refl (op b b))).trans (e411.trans (congrArg (op (op (op (op b a) b) (op b a))) (Eq.refl (op b b)))))
  have e150 : (op b a) = (op (op (op (op (op b a) b) (op b a)) b) b) := h (op b a) b a
  have e155 : (op b a) = (op (op (op (op (op b (op b b)) b) (op b a)) b) b) := h (op b a) b (op b b)
  have e268 : (op (op (op (op b a) b) (op b a)) b) = (op (op (op (op b (op b b)) b) (op b a)) b) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) (op b a)) b)) (Eq.refl b)).trans ((e150.symm.trans e155).trans (congrArg (op (op (op (op (op b (op b b)) b) (op b a)) b)) (Eq.refl b))))
  have e452 : (op (op (op b a) b) (op b a)) = (op (op (op b (op b b)) b) (op b a)) := hinjR b _ _ ((congrArg (op (op (op (op b a) b) (op b a))) (Eq.refl b)).trans (e268.trans (congrArg (op (op (op (op b (op b b)) b) (op b a))) (Eq.refl b))))
  have e617 : (op (op b a) a) = (op (op b (op b b)) b) := hinjR (op b a) _ _ ((congrArg (op (op (op b a) a)) (Eq.refl (op b a))).trans ((e595.trans e452).trans (congrArg (op (op (op b (op b b)) b)) (Eq.refl (op b a)))))
  have e209 : (op b b) = (op (op (op (op (op (op b a) (op b b)) (op b a)) (op b b)) (op b a)) (op b a)) := h (op b b) (op b a) (op b b)
  have e221 : (op (op (op (op (op b a) a) (op b a)) (op b b)) (op b a)) = (op (op (op (op (op b a) (op b b)) (op b a)) (op b b)) (op b a)) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op (op b a) a) (op b a)) (op b b)) (op b a))) (Eq.refl (op b a))).trans ((e204.symm.trans e209).trans (congrArg (op (op (op (op (op (op b a) (op b b)) (op b a)) (op b b)) (op b a))) (Eq.refl (op b a)))))
  have e407 : (op (op (op (op b a) a) (op b a)) (op b b)) = (op (op (op (op b a) (op b b)) (op b a)) (op b b)) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op b a) a) (op b a)) (op b b))) (Eq.refl (op b a))).trans (e221.trans (congrArg (op (op (op (op (op b a) (op b b)) (op b a)) (op b b))) (Eq.refl (op b a)))))
  have e591 : (op (op (op b a) a) (op b a)) = (op (op (op b a) (op b b)) (op b a)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b a) a) (op b a))) (Eq.refl (op b b))).trans (e407.trans (congrArg (op (op (op (op b a) (op b b)) (op b a))) (Eq.refl (op b b)))))
  have e622 : (op (op b a) a) = (op (op b a) (op b b)) := hinjR (op b a) _ _ ((congrArg (op (op (op b a) a)) (Eq.refl (op b a))).trans (e591.trans (congrArg (op (op (op b a) (op b b))) (Eq.refl (op b a)))))
  have e187 : (op b b) = (op (op (op (op (op b b) b) (op b b)) b) b) := h (op b b) b b
  have e240 : b = (op (op (op (op b b) b) (op b b)) b) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e187.trans (congrArg (op (op (op (op (op b b) b) (op b b)) b)) (Eq.refl b))))
  have e241 : (op (op (op (op (op b b) b) (op b b)) b) (op b b)) = (op b (op b b)) := congrArg (fun t => op t (op b b)) e240.symm
  have e42 : b = (op (op (op (op (op b a) b) b) b) b) := h b b a
  have e528 : (op (op (op (op b a) b) b) b) = (op (op (op b b) b) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) b) b)) (Eq.refl b)).trans ((e42.symm.trans e240).trans (congrArg (op (op (op (op b b) b) (op b b))) (Eq.refl b))))
  have e186 : (op b b) = (op (op (op (op (op b a) b) (op b b)) b) b) := h (op b b) b a
  have e242 : b = (op (op (op (op b a) b) (op b b)) b) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e186.trans (congrArg (op (op (op (op (op b a) b) (op b b)) b)) (Eq.refl b))))
  have e426 : (op (op (op (op b a) b) b) b) = (op (op (op b a) b) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) b) b)) (Eq.refl b)).trans ((e42.symm.trans e242).trans (congrArg (op (op (op (op b a) b) (op b b))) (Eq.refl b))))
  have e610 : (op (op b b) b) = (op (op b a) b) := hinjR (op b b) _ _ ((congrArg (op (op (op b b) b)) (Eq.refl (op b b))).trans ((e528.symm.trans e426).trans (congrArg (op (op (op b a) b)) (Eq.refl (op b b)))))
  have e191 : (op b b) = (op (op (op (op (op b (op b b)) b) (op b b)) b) b) := h (op b b) b (op b b)
  have e236 : b = (op (op (op (op b (op b b)) b) (op b b)) b) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e191.trans (congrArg (op (op (op (op (op b (op b b)) b) (op b b)) b)) (Eq.refl b))))
  have e422 : (op (op (op (op b a) b) b) b) = (op (op (op b (op b b)) b) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) b) b)) (Eq.refl b)).trans ((e42.symm.trans e236).trans (congrArg (op (op (op (op b (op b b)) b) (op b b))) (Eq.refl b))))
  have e606 : (op (op b b) b) = (op (op b (op b b)) b) := hinjR (op b b) _ _ ((congrArg (op (op (op b b) b)) (Eq.refl (op b b))).trans ((e528.symm.trans e422).trans (congrArg (op (op (op b (op b b)) b)) (Eq.refl (op b b)))))
  have e636 : (op b a) = (op b (op b b)) := hinjR b _ _ ((congrArg (op (op b a)) (Eq.refl b)).trans ((e610.symm.trans e606).trans (congrArg (op (op b (op b b))) (Eq.refl b))))
  have e637 : (op (op (op (op (op (op b b) b) (op b b)) b) (op b b)) (op b b)) = (op (op b a) (op b b)) := congrArg (fun t => op t (op b b)) (e241.trans e636.symm)
  have e67 : b = (op (op (op (op (op (op b b) b) (op b b)) b) (op b b)) (op b b)) := h b (op b b) b
  have e139 : (op a b) = (op (op (op (op (op (op b b) b) (op b b)) (op a b)) (op b b)) (op b b)) := h (op a b) (op b b) b
  have e138 : (op a b) = (op (op (op (op (op (op b b) a) (op b b)) (op a b)) (op b b)) (op b b)) := h (op a b) (op b b) a
  have e283 : (op (op (op (op (op b b) a) (op b b)) (op a b)) (op b b)) = (op (op (op (op (op b b) b) (op b b)) (op a b)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op b b)) (op a b)) (op b b))) (Eq.refl (op b b))).trans ((e138.symm.trans e139).trans (congrArg (op (op (op (op (op (op b b) b) (op b b)) (op a b)) (op b b))) (Eq.refl (op b b)))))
  have e210 : (op b b) = (op (op (op (op (op (op b b) a) (op b b)) (op b b)) (op b b)) (op b b)) := h (op b b) (op b b) a
  have e212 : (op b b) = (op (op (op (op (op (op b b) (op a a)) (op b b)) (op b b)) (op b b)) (op b b)) := h (op b b) (op b b) (op a a)
  have e219 : (op (op (op (op (op b b) a) (op b b)) (op b b)) (op b b)) = (op (op (op (op (op b b) (op a a)) (op b b)) (op b b)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op b b)) (op b b)) (op b b))) (Eq.refl (op b b))).trans ((e210.symm.trans e212).trans (congrArg (op (op (op (op (op (op b b) (op a a)) (op b b)) (op b b)) (op b b))) (Eq.refl (op b b)))))
  have e405 : (op (op (op (op b b) a) (op b b)) (op b b)) = (op (op (op (op b b) (op a a)) (op b b)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op b b))) (Eq.refl (op b b))).trans (e219.trans (congrArg (op (op (op (op (op b b) (op a a)) (op b b)) (op b b))) (Eq.refl (op b b)))))
  have e589 : (op (op (op b b) a) (op b b)) = (op (op (op b b) (op a a)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) a) (op b b))) (Eq.refl (op b b))).trans (e405.trans (congrArg (op (op (op (op b b) (op a a)) (op b b))) (Eq.refl (op b b)))))
  have e211 : (op b b) = (op (op (op (op (op (op b b) b) (op b b)) (op b b)) (op b b)) (op b b)) := h (op b b) (op b b) b
  have e220 : (op (op (op (op (op b b) a) (op b b)) (op b b)) (op b b)) = (op (op (op (op (op b b) b) (op b b)) (op b b)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op b b)) (op b b)) (op b b))) (Eq.refl (op b b))).trans ((e210.symm.trans e211).trans (congrArg (op (op (op (op (op (op b b) b) (op b b)) (op b b)) (op b b))) (Eq.refl (op b b)))))
  have e406 : (op (op (op (op b b) a) (op b b)) (op b b)) = (op (op (op (op b b) b) (op b b)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op b b))) (Eq.refl (op b b))).trans (e220.trans (congrArg (op (op (op (op (op b b) b) (op b b)) (op b b))) (Eq.refl (op b b)))))
  have e590 : (op (op (op b b) a) (op b b)) = (op (op (op b b) b) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) a) (op b b))) (Eq.refl (op b b))).trans (e406.trans (congrArg (op (op (op (op b b) b) (op b b))) (Eq.refl (op b b)))))
  have e169 : (op b a) = (op (op (op (op (op (op b a) b) (op b a)) (op b a)) (op b a)) (op b a)) := h (op b a) (op b a) b
  have e60 : b = (op (op (op (op (op (op b a) a) (op b a)) b) (op b a)) (op b a)) := h b (op b a) a
  have e61 : b = (op (op (op (op (op (op b a) b) (op b a)) b) (op b a)) (op b a)) := h b (op b a) b
  have e351 : (op (op (op (op (op b a) a) (op b a)) b) (op b a)) = (op (op (op (op (op b a) b) (op b a)) b) (op b a)) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op (op b a) a) (op b a)) b) (op b a))) (Eq.refl (op b a))).trans ((e60.symm.trans e61).trans (congrArg (op (op (op (op (op (op b a) b) (op b a)) b) (op b a))) (Eq.refl (op b a)))))
  have e62 : b = (op (op (op (op (op (op b a) (op a a)) (op b a)) b) (op b a)) (op b a)) := h b (op b a) (op a a)
  have e350 : (op (op (op (op (op b a) a) (op b a)) b) (op b a)) = (op (op (op (op (op b a) (op a a)) (op b a)) b) (op b a)) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op (op b a) a) (op b a)) b) (op b a))) (Eq.refl (op b a))).trans ((e60.symm.trans e62).trans (congrArg (op (op (op (op (op (op b a) (op a a)) (op b a)) b) (op b a))) (Eq.refl (op b a)))))
  have e533 : (op (op (op (op b a) a) (op b a)) b) = (op (op (op (op b a) (op a a)) (op b a)) b) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op b a) a) (op b a)) b)) (Eq.refl (op b a))).trans (e350.trans (congrArg (op (op (op (op (op b a) (op a a)) (op b a)) b)) (Eq.refl (op b a)))))
  have e534 : (op (op (op (op b a) a) (op b a)) b) = (op (op (op (op b a) b) (op b a)) b) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op b a) a) (op b a)) b)) (Eq.refl (op b a))).trans (e351.trans (congrArg (op (op (op (op (op b a) b) (op b a)) b)) (Eq.refl (op b a)))))
  have e206 : (op b b) = (op (op (op (op (op (op b a) (op a a)) (op b a)) (op b b)) (op b a)) (op b a)) := h (op b b) (op b a) (op a a)
  have e224 : (op (op (op (op (op b a) a) (op b a)) (op b b)) (op b a)) = (op (op (op (op (op b a) (op a a)) (op b a)) (op b b)) (op b a)) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op (op b a) a) (op b a)) (op b b)) (op b a))) (Eq.refl (op b a))).trans ((e204.symm.trans e206).trans (congrArg (op (op (op (op (op (op b a) (op a a)) (op b a)) (op b b)) (op b a))) (Eq.refl (op b a)))))
  have e410 : (op (op (op (op b a) a) (op b a)) (op b b)) = (op (op (op (op b a) (op a a)) (op b a)) (op b b)) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op b a) a) (op b a)) (op b b))) (Eq.refl (op b a))).trans (e224.trans (congrArg (op (op (op (op (op b a) (op a a)) (op b a)) (op b b))) (Eq.refl (op b a)))))
  have e594 : (op (op (op b a) a) (op b a)) = (op (op (op b a) (op a a)) (op b a)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b a) a) (op b a))) (Eq.refl (op b b))).trans (e410.trans (congrArg (op (op (op (op b a) (op a a)) (op b a))) (Eq.refl (op b b)))))
  have e625 : (op (op b a) a) = (op (op b a) (op a a)) := hinjR (op b a) _ _ ((congrArg (op (op (op b a) a)) (Eq.refl (op b a))).trans (e594.trans (congrArg (op (op (op b a) (op a a))) (Eq.refl (op b a)))))
  have e638 : (op (op (op b a) (op a a)) (op b a)) = (op b (op b a)) := congrArg (fun t => op t (op b a)) (((e625.symm.trans e622).trans e637.symm).trans e67.symm)
  have e639 : (op (op b (op b a)) b) = (op (op (op (op b (op b b)) b) (op b a)) b) := congrArg (fun t => op t b) (((e638.symm.trans e594.symm).trans e595).trans e452)
  have e190 : (op b b) = (op (op (op (op (op b (op b a)) b) (op b b)) b) b) := h (op b b) b (op b a)
  have e237 : b = (op (op (op (op b (op b a)) b) (op b b)) b) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e190.trans (congrArg (op (op (op (op (op b (op b a)) b) (op b b)) b)) (Eq.refl b))))
  have e423 : (op (op (op (op b a) b) b) b) = (op (op (op b (op b a)) b) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) b) b)) (Eq.refl b)).trans ((e42.symm.trans e237).trans (congrArg (op (op (op (op b (op b a)) b) (op b b))) (Eq.refl b))))
  have e607 : (op (op b b) b) = (op (op b (op b a)) b) := hinjR (op b b) _ _ ((congrArg (op (op (op b b) b)) (Eq.refl (op b b))).trans ((e528.symm.trans e423).trans (congrArg (op (op (op b (op b a)) b)) (Eq.refl (op b b)))))
  have e640 : (op (op (op (op (op b a) (op a a)) (op b a)) b) (op b a)) = (op b (op b a)) := congrArg (fun t => op t (op b a)) (((((((((e533.symm.trans e534).trans e268).trans e639.symm).trans e607.symm).trans e606).trans e617.symm).trans e622).trans e637.symm).trans e67.symm)
  have e641 : (op (op (op (op (op (op b a) b) (op b a)) b) (op b a)) (op b a)) = (op (op (op (op b a) b) (op b a)) (op b a)) := congrArg (fun t => op t (op b a)) (((((e351.symm.trans e350).trans e640).trans e638.symm).trans e594.symm).trans e595)
  have e642 : (op (op (op (op (op b a) b) (op b a)) (op b a)) (op b a)) = (op b (op b a)) := congrArg (fun t => op t (op b a)) (e641.symm.trans e61.symm)
  have e643 : (op (op (op (op (op (op b a) b) (op b a)) (op b a)) (op b a)) (op b a)) = (op (op (op (op b a) b) (op b a)) (op b a)) := congrArg (fun t => op t (op b a)) (((e642.trans e638.symm).trans e594.symm).trans e595)
  have e644 : (op (op b (op b b)) b) = (op b b) := congrArg (fun t => op t b) ((((e636.symm.trans e169).trans e643).trans e641.symm).trans e61.symm)
  have e653 : (op (op (op b (op b b)) b) (op b b)) = (op b b) := congr (congrArg op (((e617.symm.trans e622).trans e637.symm).trans e67.symm)) ((((e644.symm.trans e617.symm).trans e622).trans e637.symm).trans e67.symm)
  have e656 : (op (op (op (op b b) (op a a)) (op b b)) (op a b)) = (op b (op a b)) := congrArg (fun t => op t (op a b)) (((((((((e589.symm.trans e590).trans e528.symm).trans e422).trans e653).trans e644.symm).trans e617.symm).trans e622).trans e637.symm).trans e67.symm)
  have e140 : (op a b) = (op (op (op (op (op (op b b) (op a a)) (op b b)) (op a b)) (op b b)) (op b b)) := h (op a b) (op b b) (op a a)
  have e282 : (op (op (op (op (op b b) a) (op b b)) (op a b)) (op b b)) = (op (op (op (op (op b b) (op a a)) (op b b)) (op a b)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op b b)) (op a b)) (op b b))) (Eq.refl (op b b))).trans ((e138.symm.trans e140).trans (congrArg (op (op (op (op (op (op b b) (op a a)) (op b b)) (op a b)) (op b b))) (Eq.refl (op b b)))))
  have e466 : (op (op (op (op b b) a) (op b b)) (op a b)) = (op (op (op (op b b) (op a a)) (op b b)) (op a b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op a b))) (Eq.refl (op b b))).trans (e282.trans (congrArg (op (op (op (op (op b b) (op a a)) (op b b)) (op a b))) (Eq.refl (op b b)))))
  have e657 : (op (op b (op a b)) b) = (op (op (op (op (op b b) a) (op b b)) (op a b)) (op b b)) := congr (congrArg op (e656.symm.trans e466.symm)) ((((e67.trans e637).trans e622.symm).trans e617).trans e644)
  have e189 : (op b b) = (op (op (op (op (op b (op a b)) b) (op b b)) b) b) := h (op b b) b (op a b)
  have e238 : b = (op (op (op (op b (op a b)) b) (op b b)) b) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e189.trans (congrArg (op (op (op (op (op b (op a b)) b) (op b b)) b)) (Eq.refl b))))
  have e424 : (op (op (op (op b a) b) b) b) = (op (op (op b (op a b)) b) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) b) b)) (Eq.refl b)).trans ((e42.symm.trans e238).trans (congrArg (op (op (op (op b (op a b)) b) (op b b))) (Eq.refl b))))
  have e608 : (op (op b b) b) = (op (op b (op a b)) b) := hinjR (op b b) _ _ ((congrArg (op (op (op b b) b)) (Eq.refl (op b b))).trans ((e528.symm.trans e424).trans (congrArg (op (op (op b (op a b)) b)) (Eq.refl (op b b)))))
  have e658 : (op (op (op (op (op (op b b) b) (op b b)) (op a b)) (op b b)) (op b b)) = (op b b) := congr (congrArg op (((((((e283.symm.trans e657.symm).trans e608.symm).trans e606).trans e617.symm).trans e622).trans e637.symm).trans e67.symm)) ((((e644.symm.trans e617.symm).trans e622).trans e637.symm).trans e67.symm)
  have e666 : (op (op (op b (op b b)) b) (op a b)) = (op b b) := congr (congrArg op (((e617.symm.trans e622).trans e637.symm).trans e67.symm)) ((((((e139.trans e658).trans e644.symm).trans e617.symm).trans e622).trans e637.symm).trans e67.symm)
  have e667 : (op (op (op (op b a) b) (op a b)) b) = (op b b) := congrArg (fun t => op t b) (((((((e488.symm.trans e483).trans e666).trans e644.symm).trans e617.symm).trans e622).trans e637.symm).trans e67.symm)
  exact ((((((e304.trans e667).trans e644.symm).trans e617.symm).trans e622).trans e637.symm).trans e67.symm)

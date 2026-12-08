import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((y*x)*y)*(y*z))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:06:41.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 22206, "merges": 22205, "passes": 1, "seconds": 0.58}; 90 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y x) y) (op y z)) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e43 : a = (op (op (op (op b a) b) (op b (op (op b b) b))) b) := h a b (op (op b b) b)
  have e6755 : (op b (op b b)) = (op (op (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) (op (op (op b b) b) b)) (op (op b b) b)) := h (op b (op b b)) (op (op b b) b) b
  have e6754 : (op b (op b b)) = (op (op (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) (op (op (op b b) b) a)) (op (op b b) b)) := h (op b (op b b)) (op (op b b) b) a
  have e14372 : (op (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) (op (op (op b b) b) a)) = (op (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) (op (op (op b b) b) b)) := hinjR (op (op b b) b) _ _ ((congrArg (op (op (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) (op (op (op b b) b) a))) (Eq.refl (op (op b b) b))).trans ((e6754.symm.trans e6755).trans (congrArg (op (op (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) (op (op (op b b) b) b))) (Eq.refl (op (op b b) b)))))
  have e6775 : (op b (op b b)) = (op (op (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) (op (op (op b b) b) (op (op b b) b))) (op (op b b) b)) := h (op b (op b b)) (op (op b b) b) (op (op b b) b)
  have e14352 : (op (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) (op (op (op b b) b) a)) = (op (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) (op (op (op b b) b) (op (op b b) b))) := hinjR (op (op b b) b) _ _ ((congrArg (op (op (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) (op (op (op b b) b) a))) (Eq.refl (op (op b b) b))).trans ((e6754.symm.trans e6775).trans (congrArg (op (op (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) (op (op (op b b) b) (op (op b b) b)))) (Eq.refl (op (op b b) b)))))
  have e506 : b = (op (op (op (op b b) b) (op b a)) b) := h b b a
  have e511 : b = (op (op (op (op b b) b) (op b (op b b))) b) := h b b (op b b)
  have e20344 : (op (op (op b b) b) (op b a)) = (op (op (op b b) b) (op b (op b b))) := hinjR b _ _ ((congrArg (op (op (op (op b b) b) (op b a))) (Eq.refl b)).trans ((e506.symm.trans e511).trans (congrArg (op (op (op (op b b) b) (op b (op b b)))) (Eq.refl b))))
  have e20345 : (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) = (op (op (op (op b b) b) (op b a)) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) e20344.symm
  have e20346 : (op (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) (op (op (op b b) b) (op (op b b) b))) = (op (op (op (op (op b b) b) (op b a)) (op (op b b) b)) (op (op (op b b) b) (op (op b b) b))) := congrArg (fun t => op t (op (op (op b b) b) (op (op b b) b))) e20345
  have e20347 : (op (op (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) (op (op (op b b) b) b)) (op (op b b) b)) = (op (op (op (op (op (op b b) b) (op b a)) (op (op b b) b)) (op (op (op b b) b) (op (op b b) b))) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) ((e14372.symm.trans e14352).trans e20346)
  have e2419 : (op b a) = (op (op (op (op (op (op b b) b) (op b a)) (op (op b b) b)) (op (op (op b b) b) (op (op b b) b))) (op (op b b) b)) := h (op b a) (op (op b b) b) (op (op b b) b)
  have e20433 : (op (op b (op b b)) b) = (op (op b a) b) := congrArg (fun t => op t b) ((e6755.trans e20347).trans e2419.symm)
  have e20434 : (op (op (op b (op b b)) b) (op b (op (op b b) b))) = (op (op (op b a) b) (op b (op (op b b) b))) := congrArg (fun t => op t (op b (op (op b b) b))) e20433
  have e2463 : (op b b) = (op (op (op (op b (op b b)) b) (op b (op (op b b) b))) b) := h (op b b) b (op (op b b) b)
  have e18476 : b = (op (op (op b (op b b)) b) (op b (op (op b b) b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e2463.trans (congrArg (op (op (op (op b (op b b)) b) (op b (op (op b b) b)))) (Eq.refl b))))
  have e20435 : (op (op (op (op b a) b) (op b (op (op b b) b))) b) = (op b b) := congrArg (fun t => op t b) (e20434.symm.trans e18476.symm)
  have e9702 : (op (op b b) a) = (op (op (op (op b (op (op b b) a)) b) (op b a)) b) := h (op (op b b) a) b a
  have e9703 : (op (op b b) a) = (op (op (op (op b (op (op b b) a)) b) (op b b)) b) := h (op (op b b) a) b b
  have e11551 : (op (op (op b (op (op b b) a)) b) (op b a)) = (op (op (op b (op (op b b) a)) b) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op b (op (op b b) a)) b) (op b a))) (Eq.refl b)).trans ((e9702.symm.trans e9703).trans (congrArg (op (op (op (op b (op (op b b) a)) b) (op b b))) (Eq.refl b))))
  have e9723 : (op (op b b) a) = (op (op (op (op b (op (op b b) a)) b) (op b (op (op b b) b))) b) := h (op (op b b) a) b (op (op b b) b)
  have e11531 : (op (op (op b (op (op b b) a)) b) (op b a)) = (op (op (op b (op (op b b) a)) b) (op b (op (op b b) b))) := hinjR b _ _ ((congrArg (op (op (op (op b (op (op b b) a)) b) (op b a))) (Eq.refl b)).trans ((e9702.symm.trans e9723).trans (congrArg (op (op (op (op b (op (op b b) a)) b) (op b (op (op b b) b)))) (Eq.refl b))))
  have e9680 : (op (op b b) a) = (op (op (op (op a (op (op b b) a)) a) (op a a)) a) := h (op (op b b) a) a a
  have e11573 : (op b b) = (op (op (op a (op (op b b) a)) a) (op a a)) := hinjR a _ _ ((congrArg (op (op b b)) (Eq.refl a)).trans (e9680.trans (congrArg (op (op (op (op a (op (op b b) a)) a) (op a a))) (Eq.refl a))))
  have e20436 : (op (op (op (op a (op (op b b) a)) a) (op a a)) a) = (op a a) := congrArg (fun t => op t a) ((e11573.symm.trans e20435.symm).trans e43.symm)
  have e20612 : (op b (op (op b b) a)) = (op b (op a a)) := congrArg (op b) (e9680.trans e20436)
  have e5303 : (op b (op a a)) = (op (op (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) (op (op (op b b) b) b)) (op (op b b) b)) := h (op b (op a a)) (op (op b b) b) b
  have e5302 : (op b (op a a)) = (op (op (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) (op (op (op b b) b) a)) (op (op b b) b)) := h (op b (op a a)) (op (op b b) b) a
  have e15761 : (op (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) (op (op (op b b) b) a)) = (op (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) (op (op (op b b) b) b)) := hinjR (op (op b b) b) _ _ ((congrArg (op (op (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) (op (op (op b b) b) a))) (Eq.refl (op (op b b) b))).trans ((e5302.symm.trans e5303).trans (congrArg (op (op (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) (op (op (op b b) b) b))) (Eq.refl (op (op b b) b)))))
  have e5323 : (op b (op a a)) = (op (op (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) (op (op (op b b) b) (op (op b b) b))) (op (op b b) b)) := h (op b (op a a)) (op (op b b) b) (op (op b b) b)
  have e15741 : (op (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) (op (op (op b b) b) a)) = (op (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) (op (op (op b b) b) (op (op b b) b))) := hinjR (op (op b b) b) _ _ ((congrArg (op (op (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) (op (op (op b b) b) a))) (Eq.refl (op (op b b) b))).trans ((e5302.symm.trans e5323).trans (congrArg (op (op (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) (op (op (op b b) b) (op (op b b) b)))) (Eq.refl (op (op b b) b)))))
  have e20618 : (op (op (op b b) b) (op b (op (op b b) a))) = (op (op (op b b) b) (op b (op a a))) := congrArg (op (op (op b b) b)) e20612
  have e526 : b = (op (op (op (op b b) b) (op b (op (op b b) a))) b) := h b b (op (op b b) a)
  have e20329 : (op (op (op b b) b) (op b a)) = (op (op (op b b) b) (op b (op (op b b) a))) := hinjR b _ _ ((congrArg (op (op (op (op b b) b) (op b a))) (Eq.refl b)).trans ((e506.symm.trans e526).trans (congrArg (op (op (op (op b b) b) (op b (op (op b b) a)))) (Eq.refl b))))
  have e20619 : (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) = (op (op (op (op b b) b) (op b a)) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) (e20618.symm.trans e20329.symm)
  have e20620 : (op (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) (op (op (op b b) b) (op (op b b) b))) = (op (op (op (op (op b b) b) (op b a)) (op (op b b) b)) (op (op (op b b) b) (op (op b b) b))) := congrArg (fun t => op t (op (op (op b b) b) (op (op b b) b))) e20619
  have e20621 : (op (op (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) (op (op (op b b) b) b)) (op (op b b) b)) = (op (op (op (op (op (op b b) b) (op b a)) (op (op b b) b)) (op (op (op b b) b) (op (op b b) b))) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) ((e15761.symm.trans e15741).trans e20620)
  have e20622 : (op (op b (op (op b b) a)) b) = (op (op b a) b) := congrArg (fun t => op t b) (((e20612.trans e5303).trans e20621).trans e2419.symm)
  have e20623 : (op (op (op b (op (op b b) a)) b) (op b (op (op b b) b))) = (op (op (op b a) b) (op b (op (op b b) b))) := congrArg (fun t => op t (op b (op (op b b) b))) e20622
  have e20624 : (op (op (op (op b (op (op b b) a)) b) (op b b)) b) = (op b b) := congrArg (fun t => op t b) ((((e11551.symm.trans e11531).trans e20623).trans e20434.symm).trans e18476.symm)
  have e10165 : (op (op b b) b) = (op (op (op (op a (op (op b b) b)) a) (op a b)) a) := h (op (op b b) b) a b
  have e10164 : (op (op b b) b) = (op (op (op (op a (op (op b b) b)) a) (op a a)) a) := h (op (op b b) b) a a
  have e11110 : (op (op (op a (op (op b b) b)) a) (op a a)) = (op (op (op a (op (op b b) b)) a) (op a b)) := hinjR a _ _ ((congrArg (op (op (op (op a (op (op b b) b)) a) (op a a))) (Eq.refl a)).trans ((e10164.symm.trans e10165).trans (congrArg (op (op (op (op a (op (op b b) b)) a) (op a b))) (Eq.refl a))))
  have e10185 : (op (op b b) b) = (op (op (op (op a (op (op b b) b)) a) (op a (op (op b b) b))) a) := h (op (op b b) b) a (op (op b b) b)
  have e11090 : (op (op (op a (op (op b b) b)) a) (op a a)) = (op (op (op a (op (op b b) b)) a) (op a (op (op b b) b))) := hinjR a _ _ ((congrArg (op (op (op (op a (op (op b b) b)) a) (op a a))) (Eq.refl a)).trans ((e10164.symm.trans e10185).trans (congrArg (op (op (op (op a (op (op b b) b)) a) (op a (op (op b b) b)))) (Eq.refl a))))
  have e20577 : (op (op b b) (op (op b b) a)) = (op a (op a a)) := congr (congrArg op (e20435.symm.trans e43.symm)) (e9680.trans e20436)
  have e3365 : (op a (op a a)) = (op (op (op (op (op (op b b) a) (op a (op a a))) (op (op b b) a)) (op (op (op b b) a) (op (op b b) b))) (op (op b b) a)) := h (op a (op a a)) (op (op b b) a) (op (op b b) b)
  have e20486 : (op (op (op b b) a) (op a (op a a))) = (op (op a a) (op a (op a a))) := congrArg (fun t => op t (op a (op a a))) (e9680.trans e20436)
  have e20487 : (op (op (op (op b b) a) (op a (op a a))) (op (op b b) a)) = (op (op (op a a) (op a (op a a))) (op a a)) := congr (congrArg op e20486) (e9680.trans e20436)
  have e20441 : (op (op (op b b) a) (op (op b b) b)) = (op (op a a) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) (e9680.trans e20436)
  have e20488 : (op (op (op (op (op b b) a) (op a (op a a))) (op (op b b) a)) (op (op (op b b) a) (op (op b b) b))) = (op (op (op (op a a) (op a (op a a))) (op a a)) (op (op a a) (op (op b b) b))) := congr (congrArg op e20487) e20441
  have e2969 : (op a (op a a)) = (op (op (op (op (op a a) (op a (op a a))) (op a a)) (op (op a a) (op (op b b) b))) (op a a)) := h (op a (op a a)) (op a a) (op (op b b) b)
  have e17992 : a = (op (op (op (op a a) (op a (op a a))) (op a a)) (op (op a a) (op (op b b) b))) := hinjR (op a a) _ _ ((congrArg (op a) (Eq.refl (op a a))).trans (e2969.trans (congrArg (op (op (op (op (op a a) (op a (op a a))) (op a a)) (op (op a a) (op (op b b) b)))) (Eq.refl (op a a)))))
  have e20625 : (op (op (op (op (op (op b b) a) (op a (op a a))) (op (op b b) a)) (op (op (op b b) a) (op (op b b) b))) (op (op b b) a)) = (op a a) := congr (congrArg op (e20488.trans e17992.symm)) (((e9703.trans e20624).trans e20435.symm).trans e43.symm)
  have e20626 : (op (op (op b b) (op (op b b) a)) (op b b)) = (op a a) := congr (congrArg op ((((((((e20577.trans e3365).trans e20625).trans e20436.symm).trans e9680.symm).trans e9703).trans e20624).trans e20435.symm).trans e43.symm)) (e20435.symm.trans e43.symm)
  have e20627 : (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op b b) b)) = (op a (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) ((((((e20626.trans e20436.symm).trans e9680.symm).trans e9703).trans e20624).trans e20435.symm).trans e43.symm)
  have e9790 : (op (op b b) a) = (op (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op b b) a)) (op b b)) := h (op (op b b) a) (op b b) a
  have e9791 : (op (op b b) a) = (op (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op b b) b)) (op b b)) := h (op (op b b) a) (op b b) b
  have e11467 : (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op b b) a)) = (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op b b) b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op b b) a))) (Eq.refl (op b b))).trans ((e9790.symm.trans e9791).trans (congrArg (op (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op b b) b))) (Eq.refl (op b b)))))
  have e9810 : (op (op b b) a) = (op (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op b b) (op (op b b) a))) (op b b)) := h (op (op b b) a) (op b b) (op (op b b) a)
  have e11448 : (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op b b) a)) = (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op b b) (op (op b b) a))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op b b) a))) (Eq.refl (op b b))).trans ((e9790.symm.trans e9810).trans (congrArg (op (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op b b) (op (op b b) a)))) (Eq.refl (op b b)))))
  have e20578 : (op (op (op b b) (op (op b b) a)) (op b b)) = (op (op a (op a a)) a) := congr (congrArg op e20577) (e20435.symm.trans e43.symm)
  have e20579 : (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op b b) (op (op b b) a))) = (op (op (op a (op a a)) a) (op a (op a a))) := congr (congrArg op e20578) e20577
  have e970 : (op a a) = (op (op (op (op a (op a a)) a) (op a (op a a))) a) := h (op a a) a (op a a)
  have e19905 : a = (op (op (op a (op a a)) a) (op a (op a a))) := hinjR a _ _ ((congrArg (op a) (Eq.refl a)).trans (e970.trans (congrArg (op (op (op (op a (op a a)) a) (op a (op a a)))) (Eq.refl a))))
  have e20628 : (op (op a (op (op b b) b)) a) = (op a a) := congrArg (fun t => op t a) ((((e20627.symm.trans e11467.symm).trans e11448).trans e20579).trans e19905.symm)
  have e20629 : (op (op (op a (op (op b b) b)) a) (op a (op (op b b) b))) = (op a a) := congr (congrArg op ((((((e20628.trans e20436.symm).trans e9680.symm).trans e9703).trans e20624).trans e20435.symm).trans e43.symm)) ((((e20627.symm.trans e11467.symm).trans e11448).trans e20579).trans e19905.symm)
  have e20630 : (op (op (op (op a (op (op b b) b)) a) (op a b)) a) = (op a a) := congrArg (fun t => op t a) ((((((((e11110.symm.trans e11090).trans e20629).trans e20436.symm).trans e9680.symm).trans e9703).trans e20624).trans e20435.symm).trans e43.symm)
  have e20631 : (op (op (op b b) b) (op b (op (op b b) a))) = (op a (op b a)) := congr (congrArg op (((((((e10165.trans e20630).trans e20436.symm).trans e9680.symm).trans e9703).trans e20624).trans e20435.symm).trans e43.symm)) (((e20612.trans e5303).trans e20621).trans e2419.symm)
  have e20632 : (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) = (op (op a (op b a)) a) := congr (congrArg op (e20618.symm.trans e20631)) (((((((e10165.trans e20630).trans e20436.symm).trans e9680.symm).trans e9703).trans e20624).trans e20435.symm).trans e43.symm)
  have e3873 : (op a (op b a)) = (op (op (op (op a (op a (op b a))) a) (op a b)) a) := h (op a (op b a)) a b
  have e3872 : (op a (op b a)) = (op (op (op (op a (op a (op b a))) a) (op a a)) a) := h (op a (op b a)) a a
  have e17129 : (op (op (op a (op a (op b a))) a) (op a a)) = (op (op (op a (op a (op b a))) a) (op a b)) := hinjR a _ _ ((congrArg (op (op (op (op a (op a (op b a))) a) (op a a))) (Eq.refl a)).trans ((e3872.symm.trans e3873).trans (congrArg (op (op (op (op a (op a (op b a))) a) (op a b))) (Eq.refl a))))
  have e3893 : (op a (op b a)) = (op (op (op (op a (op a (op b a))) a) (op a (op (op b b) b))) a) := h (op a (op b a)) a (op (op b b) b)
  have e17109 : (op (op (op a (op a (op b a))) a) (op a a)) = (op (op (op a (op a (op b a))) a) (op a (op (op b b) b))) := hinjR a _ _ ((congrArg (op (op (op (op a (op a (op b a))) a) (op a a))) (Eq.refl a)).trans ((e3872.symm.trans e3893).trans (congrArg (op (op (op (op a (op a (op b a))) a) (op a (op (op b b) b)))) (Eq.refl a))))
  have e1940 : (op b a) = (op (op (op (op a (op b a)) a) (op a (op b a))) a) := h (op b a) a (op b a)
  have e18977 : b = (op (op (op a (op b a)) a) (op a (op b a))) := hinjR a _ _ ((congrArg (op b) (Eq.refl a)).trans (e1940.trans (congrArg (op (op (op (op a (op b a)) a) (op a (op b a)))) (Eq.refl a))))
  have e20634 : (op (op (op (op b b) b) (op b (op a a))) b) = (op (op a (op b a)) b) := congrArg (fun t => op t b) (e20618.symm.trans e20631)
  have e508 : b = (op (op (op (op b b) b) (op b (op a a))) b) := h b b (op a a)
  have e20637 : (op (op (op (op a (op b a)) a) (op a (op b a))) (op (op a (op b a)) b)) = (op b b) := congr (congrArg op e18977.symm) (e20634.symm.trans e508.symm)
  have e20638 : (op (op (op (op (op a (op b a)) a) (op a (op b a))) (op (op a (op b a)) b)) (op a (op b a))) = (op a (op a (op b a))) := congrArg (fun t => op t (op a (op b a))) ((e20637.trans e20435.symm).trans e43.symm)
  have e177 : a = (op (op (op (op (op a (op b a)) a) (op a (op b a))) (op (op a (op b a)) b)) (op a (op b a))) := h a (op a (op b a)) b
  have e20639 : (op (op a (op a (op b a))) a) = (op a a) := congrArg (fun t => op t a) (e20638.symm.trans e177.symm)
  have e20640 : (op (op (op a (op a (op b a))) a) (op a (op (op b b) b))) = (op a a) := congr (congrArg op ((((((e20639.trans e20436.symm).trans e9680.symm).trans e9703).trans e20624).trans e20435.symm).trans e43.symm)) ((((e20627.symm.trans e11467.symm).trans e11448).trans e20579).trans e19905.symm)
  have e20641 : (op (op (op (op a (op a (op b a))) a) (op a b)) a) = (op a a) := congrArg (fun t => op t a) ((((((((e17129.symm.trans e17109).trans e20640).trans e20436.symm).trans e9680.symm).trans e9703).trans e20624).trans e20435.symm).trans e43.symm)
  have e20642 : (op (op (op (op b b) b) (op b (op a a))) (op (op b b) b)) = (op a a) := congr (congrArg op (((((((((e20618.symm.trans e20631).trans e3873).trans e20641).trans e20436.symm).trans e9680.symm).trans e9703).trans e20624).trans e20435.symm).trans e43.symm)) (((((((e10165.trans e20630).trans e20436.symm).trans e9680.symm).trans e9703).trans e20624).trans e20435.symm).trans e43.symm)
  have e20643 : (op (op (op a (op b a)) a) (op a (op (op b b) b))) = (op a a) := congr (congrArg op (((((((e20632.symm.trans e20642).trans e20436.symm).trans e9680.symm).trans e9703).trans e20624).trans e20435.symm).trans e43.symm)) ((((e20627.symm.trans e11467.symm).trans e11448).trans e20579).trans e19905.symm)
  have e1957 : (op b a) = (op (op (op (op a (op b a)) a) (op a (op (op b b) b))) a) := h (op b a) a (op (op b b) b)
  have e18960 : b = (op (op (op a (op b a)) a) (op a (op (op b b) b))) := hinjR a _ _ ((congrArg (op b) (Eq.refl a)).trans (e1957.trans (congrArg (op (op (op (op a (op b a)) a) (op a (op (op b b) b)))) (Eq.refl a))))
  exact (((((((e43.trans e20435).trans e20624.symm).trans e9703.symm).trans e9680).trans e20436).trans e20643.symm).trans e18960.symm)

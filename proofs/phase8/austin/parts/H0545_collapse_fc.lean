import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((((y*y)*y)*(y*x))*x)*(y*z)`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:05:07.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 12110, "merges": 12085, "passes": 2, "seconds": 0.37}; 93 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op (op y y) y) (op y x)) x) (op y z))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 p1 s t : M), op s (op p0 p1) = op t (op p0 p1) → s = t := by
    intro p0 p1
    exact (Finite.injective_iff_surjective (f := fun s => op s (op p0 p1))).mpr (fun q => ⟨_, (h q p0 p1).symm⟩)
  have e19 : a = (op (op (op (op (op a a) a) (op a a)) a) (op a (op (op b a) b))) := h a a (op (op b a) b)
  have e1473 : (op a b) = (op (op (op (op (op a a) a) (op a (op a b))) (op a b)) (op a (op (op b b) b))) := h (op a b) a (op (op b b) b)
  have e1452 : (op a b) = (op (op (op (op (op a a) a) (op a (op a b))) (op a b)) (op a a)) := h (op a b) a a
  have e3389 : (op a (op a b)) = (op (op (op (op (op a a) a) (op a (op a (op a b)))) (op a (op a b))) (op a b)) := h (op a (op a b)) a b
  have e11040 : a = (op (op (op (op a a) a) (op a (op a (op a b)))) (op a (op a b))) := hinjR (op (op (op (op a a) a) (op a (op a b))) (op a b)) (op a a) _ _ ((congrArg (op a) e1452.symm).trans (e3389.trans (congrArg (op (op (op (op (op a a) a) (op a (op a (op a b)))) (op a (op a b)))) e1452)))
  have e11047 : (op (op (op (op (op a a) a) (op a (op a (op a b)))) (op a (op a b))) (op a a)) = (op a (op a a)) := congrArg (fun t => op t (op a a)) e11040.symm
  have e3388 : (op a (op a b)) = (op (op (op (op (op a a) a) (op a (op a (op a b)))) (op a (op a b))) (op a a)) := h (op a (op a b)) a a
  have e11071 : (op (op (op a a) a) (op a (op a a))) = (op (op (op a a) a) (op a (op a b))) := congrArg (op (op (op a a) a)) (e11047.symm.trans e3388.symm)
  have e2947 : (op a (op a a)) = (op (op (op (op (op b b) b) (op b (op a (op a a)))) (op a (op a a))) (op b (op (op b b) b))) := h (op a (op a a)) b (op (op b b) b)
  have e5325 : (op b (op a b)) = (op (op (op (op (op a a) a) (op a (op b (op a b)))) (op b (op a b))) (op a b)) := h (op b (op a b)) a b
  have e10786 : b = (op (op (op (op a a) a) (op a (op b (op a b)))) (op b (op a b))) := hinjR (op (op (op (op a a) a) (op a (op a b))) (op a b)) (op a a) _ _ ((congrArg (op b) e1452.symm).trans (e5325.trans (congrArg (op (op (op (op (op a a) a) (op a (op b (op a b)))) (op b (op a b)))) e1452)))
  have e10793 : (op (op (op (op (op a a) a) (op a (op b (op a b)))) (op b (op a b))) (op a (op a a))) = (op b (op a (op a a))) := congrArg (fun t => op t (op a (op a a))) e10786.symm
  have e5326 : (op b (op a b)) = (op (op (op (op (op a a) a) (op a (op b (op a b)))) (op b (op a b))) (op a (op a a))) := h (op b (op a b)) a (op a a)
  have e10794 : (op (op (op b b) b) (op b (op a (op a a)))) = (op (op (op b b) b) (op b (op a b))) := congrArg (op (op (op b b) b)) (e10793.symm.trans e5326.symm)
  have e10791 : (op (op (op (op (op a a) a) (op a (op b (op a b)))) (op b (op a b))) (op a (op a b))) = (op b (op a (op a b))) := congrArg (fun t => op t (op a (op a b))) e10786.symm
  have e5327 : (op b (op a b)) = (op (op (op (op (op a a) a) (op a (op b (op a b)))) (op b (op a b))) (op a (op a b))) := h (op b (op a b)) a (op a b)
  have e10792 : (op (op (op b b) b) (op b (op a (op a b)))) = (op (op (op b b) b) (op b (op a b))) := congrArg (op (op (op b b) b)) (e10791.symm.trans e5327.symm)
  have e11048 : (op (op (op (op b b) b) (op b (op a (op a a)))) (op a (op a a))) = (op (op (op (op b b) b) (op b (op a (op a b)))) (op a (op a b))) := congr (congrArg op (e10794.trans e10792.symm)) (e11047.symm.trans e3388.symm)
  have e3872 : (op a (op b a)) = (op (op (op (op (op a a) a) (op a (op a (op b a)))) (op a (op b a))) (op a a)) := h (op a (op b a)) a a
  have e4378 : (op a (op b b)) = (op (op (op (op (op b b) b) (op b (op a (op b b)))) (op a (op b b))) (op b a)) := h (op a (op b b)) b a
  have e2420 : (op b b) = (op (op (op (op (op a a) a) (op a (op b b))) (op b b)) (op a a)) := h (op b b) a a
  have e4379 : (op a (op b b)) = (op (op (op (op (op b b) b) (op b (op a (op b b)))) (op a (op b b))) (op b b)) := h (op a (op b b)) b b
  have e10918 : a = (op (op (op (op b b) b) (op b (op a (op b b)))) (op a (op b b))) := hinjR (op (op (op (op a a) a) (op a (op b b))) (op b b)) (op a a) _ _ ((congrArg (op a) e2420.symm).trans (e4379.trans (congrArg (op (op (op (op (op b b) b) (op b (op a (op b b)))) (op a (op b b)))) e2420)))
  have e10923 : (op (op (op (op (op b b) b) (op b (op a (op b b)))) (op a (op b b))) (op b a)) = (op a (op b a)) := congrArg (fun t => op t (op b a)) e10918.symm
  have e4 : a = (op (op (op (op (op a a) a) (op a a)) a) (op a (op b a))) := h a a (op b a)
  have e11619 : (op (op (op (op a a) a) (op a a)) a) = (op (op (op b b) b) (op b (op a (op b b)))) := hinjR (op (op (op (op a a) a) (op a (op a (op b a)))) (op a (op b a))) (op a a) _ _ ((congrArg (op (op (op (op (op a a) a) (op a a)) a)) e3872.symm).trans ((e4.symm.trans e10918).trans (congrArg (op (op (op (op b b) b) (op b (op a (op b b))))) ((e4378.trans e10923).trans e3872))))
  have e10787 : (op (op (op (op (op a a) a) (op a (op b (op a b)))) (op b (op a b))) (op a (op b b))) = (op b (op a (op b b))) := congrArg (fun t => op t (op a (op b b))) e10786.symm
  have e5329 : (op b (op a b)) = (op (op (op (op (op a a) a) (op a (op b (op a b)))) (op b (op a b))) (op a (op b b))) := h (op b (op a b)) a (op b b)
  have e10788 : (op (op (op b b) b) (op b (op a (op b b)))) = (op (op (op b b) b) (op b (op a b))) := congrArg (op (op (op b b) b)) (e10787.symm.trans e5329.symm)
  have e6315 : (op b (op b b)) = (op (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b))) (op b b)) := h (op b (op b b)) b b
  have e10648 : b = (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b))) := hinjR (op (op (op (op a a) a) (op a (op b b))) (op b b)) (op a a) _ _ ((congrArg (op b) e2420.symm).trans (e6315.trans (congrArg (op (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b)))) e2420)))
  have e10649 : (op (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b))) (op b (op b b))) = (op b (op b (op b b))) := congrArg (fun t => op t (op b (op b b))) e10648.symm
  have e6319 : (op b (op b b)) = (op (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b))) (op b (op b b))) := h (op b (op b b)) b (op b b)
  have e10919 : (op (op (op (op (op b b) b) (op b (op a (op b b)))) (op a (op b b))) (op b (op b (op b b)))) = (op a (op b (op b b))) := congr (congrArg op e10918.symm) (e10649.symm.trans e6319.symm)
  have e4391 : (op a (op b b)) = (op (op (op (op (op b b) b) (op b (op a (op b b)))) (op a (op b b))) (op b (op b (op b b)))) := h (op a (op b b)) b (op b (op b b))
  have e11041 : (op (op (op (op (op a a) a) (op a (op a (op a b)))) (op a (op a b))) (op a (op b (op b b)))) = (op a (op a (op b b))) := congr (congrArg op e11040.symm) (e10919.symm.trans e4391.symm)
  have e3401 : (op a (op a b)) = (op (op (op (op (op a a) a) (op a (op a (op a b)))) (op a (op a b))) (op a (op b (op b b)))) := h (op a (op a b)) a (op b (op b b))
  have e11620 : (op (op (op (op (op a a) a) (op a a)) a) (op a (op a (op b b)))) = (op (op (op (op b b) b) (op b (op a (op a b)))) (op a (op a b))) := congr (congrArg op ((e11619.trans e10788).trans e10792.symm)) (e11041.symm.trans e3401.symm)
  have e9 : a = (op (op (op (op (op a a) a) (op a a)) a) (op a (op a (op b b)))) := h a a (op a (op b b))
  have e11621 : (op (op (op (op (op b b) b) (op b (op a (op a a)))) (op a (op a a))) (op b (op (op b b) b))) = (op (op (op (op (op b b) b) (op b (op a (op b b)))) (op a (op b b))) (op b (op (op b b) b))) := congrArg (fun t => op t (op b (op (op b b) b))) (((e11048.trans e11620.symm).trans e9.symm).trans e10918)
  have e4399 : (op a (op b b)) = (op (op (op (op (op b b) b) (op b (op a (op b b)))) (op a (op b b))) (op b (op (op b b) b))) := h (op a (op b b)) b (op (op b b) b)
  have e11638 : (op (op (op a a) a) (op a (op a a))) = (op (op (op a a) a) (op a (op b b))) := congrArg (op (op (op a a) a)) ((e2947.trans e11621).trans e4399.symm)
  have e10795 : (op (op (op (op (op a a) a) (op a (op b (op a b)))) (op b (op a b))) (op a a)) = (op b (op a a)) := congrArg (fun t => op t (op a a)) e10786.symm
  have e5324 : (op b (op a b)) = (op (op (op (op (op a a) a) (op a (op b (op a b)))) (op b (op a b))) (op a a)) := h (op b (op a b)) a a
  have e10915 : (op a (op b (op a a))) = (op a (op b (op a b))) := congrArg (op a) (e10795.symm.trans e5324.symm)
  have e10921 : (op (op (op (op (op b b) b) (op b (op a (op b b)))) (op a (op b b))) (op b (op a (op b b)))) = (op a (op b (op a b))) := congr (congrArg op e10918.symm) (e10787.symm.trans e5329.symm)
  have e4387 : (op a (op b b)) = (op (op (op (op (op b b) b) (op b (op a (op b b)))) (op a (op b b))) (op b (op a (op b b)))) := h (op a (op b b)) b (op a (op b b))
  have e10922 : (op (op (op a a) a) (op a (op b (op a a)))) = (op (op (op a a) a) (op a (op b b))) := congrArg (op (op (op a a) a)) ((e10915.trans e10921.symm).trans e4387.symm)
  have e10916 : (op (op (op a a) a) (op a (op b (op a a)))) = (op (op (op a a) a) (op a (op b (op a b)))) := congrArg (op (op (op a a) a)) e10915
  have e508 : b = (op (op (op (op (op b b) b) (op b b)) b) (op b (op a a))) := h b b (op a a)
  have e11618 : (op (op (op (op b b) b) (op b b)) b) = (op (op (op a a) a) (op a (op b (op a b)))) := hinjR b (op a a) _ _ ((congrArg (op (op (op (op (op b b) b) (op b b)) b)) (Eq.refl (op b (op a a)))).trans ((e508.symm.trans e10786).trans (congrArg (op (op (op (op a a) a) (op a (op b (op a b))))) (e5324.trans e10795))))
  have e5808 : (op b (op b a)) = (op (op (op (op (op a a) a) (op a (op b (op b a)))) (op b (op b a))) (op a a)) := h (op b (op b a)) a a
  have e6314 : (op b (op b b)) = (op (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b))) (op b a)) := h (op b (op b b)) b a
  have e10657 : (op (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b))) (op b a)) = (op b (op b a)) := congrArg (fun t => op t (op b a)) e10648.symm
  have e510 : b = (op (op (op (op (op b b) b) (op b b)) b) (op b (op b a))) := h b b (op b a)
  have e11156 : (op (op (op (op b b) b) (op b b)) b) = (op (op (op b b) b) (op b (op b (op b b)))) := hinjR (op (op (op (op a a) a) (op a (op b (op b a)))) (op b (op b a))) (op a a) _ _ ((congrArg (op (op (op (op (op b b) b) (op b b)) b)) e5808.symm).trans ((e510.symm.trans e10648).trans (congrArg (op (op (op (op b b) b) (op b (op b (op b b))))) ((e6314.trans e10657).trans e5808))))
  have e10650 : (op (op (op b b) b) (op b (op b (op b b)))) = (op (op (op b b) b) (op b (op b b))) := congrArg (op (op (op b b) b)) (e10649.symm.trans e6319.symm)
  have e4883 : (op b (op a a)) = (op (op (op (op (op b b) b) (op b (op b (op a a)))) (op b (op a a))) (op b (op (op b b) b))) := h (op b (op a a)) b (op (op b b) b)
  have e10655 : (op (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b))) (op b (op a a))) = (op b (op b (op a a))) := congrArg (fun t => op t (op b (op a a))) e10648.symm
  have e6316 : (op b (op b b)) = (op (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b))) (op b (op a a))) := h (op b (op b b)) b (op a a)
  have e10656 : (op (op (op b b) b) (op b (op b (op a a)))) = (op (op (op b b) b) (op b (op b b))) := congrArg (op (op (op b b) b)) (e10655.symm.trans e6316.symm)
  have e10653 : (op (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b))) (op b (op a b))) = (op b (op b (op a b))) := congrArg (fun t => op t (op b (op a b))) e10648.symm
  have e6317 : (op b (op b b)) = (op (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b))) (op b (op a b))) := h (op b (op b b)) b (op a b)
  have e10654 : (op (op (op b b) b) (op b (op b (op a b)))) = (op (op (op b b) b) (op b (op b b))) := congrArg (op (op (op b b) b)) (e10653.symm.trans e6317.symm)
  have e10796 : (op (op (op (op b b) b) (op b (op b (op a a)))) (op b (op a a))) = (op (op (op (op b b) b) (op b (op b (op a b)))) (op b (op a b))) := congr (congrArg op (e10656.trans e10654.symm)) (e10795.symm.trans e5324.symm)
  have e11157 : (op (op (op (op (op b b) b) (op b b)) b) (op b (op a (op b b)))) = (op (op (op (op b b) b) (op b (op b (op a b)))) (op b (op a b))) := congr (congrArg op ((e11156.trans e10650).trans e10654.symm)) (e10787.symm.trans e5329.symm)
  have e515 : b = (op (op (op (op (op b b) b) (op b b)) b) (op b (op a (op b b)))) := h b b (op a (op b b))
  have e11158 : (op (op (op (op (op b b) b) (op b (op b (op a a)))) (op b (op a a))) (op b (op (op b b) b))) = (op (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b))) (op b (op (op b b) b))) := congrArg (fun t => op t (op b (op (op b b) b))) (((e10796.trans e11157.symm).trans e515.symm).trans e10648)
  have e6335 : (op b (op b b)) = (op (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b))) (op b (op (op b b) b))) := h (op b (op b b)) b (op (op b b) b)
  have e11160 : (op (op (op b b) b) (op b (op a a))) = (op (op (op b b) b) (op b (op b b))) := congrArg (op (op (op b b) b)) ((e4883.trans e11158).trans e6335.symm)
  have e10797 : (op (op (op b b) b) (op b (op a a))) = (op (op (op b b) b) (op b (op a b))) := congrArg (op (op (op b b) b)) (e10795.symm.trans e5324.symm)
  have e11642 : (op (op (op (op a a) a) (op a (op a b))) (op a b)) = (op (op (op (op b b) b) (op b (op a b))) (op a b)) := congrArg (fun t => op t (op a b)) ((((((((e11071.symm.trans e11638).trans e10922.symm).trans e10916).trans e11618.symm).trans e11156).trans e10650).trans e11160.symm).trans e10797)
  have e11695 : (op (op (op (op (op a a) a) (op a a)) a) (op a b)) = (op (op (op (op b b) b) (op b (op a b))) (op a b)) := congrArg (fun t => op t (op a b)) (e11619.trans e10788)
  have e1 : a = (op (op (op (op (op a a) a) (op a a)) a) (op a b)) := h a a b
  have e11696 : (op (op (op (op (op a a) a) (op a (op a b))) (op a b)) (op a (op (op b b) b))) = (op (op (op (op (op a a) a) (op a (op a (op a b)))) (op a (op a b))) (op a (op (op b b) b))) := congrArg (fun t => op t (op a (op (op b b) b))) (((e11642.trans e11695.symm).trans e1.symm).trans e11040)
  have e3409 : (op a (op a b)) = (op (op (op (op (op a a) a) (op a (op a (op a b)))) (op a (op a b))) (op a (op (op b b) b))) := h (op a (op a b)) a (op (op b b) b)
  have e11712 : (op (op (op a a) a) (op a b)) = (op (op (op a a) a) (op a (op b b))) := congrArg (op (op (op a a) a)) (((((((e1473.trans e11696).trans e3409.symm).trans e3388).trans e11047).trans e2947).trans e11621).trans e4399.symm)
  have e2463 : (op b b) = (op (op (op (op (op b b) b) (op b (op b b))) (op b b)) (op b (op (op b b) b))) := h (op b b) b (op (op b b) b)
  have e11260 : (op (op (op (op (op b b) b) (op b b)) b) (op b b)) = (op (op (op (op b b) b) (op b (op b b))) (op b b)) := congrArg (fun t => op t (op b b)) (e11156.trans e10650)
  have e507 : b = (op (op (op (op (op b b) b) (op b b)) b) (op b b)) := h b b b
  have e11261 : (op (op (op (op (op b b) b) (op b (op b b))) (op b b)) (op b (op (op b b) b))) = (op (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b))) (op b (op (op b b) b))) := congrArg (fun t => op t (op b (op (op b b) b))) ((e11260.symm.trans e507.symm).trans e10648)
  have e11263 : (op (op (op b b) b) (op b b)) = (op (op (op b b) b) (op b (op b b))) := congrArg (op (op (op b b) b)) ((e2463.trans e11261).trans e6335.symm)
  have e11715 : (op (op (op (op a a) a) (op a b)) b) = (op (op (op (op b b) b) (op b b)) b) := congrArg (fun t => op t b) ((((((e11712.trans e10922.symm).trans e10916).trans e11618.symm).trans e11156).trans e10650).trans e11263.symm)
  have e1979 : (op b a) = (op (op (op (op (op b b) b) (op b (op b a))) (op b a)) (op b (op (op b b) b))) := h (op b a) b (op (op b b) b)
  have e10659 : (op (op (op b b) b) (op b (op b a))) = (op (op (op b b) b) (op b (op b b))) := congrArg (op (op (op b b) b)) (e10657.symm.trans e6314.symm)
  have e11357 : (op (op (op (op (op b b) b) (op b b)) b) (op b a)) = (op (op (op (op b b) b) (op b (op b a))) (op b a)) := congrArg (fun t => op t (op b a)) ((e11156.trans e10650).trans e10659.symm)
  have e506 : b = (op (op (op (op (op b b) b) (op b b)) b) (op b a)) := h b b a
  have e11358 : (op (op (op (op (op b b) b) (op b (op b a))) (op b a)) (op b (op (op b b) b))) = (op (op (op (op (op b b) b) (op b (op b (op b b)))) (op b (op b b))) (op b (op (op b b) b))) := congrArg (fun t => op t (op b (op (op b b) b))) ((e11357.symm.trans e506.symm).trans e10648)
  have e11442 : (op (op b a) b) = (op (op b (op b b)) b) := congrArg (fun t => op t b) ((e1979.trans e11358).trans e6335.symm)
  have e11351 : (op (op b b) b) = (op (op b (op b b)) b) := congrArg (fun t => op t b) ((e2463.trans e11261).trans e6335.symm)
  have e11530 : (op a (op (op b a) b)) = (op a (op (op b b) b)) := congrArg (op a) (e11442.trans e11351.symm)
  have e11716 : (op (op (op (op (op a a) a) (op a b)) b) (op a (op (op b b) b))) = (op (op (op (op (op a a) a) (op a a)) a) (op a (op (op b a) b))) := congr (congrArg op ((((((e11715.trans e11156).trans e10650).trans e11160.symm).trans e10797).trans e10788.symm).trans e11619.symm)) e11530.symm
  have e505 : b = (op (op (op (op (op a a) a) (op a b)) b) (op a (op (op b b) b))) := h b a (op (op b b) b)
  exact ((e19.trans e11716.symm).trans e505.symm)

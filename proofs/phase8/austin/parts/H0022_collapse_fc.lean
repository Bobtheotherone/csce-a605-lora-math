import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((y*((y*x)*y))*y)*x)*(y*z)`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:03:22.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 13042, "merges": 13006, "passes": 2, "seconds": 0.56}; 136 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y (op (op y x) y)) y) x) (op y z))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 p1 s t : M), op s (op p0 p1) = op t (op p0 p1) → s = t := by
    intro p0 p1
    exact (Finite.injective_iff_surjective (f := fun s => op s (op p0 p1))).mpr (fun q => ⟨_, (h q p0 p1).symm⟩)
  have e19 : a = (op (op (op (op a (op (op a a) a)) a) a) (op a (op (op b a) b))) := h a a (op (op b a) b)
  have e2947 : (op a (op a a)) = (op (op (op (op b (op (op b (op a (op a a))) b)) b) (op a (op a a))) (op b (op (op b b) b))) := h (op a (op a a)) b (op (op b b) b)
  have e1452 : (op a b) = (op (op (op (op a (op (op a (op a b)) a)) a) (op a b)) (op a a)) := h (op a b) a a
  have e5325 : (op b (op a b)) = (op (op (op (op a (op (op a (op b (op a b))) a)) a) (op b (op a b))) (op a b)) := h (op b (op a b)) a b
  have e10879 : b = (op (op (op a (op (op a (op b (op a b))) a)) a) (op b (op a b))) := hinjR (op (op (op a (op (op a (op a b)) a)) a) (op a b)) (op a a) _ _ ((congrArg (op b) e1452.symm).trans (e5325.trans (congrArg (op (op (op (op a (op (op a (op b (op a b))) a)) a) (op b (op a b)))) e1452)))
  have e10892 : (op (op (op (op a (op (op a (op b (op a b))) a)) a) (op b (op a b))) (op a (op a a))) = (op b (op a (op a a))) := congrArg (fun t => op t (op a (op a a))) e10879.symm
  have e5326 : (op b (op a b)) = (op (op (op (op a (op (op a (op b (op a b))) a)) a) (op b (op a b))) (op a (op a a))) := h (op b (op a b)) a (op a a)
  have e10893 : (op (op b (op a (op a a))) b) = (op (op b (op a b)) b) := congrArg (fun t => op t b) (e10892.symm.trans e5326.symm)
  have e10894 : (op b (op (op b (op a (op a a))) b)) = (op b (op (op b (op a b)) b)) := congrArg (op b) e10893
  have e10895 : (op (op b (op (op b (op a (op a a))) b)) b) = (op (op b (op (op b (op a b)) b)) b) := congrArg (fun t => op t b) e10894
  have e10888 : (op (op (op (op a (op (op a (op b (op a b))) a)) a) (op b (op a b))) (op a (op a b))) = (op b (op a (op a b))) := congrArg (fun t => op t (op a (op a b))) e10879.symm
  have e5327 : (op b (op a b)) = (op (op (op (op a (op (op a (op b (op a b))) a)) a) (op b (op a b))) (op a (op a b))) := h (op b (op a b)) a (op a b)
  have e10889 : (op (op b (op a (op a b))) b) = (op (op b (op a b)) b) := congrArg (fun t => op t b) (e10888.symm.trans e5327.symm)
  have e10890 : (op b (op (op b (op a (op a b))) b)) = (op b (op (op b (op a b)) b)) := congrArg (op b) e10889
  have e10891 : (op (op b (op (op b (op a (op a b))) b)) b) = (op (op b (op (op b (op a b)) b)) b) := congrArg (fun t => op t b) e10890
  have e3389 : (op a (op a b)) = (op (op (op (op a (op (op a (op a (op a b))) a)) a) (op a (op a b))) (op a b)) := h (op a (op a b)) a b
  have e11303 : a = (op (op (op a (op (op a (op a (op a b))) a)) a) (op a (op a b))) := hinjR (op (op (op a (op (op a (op a b)) a)) a) (op a b)) (op a a) _ _ ((congrArg (op a) e1452.symm).trans (e3389.trans (congrArg (op (op (op (op a (op (op a (op a (op a b))) a)) a) (op a (op a b)))) e1452)))
  have e11316 : (op (op (op (op a (op (op a (op a (op a b))) a)) a) (op a (op a b))) (op a a)) = (op a (op a a)) := congrArg (fun t => op t (op a a)) e11303.symm
  have e3388 : (op a (op a b)) = (op (op (op (op a (op (op a (op a (op a b))) a)) a) (op a (op a b))) (op a a)) := h (op a (op a b)) a a
  have e11317 : (op (op (op b (op (op b (op a (op a a))) b)) b) (op a (op a a))) = (op (op (op b (op (op b (op a (op a b))) b)) b) (op a (op a b))) := congr (congrArg op (e10895.trans e10891.symm)) (e11316.symm.trans e3388.symm)
  have e3872 : (op a (op b a)) = (op (op (op (op a (op (op a (op a (op b a))) a)) a) (op a (op b a))) (op a a)) := h (op a (op b a)) a a
  have e4378 : (op a (op b b)) = (op (op (op (op b (op (op b (op a (op b b))) b)) b) (op a (op b b))) (op b a)) := h (op a (op b b)) b a
  have e2420 : (op b b) = (op (op (op (op a (op (op a (op b b)) a)) a) (op b b)) (op a a)) := h (op b b) a a
  have e4379 : (op a (op b b)) = (op (op (op (op b (op (op b (op a (op b b))) b)) b) (op a (op b b))) (op b b)) := h (op a (op b b)) b b
  have e11100 : a = (op (op (op b (op (op b (op a (op b b))) b)) b) (op a (op b b))) := hinjR (op (op (op a (op (op a (op b b)) a)) a) (op b b)) (op a a) _ _ ((congrArg (op a) e2420.symm).trans (e4379.trans (congrArg (op (op (op (op b (op (op b (op a (op b b))) b)) b) (op a (op b b)))) e2420)))
  have e11109 : (op (op (op (op b (op (op b (op a (op b b))) b)) b) (op a (op b b))) (op b a)) = (op a (op b a)) := congrArg (fun t => op t (op b a)) e11100.symm
  have e4 : a = (op (op (op (op a (op (op a a) a)) a) a) (op a (op b a))) := h a a (op b a)
  have e12254 : (op (op (op a (op (op a a) a)) a) a) = (op (op b (op (op b (op a (op b b))) b)) b) := hinjR (op (op (op a (op (op a (op a (op b a))) a)) a) (op a (op b a))) (op a a) _ _ ((congrArg (op (op (op (op a (op (op a a) a)) a) a)) e3872.symm).trans ((e4.symm.trans e11100).trans (congrArg (op (op (op b (op (op b (op a (op b b))) b)) b)) ((e4378.trans e11109).trans e3872))))
  have e10880 : (op (op (op (op a (op (op a (op b (op a b))) a)) a) (op b (op a b))) (op a (op b b))) = (op b (op a (op b b))) := congrArg (fun t => op t (op a (op b b))) e10879.symm
  have e5329 : (op b (op a b)) = (op (op (op (op a (op (op a (op b (op a b))) a)) a) (op b (op a b))) (op a (op b b))) := h (op b (op a b)) a (op b b)
  have e10881 : (op (op b (op a (op b b))) b) = (op (op b (op a b)) b) := congrArg (fun t => op t b) (e10880.symm.trans e5329.symm)
  have e10882 : (op b (op (op b (op a (op b b))) b)) = (op b (op (op b (op a b)) b)) := congrArg (op b) e10881
  have e10883 : (op (op b (op (op b (op a (op b b))) b)) b) = (op (op b (op (op b (op a b)) b)) b) := congrArg (fun t => op t b) e10882
  have e6315 : (op b (op b b)) = (op (op (op (op b (op (op b (op b (op b b))) b)) b) (op b (op b b))) (op b b)) := h (op b (op b b)) b b
  have e10648 : b = (op (op (op b (op (op b (op b (op b b))) b)) b) (op b (op b b))) := hinjR (op (op (op a (op (op a (op b b)) a)) a) (op b b)) (op a a) _ _ ((congrArg (op b) e2420.symm).trans (e6315.trans (congrArg (op (op (op (op b (op (op b (op b (op b b))) b)) b) (op b (op b b)))) e2420)))
  have e10649 : (op (op (op (op b (op (op b (op b (op b b))) b)) b) (op b (op b b))) (op b (op b b))) = (op b (op b (op b b))) := congrArg (fun t => op t (op b (op b b))) e10648.symm
  have e6319 : (op b (op b b)) = (op (op (op (op b (op (op b (op b (op b b))) b)) b) (op b (op b b))) (op b (op b b))) := h (op b (op b b)) b (op b b)
  have e11101 : (op (op (op (op b (op (op b (op a (op b b))) b)) b) (op a (op b b))) (op b (op b (op b b)))) = (op a (op b (op b b))) := congr (congrArg op e11100.symm) (e10649.symm.trans e6319.symm)
  have e4391 : (op a (op b b)) = (op (op (op (op b (op (op b (op a (op b b))) b)) b) (op a (op b b))) (op b (op b (op b b)))) := h (op a (op b b)) b (op b (op b b))
  have e11304 : (op (op (op (op a (op (op a (op a (op a b))) a)) a) (op a (op a b))) (op a (op b (op b b)))) = (op a (op a (op b b))) := congr (congrArg op e11303.symm) (e11101.symm.trans e4391.symm)
  have e3401 : (op a (op a b)) = (op (op (op (op a (op (op a (op a (op a b))) a)) a) (op a (op a b))) (op a (op b (op b b)))) := h (op a (op a b)) a (op b (op b b))
  have e12255 : (op (op (op (op a (op (op a a) a)) a) a) (op a (op a (op b b)))) = (op (op (op b (op (op b (op a (op a b))) b)) b) (op a (op a b))) := congr (congrArg op ((e12254.trans e10883).trans e10891.symm)) (e11304.symm.trans e3401.symm)
  have e9 : a = (op (op (op (op a (op (op a a) a)) a) a) (op a (op a (op b b)))) := h a a (op a (op b b))
  have e10884 : (op (op (op (op a (op (op a (op b (op a b))) a)) a) (op b (op a b))) (op a (op b a))) = (op b (op a (op b a))) := congrArg (fun t => op t (op a (op b a))) e10879.symm
  have e5328 : (op b (op a b)) = (op (op (op (op a (op (op a (op b (op a b))) a)) a) (op b (op a b))) (op a (op b a))) := h (op b (op a b)) a (op b a)
  have e10885 : (op (op b (op a (op b a))) b) = (op (op b (op a b)) b) := congrArg (fun t => op t b) (e10884.symm.trans e5328.symm)
  have e10886 : (op b (op (op b (op a (op b a))) b)) = (op b (op (op b (op a b)) b)) := congrArg (op b) e10885
  have e10887 : (op (op b (op (op b (op a (op b a))) b)) b) = (op (op b (op (op b (op a b)) b)) b) := congrArg (fun t => op t b) e10886
  have e11110 : (op (op (op b (op (op b (op a (op b a))) b)) b) (op a (op b a))) = (op (op (op b (op (op b (op a (op b b))) b)) b) (op a (op b b))) := congr (congrArg op (e10887.trans e10883.symm)) (e11109.symm.trans e4378.symm)
  have e12256 : (op (op (op (op b (op (op b (op a (op a a))) b)) b) (op a (op a a))) (op b (op (op b b) b))) = (op (op (op (op b (op (op b (op a (op b a))) b)) b) (op a (op b a))) (op b (op (op b b) b))) := congrArg (fun t => op t (op b (op (op b b) b))) ((((e11317.trans e12255.symm).trans e9.symm).trans e11100).trans e11110.symm)
  have e3915 : (op a (op b a)) = (op (op (op (op b (op (op b (op a (op b a))) b)) b) (op a (op b a))) (op b (op (op b b) b))) := h (op a (op b a)) b (op (op b b) b)
  have e12358 : (op (op a (op a a)) a) = (op (op a (op b b)) a) := congrArg (fun t => op t a) ((((e2947.trans e12256).trans e3915.symm).trans e11109.symm).trans e4378.symm)
  have e1473 : (op a b) = (op (op (op (op a (op (op a (op a b)) a)) a) (op a b)) (op a (op (op b b) b))) := h (op a b) a (op (op b b) b)
  have e11298 : (op a (op a (op b a))) = (op a (op a (op b b))) := congrArg (op a) (e11109.symm.trans e4378.symm)
  have e11305 : (op (op a (op a (op b a))) a) = (op (op a (op a b)) a) := congrArg (fun t => op t a) ((e11298.trans e11304.symm).trans e3401.symm)
  have e11299 : (op (op a (op a (op b a))) a) = (op (op a (op a (op b b))) a) := congrArg (fun t => op t a) e11298
  have e11306 : (op a (op (op a (op a b)) a)) = (op a (op (op a (op a (op b b))) a)) := congrArg (op a) (e11305.symm.trans e11299)
  have e11307 : (op (op a (op (op a (op a b)) a)) a) = (op (op a (op (op a (op a (op b b))) a)) a) := congrArg (fun t => op t a) e11306
  have e11469 : (op (op a (op a a)) a) = (op (op a (op a b)) a) := congrArg (fun t => op t a) (e11316.symm.trans e3388.symm)
  have e11470 : (op a (op (op a (op a a)) a)) = (op a (op (op a (op a (op b b))) a)) := congrArg (op a) ((e11469.trans e11305.symm).trans e11299)
  have e11471 : (op (op a (op (op a (op a a)) a)) a) = (op (op a (op (op a (op a (op b b))) a)) a) := congrArg (fun t => op t a) e11470
  have e10665 : (op (op (op (op b (op (op b (op b (op b b))) b)) b) (op b (op b b))) (op b a)) = (op b (op b a)) := congrArg (fun t => op t (op b a)) e10648.symm
  have e6314 : (op b (op b b)) = (op (op (op (op b (op (op b (op b (op b b))) b)) b) (op b (op b b))) (op b a)) := h (op b (op b b)) b a
  have e10874 : (op a (op b (op b a))) = (op a (op b (op b b))) := congrArg (op a) (e10665.symm.trans e6314.symm)
  have e11102 : (op (op a (op b (op b a))) a) = (op (op a (op b b)) a) := congrArg (fun t => op t a) ((e10874.trans e11101.symm).trans e4391.symm)
  have e10875 : (op (op a (op b (op b a))) a) = (op (op a (op b (op b b))) a) := congrArg (fun t => op t a) e10874
  have e12359 : (op a (op (op a (op a a)) a)) = (op a (op (op a (op b (op b b))) a)) := congrArg (op a) ((e12358.trans e11102.symm).trans e10875)
  have e12360 : (op (op a (op (op a (op a a)) a)) a) = (op (op a (op (op a (op b (op b b))) a)) a) := congrArg (fun t => op t a) e12359
  have e10896 : (op (op (op (op a (op (op a (op b (op a b))) a)) a) (op b (op a b))) (op a a)) = (op b (op a a)) := congrArg (fun t => op t (op a a)) e10879.symm
  have e5324 : (op b (op a b)) = (op (op (op (op a (op (op a (op b (op a b))) a)) a) (op b (op a b))) (op a a)) := h (op b (op a b)) a a
  have e11095 : (op a (op b (op a a))) = (op a (op b (op a b))) := congrArg (op a) (e10896.symm.trans e5324.symm)
  have e11105 : (op (op (op (op b (op (op b (op a (op b b))) b)) b) (op a (op b b))) (op b (op a (op b b)))) = (op a (op b (op a b))) := congr (congrArg op e11100.symm) (e10880.symm.trans e5329.symm)
  have e4387 : (op a (op b b)) = (op (op (op (op b (op (op b (op a (op b b))) b)) b) (op a (op b b))) (op b (op a (op b b)))) := h (op a (op b b)) b (op a (op b b))
  have e11106 : (op (op a (op b (op a a))) a) = (op (op a (op b b)) a) := congrArg (fun t => op t a) ((e11095.trans e11105.symm).trans e4387.symm)
  have e11107 : (op a (op (op a (op b (op a a))) a)) = (op a (op (op a (op b (op b b))) a)) := congrArg (op a) ((e11106.trans e11102.symm).trans e10875)
  have e11108 : (op (op a (op (op a (op b (op a a))) a)) a) = (op (op a (op (op a (op b (op b b))) a)) a) := congrArg (fun t => op t a) e11107
  have e11096 : (op (op a (op b (op a a))) a) = (op (op a (op b (op a b))) a) := congrArg (fun t => op t a) e11095
  have e11097 : (op a (op (op a (op b (op a a))) a)) = (op a (op (op a (op b (op a b))) a)) := congrArg (op a) e11096
  have e11098 : (op (op a (op (op a (op b (op a a))) a)) a) = (op (op a (op (op a (op b (op a b))) a)) a) := congrArg (fun t => op t a) e11097
  have e508 : b = (op (op (op (op b (op (op b b) b)) b) b) (op b (op a a))) := h b b (op a a)
  have e12253 : (op (op (op b (op (op b b) b)) b) b) = (op (op a (op (op a (op b (op a b))) a)) a) := hinjR b (op a a) _ _ ((congrArg (op (op (op (op b (op (op b b) b)) b) b)) (Eq.refl (op b (op a a)))).trans ((e508.symm.trans e10879).trans (congrArg (op (op (op a (op (op a (op b (op a b))) a)) a)) (e5324.trans e10896))))
  have e5808 : (op b (op b a)) = (op (op (op (op a (op (op a (op b (op b a))) a)) a) (op b (op b a))) (op a a)) := h (op b (op b a)) a a
  have e510 : b = (op (op (op (op b (op (op b b) b)) b) b) (op b (op b a))) := h b b (op b a)
  have e11496 : (op (op (op b (op (op b b) b)) b) b) = (op (op b (op (op b (op b (op b b))) b)) b) := hinjR (op (op (op a (op (op a (op b (op b a))) a)) a) (op b (op b a))) (op a a) _ _ ((congrArg (op (op (op (op b (op (op b b) b)) b) b)) e5808.symm).trans ((e510.symm.trans e10648).trans (congrArg (op (op (op b (op (op b (op b (op b b))) b)) b)) ((e6314.trans e10665).trans e5808))))
  have e10650 : (op (op b (op b (op b b))) b) = (op (op b (op b b)) b) := congrArg (fun t => op t b) (e10649.symm.trans e6319.symm)
  have e10651 : (op b (op (op b (op b (op b b))) b)) = (op b (op (op b (op b b)) b)) := congrArg (op b) e10650
  have e10652 : (op (op b (op (op b (op b (op b b))) b)) b) = (op (op b (op (op b (op b b)) b)) b) := congrArg (fun t => op t b) e10651
  have e4883 : (op b (op a a)) = (op (op (op (op b (op (op b (op b (op a a))) b)) b) (op b (op a a))) (op b (op (op b b) b))) := h (op b (op a a)) b (op (op b b) b)
  have e10661 : (op (op (op (op b (op (op b (op b (op b b))) b)) b) (op b (op b b))) (op b (op a a))) = (op b (op b (op a a))) := congrArg (fun t => op t (op b (op a a))) e10648.symm
  have e6316 : (op b (op b b)) = (op (op (op (op b (op (op b (op b (op b b))) b)) b) (op b (op b b))) (op b (op a a))) := h (op b (op b b)) b (op a a)
  have e10662 : (op (op b (op b (op a a))) b) = (op (op b (op b b)) b) := congrArg (fun t => op t b) (e10661.symm.trans e6316.symm)
  have e10663 : (op b (op (op b (op b (op a a))) b)) = (op b (op (op b (op b b)) b)) := congrArg (op b) e10662
  have e10664 : (op (op b (op (op b (op b (op a a))) b)) b) = (op (op b (op (op b (op b b)) b)) b) := congrArg (fun t => op t b) e10663
  have e10657 : (op (op (op (op b (op (op b (op b (op b b))) b)) b) (op b (op b b))) (op b (op a b))) = (op b (op b (op a b))) := congrArg (fun t => op t (op b (op a b))) e10648.symm
  have e6317 : (op b (op b b)) = (op (op (op (op b (op (op b (op b (op b b))) b)) b) (op b (op b b))) (op b (op a b))) := h (op b (op b b)) b (op a b)
  have e10658 : (op (op b (op b (op a b))) b) = (op (op b (op b b)) b) := congrArg (fun t => op t b) (e10657.symm.trans e6317.symm)
  have e10659 : (op b (op (op b (op b (op a b))) b)) = (op b (op (op b (op b b)) b)) := congrArg (op b) e10658
  have e10660 : (op (op b (op (op b (op b (op a b))) b)) b) = (op (op b (op (op b (op b b)) b)) b) := congrArg (fun t => op t b) e10659
  have e10897 : (op (op (op b (op (op b (op b (op a a))) b)) b) (op b (op a a))) = (op (op (op b (op (op b (op b (op a b))) b)) b) (op b (op a b))) := congr (congrArg op (e10664.trans e10660.symm)) (e10896.symm.trans e5324.symm)
  have e11497 : (op (op (op (op b (op (op b b) b)) b) b) (op b (op a (op b b)))) = (op (op (op b (op (op b (op b (op a b))) b)) b) (op b (op a b))) := congr (congrArg op ((e11496.trans e10652).trans e10660.symm)) (e10880.symm.trans e5329.symm)
  have e515 : b = (op (op (op (op b (op (op b b) b)) b) b) (op b (op a (op b b)))) := h b b (op a (op b b))
  have e11498 : (op (op (op (op b (op (op b (op b (op a a))) b)) b) (op b (op a a))) (op b (op (op b b) b))) = (op (op (op (op b (op (op b (op b (op b b))) b)) b) (op b (op b b))) (op b (op (op b b) b))) := congrArg (fun t => op t (op b (op (op b b) b))) (((e10897.trans e11497.symm).trans e515.symm).trans e10648)
  have e6335 : (op b (op b b)) = (op (op (op (op b (op (op b (op b (op b b))) b)) b) (op b (op b b))) (op b (op (op b b) b))) := h (op b (op b b)) b (op (op b b) b)
  have e11625 : (op (op b (op a a)) b) = (op (op b (op b b)) b) := congrArg (fun t => op t b) ((e4883.trans e11498).trans e6335.symm)
  have e11626 : (op b (op (op b (op a a)) b)) = (op b (op (op b (op b b)) b)) := congrArg (op b) e11625
  have e11627 : (op (op b (op (op b (op a a)) b)) b) = (op (op b (op (op b (op b b)) b)) b) := congrArg (fun t => op t b) e11626
  have e11043 : (op (op b (op a a)) b) = (op (op b (op a b)) b) := congrArg (fun t => op t b) (e10896.symm.trans e5324.symm)
  have e11044 : (op b (op (op b (op a a)) b)) = (op b (op (op b (op a b)) b)) := congrArg (op b) e11043
  have e11045 : (op (op b (op (op b (op a a)) b)) b) = (op (op b (op (op b (op a b)) b)) b) := congrArg (fun t => op t b) e11044
  have e12362 : (op (op (op a (op (op a (op a b)) a)) a) (op a b)) = (op (op (op b (op (op b (op a b)) b)) b) (op a b)) := congrArg (fun t => op t (op a b)) (((((((((e11307.trans e11471.symm).trans e12360).trans e11108.symm).trans e11098).trans e12253.symm).trans e11496).trans e10652).trans e11627.symm).trans e11045)
  have e12377 : (op (op (op (op a (op (op a a) a)) a) a) (op a b)) = (op (op (op b (op (op b (op a b)) b)) b) (op a b)) := congrArg (fun t => op t (op a b)) (e12254.trans e10883)
  have e1 : a = (op (op (op (op a (op (op a a) a)) a) a) (op a b)) := h a a b
  have e12378 : (op (op (op (op a (op (op a (op a b)) a)) a) (op a b)) (op a (op (op b b) b))) = (op (op (op (op a (op (op a (op a (op a b))) a)) a) (op a (op a b))) (op a (op (op b b) b))) := congrArg (fun t => op t (op a (op (op b b) b))) (((e12362.trans e12377.symm).trans e1.symm).trans e11303)
  have e3409 : (op a (op a b)) = (op (op (op (op a (op (op a (op a (op a b))) a)) a) (op a (op a b))) (op a (op (op b b) b))) := h (op a (op a b)) a (op (op b b) b)
  have e12479 : (op (op a b) a) = (op (op a (op b b)) a) := congrArg (fun t => op t a) (((((((((e1473.trans e12378).trans e3409.symm).trans e3388).trans e11316).trans e2947).trans e12256).trans e3915.symm).trans e11109.symm).trans e4378.symm)
  have e12480 : (op a (op (op a (op a a)) a)) = (op a (op (op a b) a)) := congrArg (op a) (e12358.trans e12479.symm)
  have e12481 : (op (op a (op (op a b) a)) a) = (op (op a (op (op a (op b (op b b))) a)) a) := congrArg (fun t => op t a) (e12480.symm.trans e12359)
  have e2463 : (op b b) = (op (op (op (op b (op (op b (op b b)) b)) b) (op b b)) (op b (op (op b b) b))) := h (op b b) b (op (op b b) b)
  have e11667 : (op (op (op (op b (op (op b b) b)) b) b) (op b b)) = (op (op (op b (op (op b (op b b)) b)) b) (op b b)) := congrArg (fun t => op t (op b b)) (e11496.trans e10652)
  have e507 : b = (op (op (op (op b (op (op b b) b)) b) b) (op b b)) := h b b b
  have e11668 : (op (op (op (op b (op (op b (op b b)) b)) b) (op b b)) (op b (op (op b b) b))) = (op (op (op (op b (op (op b (op b (op b b))) b)) b) (op b (op b b))) (op b (op (op b b) b))) := congrArg (fun t => op t (op b (op (op b b) b))) ((e11667.symm.trans e507.symm).trans e10648)
  have e11815 : (op (op b b) b) = (op (op b (op b b)) b) := congrArg (fun t => op t b) ((e2463.trans e11668).trans e6335.symm)
  have e11816 : (op b (op (op b (op a a)) b)) = (op b (op (op b b) b)) := congrArg (op b) (e11625.trans e11815.symm)
  have e11817 : (op (op b (op (op b b) b)) b) = (op (op b (op (op b (op b b)) b)) b) := congrArg (fun t => op t b) (e11816.symm.trans e11626)
  have e12482 : (op (op (op a (op (op a b) a)) a) b) = (op (op (op b (op (op b b) b)) b) b) := congrArg (fun t => op t b) ((((((e12481.trans e11108.symm).trans e11098).trans e12253.symm).trans e11496).trans e10652).trans e11817.symm)
  have e1979 : (op b a) = (op (op (op (op b (op (op b (op b a)) b)) b) (op b a)) (op b (op (op b b) b))) := h (op b a) b (op (op b b) b)
  have e10812 : (op (op b (op b a)) b) = (op (op b (op b b)) b) := congrArg (fun t => op t b) (e10665.symm.trans e6314.symm)
  have e10813 : (op b (op (op b (op b a)) b)) = (op b (op (op b (op b b)) b)) := congrArg (op b) e10812
  have e10814 : (op (op b (op (op b (op b a)) b)) b) = (op (op b (op (op b (op b b)) b)) b) := congrArg (fun t => op t b) e10813
  have e11827 : (op (op (op (op b (op (op b b) b)) b) b) (op b a)) = (op (op (op b (op (op b (op b a)) b)) b) (op b a)) := congrArg (fun t => op t (op b a)) ((e11496.trans e10652).trans e10814.symm)
  have e506 : b = (op (op (op (op b (op (op b b) b)) b) b) (op b a)) := h b b a
  have e11828 : (op (op (op (op b (op (op b (op b a)) b)) b) (op b a)) (op b (op (op b b) b))) = (op (op (op (op b (op (op b (op b b)) b)) b) (op b b)) (op b (op (op b b) b))) := congrArg (fun t => op t (op b (op (op b b) b))) (((e11827.symm.trans e506.symm).trans e507).trans e11667)
  have e11965 : (op (op b a) b) = (op (op b (op b b)) b) := congrArg (fun t => op t b) (((e1979.trans e11828).trans e11668).trans e6335.symm)
  have e12109 : (op a (op (op b a) b)) = (op a (op (op b b) b)) := congrArg (op a) (e11965.trans e11815.symm)
  have e12483 : (op (op (op (op a (op (op a b) a)) a) b) (op a (op (op b b) b))) = (op (op (op (op a (op (op a a) a)) a) a) (op a (op (op b a) b))) := congr (congrArg op ((((((e12482.trans e11496).trans e10652).trans e11627.symm).trans e11045).trans e10883.symm).trans e12254.symm)) e12109.symm
  have e505 : b = (op (op (op (op a (op (op a b) a)) a) b) (op a (op (op b b) b))) := h b a (op (op b b) b)
  exact ((e19.trans e12483.symm).trans e505.symm)

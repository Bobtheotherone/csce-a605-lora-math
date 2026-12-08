import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (y*z)*(x*(z*((z*z)*(x*z))))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:03:59.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 12574, "merges": 12543, "passes": 2, "seconds": 0.42}; 81 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op y z) (op x (op z (op (op z z) (op x z)))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 p1 s t : M), op (op p0 p1) s = op (op p0 p1) t → s = t := by
    intro p0 p1
    exact (Finite.injective_iff_surjective (f := op (op p0 p1))).mpr (fun q => ⟨_, (h q p0 p1).symm⟩)
  have e463 : a = (op (op (op (op b b) b) b) (op a (op b (op (op b b) (op a b))))) := h a (op (op b b) b) b
  have e2420 : (op b b) = (op (op a a) (op (op b b) (op a (op (op a a) (op (op b b) a))))) := h (op b b) a a
  have e10187 : (op (op b b) b) = (op (op b b) (op (op (op b b) b) (op b (op (op b b) (op (op (op b b) b) b))))) := h (op (op b b) b) b b
  have e10648 : b = (op (op (op b b) b) (op b (op (op b b) (op (op (op b b) b) b)))) := hinjL (op a a) (op (op b b) (op a (op (op a a) (op (op b b) a)))) _ _ ((congrArg (fun t => op t b) e2420.symm).trans (e10187.trans (congrArg (fun t => op t (op (op (op b b) b) (op b (op (op b b) (op (op (op b b) b) b))))) e2420)))
  have e10649 : (op (op (op b b) b) (op (op (op b b) b) (op b (op (op b b) (op (op (op b b) b) b))))) = (op (op (op b b) b) b) := congrArg (op (op (op b b) b)) e10648.symm
  have e10275 : (op (op b b) b) = (op (op (op b b) b) (op (op (op b b) b) (op b (op (op b b) (op (op (op b b) b) b))))) := h (op (op b b) b) (op b b) b
  have e1431 : (op a a) = (op (op (op (op b b) b) b) (op (op a a) (op b (op (op b b) (op (op a a) b))))) := h (op a a) (op (op b b) b) b
  have e7744 : (op (op a b) a) = (op (op a a) (op (op (op a b) a) (op a (op (op a a) (op (op (op a b) a) a))))) := h (op (op a b) a) a a
  have e9681 : (op (op b b) a) = (op (op a b) (op (op (op b b) a) (op b (op (op b b) (op (op (op b b) a) b))))) := h (op (op b b) a) a b
  have e9703 : (op (op b b) a) = (op (op b b) (op (op (op b b) a) (op b (op (op b b) (op (op (op b b) a) b))))) := h (op (op b b) a) b b
  have e10832 : a = (op (op (op b b) a) (op b (op (op b b) (op (op (op b b) a) b)))) := hinjL (op a a) (op (op b b) (op a (op (op a a) (op (op b b) a)))) _ _ ((congrArg (fun t => op t a) e2420.symm).trans (e9703.trans (congrArg (fun t => op t (op (op (op b b) a) (op b (op (op b b) (op (op (op b b) a) b))))) e2420)))
  have e10842 : (op (op a b) (op (op (op b b) a) (op b (op (op b b) (op (op (op b b) a) b))))) = (op (op a b) a) := congrArg (op (op a b)) e10832.symm
  have e66 : a = (op (op (op a b) a) (op a (op a (op (op a a) (op a a))))) := h a (op a b) a
  have e11933 : (op a (op a (op (op a a) (op a a)))) = (op b (op (op b b) (op (op (op b b) a) b))) := hinjL (op a a) (op (op (op a b) a) (op a (op (op a a) (op (op (op a b) a) a)))) _ _ ((congrArg (fun t => op t (op a (op a (op (op a a) (op a a))))) e7744.symm).trans ((e66.symm.trans e10832).trans (congrArg (fun t => op t (op b (op (op b b) (op (op (op b b) a) b)))) ((e9681.trans e10842).trans e7744))))
  have e1936 : (op b a) = (op (op a a) (op (op b a) (op a (op (op a a) (op (op b a) a))))) := h (op b a) a a
  have e9218 : (op (op b a) b) = (op (op b a) (op (op (op b a) b) (op a (op (op a a) (op (op (op b a) b) a))))) := h (op (op b a) b) b a
  have e11008 : b = (op (op (op b a) b) (op a (op (op a a) (op (op (op b a) b) a)))) := hinjL (op a a) (op (op b a) (op a (op (op a a) (op (op b a) a)))) _ _ ((congrArg (fun t => op t b) e1936.symm).trans (e9218.trans (congrArg (fun t => op t (op (op (op b a) b) (op a (op (op a a) (op (op (op b a) b) a))))) e1936)))
  have e11018 : (op (op a a) (op (op (op b a) b) (op a (op (op a a) (op (op (op b a) b) a))))) = (op (op a a) b) := congrArg (op (op a a)) e11008.symm
  have e9196 : (op (op b a) b) = (op (op a a) (op (op (op b a) b) (op a (op (op a a) (op (op (op b a) b) a))))) := h (op (op b a) b) a a
  have e11102 : (op (op b b) (op (op a a) b)) = (op (op b b) (op (op b a) b)) := congrArg (op (op b b)) (e11018.symm.trans e9196.symm)
  have e10919 : (op (op (op a b) a) b) = (op (op (op b b) a) b) := congrArg (fun t => op t b) (e10842.symm.trans e9681.symm)
  have e10833 : (op (op (op (op b b) b) b) (op (op (op b b) a) (op b (op (op b b) (op (op (op b b) a) b))))) = (op (op (op b b) b) a) := congr (congrArg op (e10649.symm.trans e10275.symm)) e10832.symm
  have e10143 : (op (op b b) a) = (op (op (op (op b b) b) b) (op (op (op b b) a) (op b (op (op b b) (op (op (op b b) a) b))))) := h (op (op b b) a) (op (op b b) b) b
  have e11009 : (op (op (op (op b b) b) a) (op (op (op b a) b) (op a (op (op a a) (op (op (op b a) b) a))))) = (op (op (op b b) a) b) := congr (congrArg op (e10833.symm.trans e10143.symm)) e11008.symm
  have e9658 : (op (op b a) b) = (op (op (op (op b b) b) a) (op (op (op b a) b) (op a (op (op a a) (op (op (op b a) b) a))))) := h (op (op b a) b) (op (op b b) b) a
  have e11010 : (op (op b b) (op (op (op a b) a) b)) = (op (op b b) (op (op b a) b)) := congrArg (op (op b b)) ((e10919.trans e11009.symm).trans e9658.symm)
  have e10920 : (op (op b b) (op (op (op a b) a) b)) = (op (op b b) (op (op (op b b) a) b)) := congrArg (op (op b b)) e10919
  have e11103 : (op b (op (op b b) (op (op a a) b))) = (op b (op (op b b) (op (op (op b b) a) b))) := congrArg (op b) ((e11102.trans e11010.symm).trans e10920)
  have e12118 : (op (op a a) (op a (op a (op (op a a) (op a a))))) = (op (op a a) (op b (op (op b b) (op (op a a) b)))) := congrArg (op (op a a)) (e11933.trans e11103.symm)
  have e0 : a = (op (op a a) (op a (op a (op (op a a) (op a a))))) := h a a a
  have e12119 : (op (op (op (op b b) b) b) (op (op a a) (op b (op (op b b) (op (op a a) b))))) = (op (op (op b b) b) a) := congr (congrArg op (e10649.symm.trans e10275.symm)) (e12118.symm.trans e0.symm)
  have e12161 : (op (op a a) (op a a)) = (op (op (op b b) a) (op (op b b) a)) := congr (congrArg op (((e1431.trans e12119).trans e10833.symm).trans e10143.symm)) (((e1431.trans e12119).trans e10833.symm).trans e10143.symm)
  have e12120 : (op (op a a) (op (op (op b b) b) a)) = (op (op (op b b) a) (op (op b b) a)) := congr (congrArg op (((e1431.trans e12119).trans e10833.symm).trans e10143.symm)) (e10833.symm.trans e10143.symm)
  have e12189 : (op a (op (op a a) (op a a))) = (op a (op (op a a) (op (op (op b b) b) a))) := congrArg (op a) (e12161.trans e12120.symm)
  have e10836 : (op (op (op b a) b) (op (op (op b b) a) (op b (op (op b b) (op (op (op b b) a) b))))) = (op (op (op b a) b) a) := congrArg (op (op (op b a) b)) e10832.symm
  have e9769 : (op (op b b) a) = (op (op (op b a) b) (op (op (op b b) a) (op b (op (op b b) (op (op (op b b) a) b))))) := h (op (op b b) a) (op b a) b
  have e10837 : (op (op a a) (op (op (op b a) b) a)) = (op (op a a) (op (op b b) a)) := congrArg (op (op a a)) (e10836.symm.trans e9769.symm)
  have e10661 : (op (op a b) (op (op (op b b) b) (op b (op (op b b) (op (op (op b b) b) b))))) = (op (op a b) b) := congrArg (op (op a b)) e10648.symm
  have e10165 : (op (op b b) b) = (op (op a b) (op (op (op b b) b) (op b (op (op b b) (op (op (op b b) b) b))))) := h (op (op b b) b) a b
  have e10743 : (op (op (op a b) b) a) = (op (op (op b b) b) a) := congrArg (fun t => op t a) (e10661.symm.trans e10165.symm)
  have e10834 : (op (op a a) (op (op (op a b) b) a)) = (op (op a a) (op (op b b) a)) := congrArg (op (op a a)) ((e10743.trans e10833.symm).trans e10143.symm)
  have e10744 : (op (op a a) (op (op (op a b) b) a)) = (op (op a a) (op (op (op b b) b) a)) := congrArg (op (op a a)) e10743
  have e10838 : (op a (op (op a a) (op (op (op b a) b) a))) = (op a (op (op a a) (op (op (op b b) b) a))) := congrArg (op a) ((e10837.trans e10834.symm).trans e10744)
  have e529 : b = (op (op (op a a) b) (op b (op b (op (op b b) (op b b))))) := h b (op a a) b
  have e12342 : (op b (op b (op (op b b) (op b b)))) = (op a (op (op a a) (op (op (op b a) b) a))) := hinjL (op a a) b _ _ ((congrArg (fun t => op t (op b (op b (op (op b b) (op b b))))) (Eq.refl (op (op a a) b))).trans ((e529.symm.trans e11008).trans (congrArg (fun t => op t (op a (op (op a a) (op (op (op b a) b) a)))) (e9196.trans e11018))))
  have e8228 : (op (op a b) b) = (op (op a a) (op (op (op a b) b) (op a (op (op a a) (op (op (op a b) b) a))))) := h (op (op a b) b) a a
  have e551 : b = (op (op (op a b) b) (op b (op b (op (op b b) (op b b))))) := h b (op a b) b
  have e11324 : (op b (op b (op (op b b) (op b b)))) = (op b (op (op b b) (op (op (op b b) b) b))) := hinjL (op a a) (op (op (op a b) b) (op a (op (op a a) (op (op (op a b) b) a)))) _ _ ((congrArg (fun t => op t (op b (op b (op (op b b) (op b b))))) e8228.symm).trans ((e551.symm.trans e10648).trans (congrArg (fun t => op t (op b (op (op b b) (op (op (op b b) b) b)))) ((e10165.trans e10661).trans e8228))))
  have e10650 : (op (op b b) (op (op (op b b) b) b)) = (op (op b b) (op (op b b) b)) := congrArg (op (op b b)) (e10649.symm.trans e10275.symm)
  have e10651 : (op b (op (op b b) (op (op (op b b) b) b))) = (op b (op (op b b) (op (op b b) b))) := congrArg (op b) e10650
  have e2883 : (op b b) = (op (op (op (op b b) b) b) (op (op b b) (op b (op (op b b) (op (op b b) b))))) := h (op b b) (op (op b b) b) b
  have e11461 : (op (op b b) (op b (op b (op (op b b) (op b b))))) = (op (op b b) (op b (op (op b b) (op (op b b) b)))) := congrArg (op (op b b)) (e11324.trans e10651)
  have e507 : b = (op (op b b) (op b (op b (op (op b b) (op b b))))) := h b b b
  have e11462 : (op (op (op (op b b) b) b) (op (op b b) (op b (op (op b b) (op (op b b) b))))) = (op (op (op b b) b) b) := congr (congrArg op (e10649.symm.trans e10275.symm)) (e11461.symm.trans e507.symm)
  have e11577 : (op (op b b) (op a b)) = (op (op (op b b) b) (op a b)) := congrArg (fun t => op t (op a b)) (((e2883.trans e11462).trans e10649.symm).trans e10275.symm)
  have e1915 : (op a b) = (op (op (op (op b b) b) b) (op (op a b) (op b (op (op b b) (op (op a b) b))))) := h (op a b) (op (op b b) b) b
  have e10758 : (op (op b b) (op (op a b) b)) = (op (op b b) (op (op b b) b)) := congrArg (op (op b b)) (e10661.symm.trans e10165.symm)
  have e10759 : (op b (op (op b b) (op (op a b) b))) = (op b (op (op b b) (op (op b b) b))) := congrArg (op b) e10758
  have e11589 : (op (op a b) (op b (op b (op (op b b) (op b b))))) = (op (op a b) (op b (op (op b b) (op (op a b) b)))) := congrArg (op (op a b)) ((e11324.trans e10651).trans e10759.symm)
  have e485 : b = (op (op a b) (op b (op b (op (op b b) (op b b))))) := h b a b
  have e11590 : (op (op (op (op b b) b) b) (op (op a b) (op b (op (op b b) (op (op a b) b))))) = (op (op (op b b) b) b) := congr (congrArg op (e10649.symm.trans e10275.symm)) (e11589.symm.trans e485.symm)
  have e11592 : (op (op (op b b) b) (op a b)) = (op (op (op b b) b) (op (op b b) b)) := congrArg (op (op (op b b) b)) (((e1915.trans e11590).trans e10649.symm).trans e10275.symm)
  have e11463 : (op (op b b) (op (op (op b b) b) b)) = (op (op (op b b) b) (op (op b b) b)) := congr (congrArg op (((e2883.trans e11462).trans e10649.symm).trans e10275.symm)) (e10649.symm.trans e10275.symm)
  have e11593 : (op b (op (op b b) (op a b))) = (op b (op (op b b) (op (op b b) b))) := congrArg (op b) (((e11577.trans e11592).trans e11463.symm).trans e10650)
  have e12343 : (op a (op a (op (op a a) (op a a)))) = (op a (op b (op (op b b) (op a b)))) := congrArg (op a) (((((e12189.trans e10838.symm).trans e12342.symm).trans e11324).trans e10651).trans e11593.symm)
  have e7723 : (op (op a a) b) = (op (op (op (op b b) b) b) (op (op (op a a) b) (op b (op (op b b) (op (op (op a a) b) b))))) := h (op (op a a) b) (op (op b b) b) b
  have e10658 : (op (op (op a a) b) (op (op (op b b) b) (op b (op (op b b) (op (op (op b b) b) b))))) = (op (op (op a a) b) b) := congrArg (op (op (op a a) b)) e10648.symm
  have e10209 : (op (op b b) b) = (op (op (op a a) b) (op (op (op b b) b) (op b (op (op b b) (op (op (op b b) b) b))))) := h (op (op b b) b) (op a a) b
  have e10659 : (op (op b b) (op (op (op a a) b) b)) = (op (op b b) (op (op b b) b)) := congrArg (op (op b b)) (e10658.symm.trans e10209.symm)
  have e10660 : (op b (op (op b b) (op (op (op a a) b) b))) = (op b (op (op b b) (op (op b b) b))) := congrArg (op b) e10659
  have e10652 : (op (op (op b a) b) (op (op (op b b) b) (op b (op (op b b) (op (op (op b b) b) b))))) = (op (op (op b a) b) b) := congrArg (op (op (op b a) b)) e10648.symm
  have e10253 : (op (op b b) b) = (op (op (op b a) b) (op (op (op b b) b) (op b (op (op b b) (op (op (op b b) b) b))))) := h (op (op b b) b) (op b a) b
  have e10653 : (op (op b b) (op (op (op b a) b) b)) = (op (op b b) (op (op b b) b)) := congrArg (op (op b b)) (e10652.symm.trans e10253.symm)
  have e10654 : (op b (op (op b b) (op (op (op b a) b) b))) = (op b (op (op b b) (op (op b b) b))) := congrArg (op b) e10653
  have e11019 : (op (op (op a a) b) (op b (op (op b b) (op (op (op a a) b) b)))) = (op (op (op b a) b) (op b (op (op b b) (op (op (op b a) b) b)))) := congr (congrArg op (e11018.symm.trans e9196.symm)) (e10660.trans e10654.symm)
  have e11325 : (op (op (op (op b b) a) b) (op b (op b (op (op b b) (op b b))))) = (op (op (op b a) b) (op b (op (op b b) (op (op (op b a) b) b)))) := congr (congrArg op (e11009.symm.trans e9658.symm)) ((e11324.trans e10651).trans e10654.symm)
  have e925 : b = (op (op (op (op b b) a) b) (op b (op b (op (op b b) (op b b))))) := h b (op (op b b) a) b
  have e11326 : (op (op (op (op b b) b) b) (op (op (op a a) b) (op b (op (op b b) (op (op (op a a) b) b))))) = (op (op (op b b) b) b) := congr (congrArg op (e10649.symm.trans e10275.symm)) ((e11019.trans e11325.symm).trans e925.symm)
  have e11436 : (op (op b b) (op (op a a) b)) = (op (op b b) (op (op b b) b)) := congrArg (op (op b b)) (((e7723.trans e11326).trans e10649.symm).trans e10275.symm)
  have e11440 : (op b (op (op b b) (op (op a a) b))) = (op b (op (op b b) (op (op b b) b))) := congrArg (op b) e11436
  have e12344 : (op (op (op (op b b) b) b) (op a (op b (op (op b b) (op a b))))) = (op (op (op b b) b) (op b (op (op b b) (op (op (op b b) b) b)))) := congr (congrArg op (e10649.symm.trans e10275.symm)) ((((e12343.symm.trans e11933).trans e11103.symm).trans e11440).trans e10651.symm)
  exact ((e463.trans e12344).trans e10648.symm)

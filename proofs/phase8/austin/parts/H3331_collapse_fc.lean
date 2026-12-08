import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (y*z)*(x*(z*((x*z)*(x*z))))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:18:10.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 12566, "merges": 12536, "passes": 2, "seconds": 0.26}; 75 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op y z) (op x (op z (op (op x z) (op x z)))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 p1 s t : M), op (op p0 p1) s = op (op p0 p1) t → s = t := by
    intro p0 p1
    exact (Finite.injective_iff_surjective (f := op (op p0 p1))).mpr (fun q => ⟨_, (h q p0 p1).symm⟩)
  have e463 : a = (op (op (op (op b b) b) b) (op a (op b (op (op a b) (op a b))))) := h a (op (op b b) b) b
  have e2420 : (op b b) = (op (op a a) (op (op b b) (op a (op (op (op b b) a) (op (op b b) a))))) := h (op b b) a a
  have e10187 : (op (op b b) b) = (op (op b b) (op (op (op b b) b) (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b))))) := h (op (op b b) b) b b
  have e10648 : b = (op (op (op b b) b) (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b)))) := hinjL (op a a) (op (op b b) (op a (op (op (op b b) a) (op (op b b) a)))) _ _ ((congrArg (fun t => op t b) e2420.symm).trans (e10187.trans (congrArg (fun t => op t (op (op (op b b) b) (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b))))) e2420)))
  have e10649 : (op (op (op b b) b) (op (op (op b b) b) (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b))))) = (op (op (op b b) b) b) := congrArg (op (op (op b b) b)) e10648.symm
  have e10275 : (op (op b b) b) = (op (op (op b b) b) (op (op (op b b) b) (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b))))) := h (op (op b b) b) (op b b) b
  have e1431 : (op a a) = (op (op (op (op b b) b) b) (op (op a a) (op b (op (op (op a a) b) (op (op a a) b))))) := h (op a a) (op (op b b) b) b
  have e7744 : (op (op a b) a) = (op (op a a) (op (op (op a b) a) (op a (op (op (op (op a b) a) a) (op (op (op a b) a) a))))) := h (op (op a b) a) a a
  have e9681 : (op (op b b) a) = (op (op a b) (op (op (op b b) a) (op b (op (op (op (op b b) a) b) (op (op (op b b) a) b))))) := h (op (op b b) a) a b
  have e9703 : (op (op b b) a) = (op (op b b) (op (op (op b b) a) (op b (op (op (op (op b b) a) b) (op (op (op b b) a) b))))) := h (op (op b b) a) b b
  have e10832 : a = (op (op (op b b) a) (op b (op (op (op (op b b) a) b) (op (op (op b b) a) b)))) := hinjL (op a a) (op (op b b) (op a (op (op (op b b) a) (op (op b b) a)))) _ _ ((congrArg (fun t => op t a) e2420.symm).trans (e9703.trans (congrArg (fun t => op t (op (op (op b b) a) (op b (op (op (op (op b b) a) b) (op (op (op b b) a) b))))) e2420)))
  have e10842 : (op (op a b) (op (op (op b b) a) (op b (op (op (op (op b b) a) b) (op (op (op b b) a) b))))) = (op (op a b) a) := congrArg (op (op a b)) e10832.symm
  have e66 : a = (op (op (op a b) a) (op a (op a (op (op a a) (op a a))))) := h a (op a b) a
  have e11931 : (op a (op a (op (op a a) (op a a)))) = (op b (op (op (op (op b b) a) b) (op (op (op b b) a) b))) := hinjL (op a a) (op (op (op a b) a) (op a (op (op (op (op a b) a) a) (op (op (op a b) a) a)))) _ _ ((congrArg (fun t => op t (op a (op a (op (op a a) (op a a))))) e7744.symm).trans ((e66.symm.trans e10832).trans (congrArg (fun t => op t (op b (op (op (op (op b b) a) b) (op (op (op b b) a) b)))) ((e9681.trans e10842).trans e7744))))
  have e1936 : (op b a) = (op (op a a) (op (op b a) (op a (op (op (op b a) a) (op (op b a) a))))) := h (op b a) a a
  have e9218 : (op (op b a) b) = (op (op b a) (op (op (op b a) b) (op a (op (op (op (op b a) b) a) (op (op (op b a) b) a))))) := h (op (op b a) b) b a
  have e11008 : b = (op (op (op b a) b) (op a (op (op (op (op b a) b) a) (op (op (op b a) b) a)))) := hinjL (op a a) (op (op b a) (op a (op (op (op b a) a) (op (op b a) a)))) _ _ ((congrArg (fun t => op t b) e1936.symm).trans (e9218.trans (congrArg (fun t => op t (op (op (op b a) b) (op a (op (op (op (op b a) b) a) (op (op (op b a) b) a))))) e1936)))
  have e11018 : (op (op a a) (op (op (op b a) b) (op a (op (op (op (op b a) b) a) (op (op (op b a) b) a))))) = (op (op a a) b) := congrArg (op (op a a)) e11008.symm
  have e9196 : (op (op b a) b) = (op (op a a) (op (op (op b a) b) (op a (op (op (op (op b a) b) a) (op (op (op b a) b) a))))) := h (op (op b a) b) a a
  have e11053 : (op (op (op a a) b) (op (op a a) b)) = (op (op (op b a) b) (op (op b a) b)) := congr (congrArg op (e11018.symm.trans e9196.symm)) (e11018.symm.trans e9196.symm)
  have e10936 : (op (op (op a b) a) b) = (op (op (op b b) a) b) := congrArg (fun t => op t b) (e10842.symm.trans e9681.symm)
  have e10833 : (op (op (op (op b b) b) b) (op (op (op b b) a) (op b (op (op (op (op b b) a) b) (op (op (op b b) a) b))))) = (op (op (op b b) b) a) := congr (congrArg op (e10649.symm.trans e10275.symm)) e10832.symm
  have e10143 : (op (op b b) a) = (op (op (op (op b b) b) b) (op (op (op b b) a) (op b (op (op (op (op b b) a) b) (op (op (op b b) a) b))))) := h (op (op b b) a) (op (op b b) b) b
  have e11009 : (op (op (op (op b b) b) a) (op (op (op b a) b) (op a (op (op (op (op b a) b) a) (op (op (op b a) b) a))))) = (op (op (op b b) a) b) := congr (congrArg op (e10833.symm.trans e10143.symm)) e11008.symm
  have e9658 : (op (op b a) b) = (op (op (op (op b b) b) a) (op (op (op b a) b) (op a (op (op (op (op b a) b) a) (op (op (op b a) b) a))))) := h (op (op b a) b) (op (op b b) b) a
  have e11010 : (op (op (op (op a b) a) b) (op (op (op a b) a) b)) = (op (op (op b a) b) (op (op b a) b)) := congr (congrArg op ((e10936.trans e11009.symm).trans e9658.symm)) ((e10936.trans e11009.symm).trans e9658.symm)
  have e10937 : (op (op (op (op a b) a) b) (op (op (op a b) a) b)) = (op (op (op (op b b) a) b) (op (op (op b b) a) b)) := congr (congrArg op e10936) e10936
  have e11057 : (op b (op (op (op a a) b) (op (op a a) b))) = (op b (op (op (op (op b b) a) b) (op (op (op b b) a) b))) := congrArg (op b) ((e11053.trans e11010.symm).trans e10937)
  have e12116 : (op (op a a) (op a (op a (op (op a a) (op a a))))) = (op (op a a) (op b (op (op (op a a) b) (op (op a a) b)))) := congrArg (op (op a a)) (e11931.trans e11057.symm)
  have e0 : a = (op (op a a) (op a (op a (op (op a a) (op a a))))) := h a a a
  have e12117 : (op (op (op (op b b) b) b) (op (op a a) (op b (op (op (op a a) b) (op (op a a) b))))) = (op (op (op b b) b) a) := congr (congrArg op (e10649.symm.trans e10275.symm)) (e12116.symm.trans e0.symm)
  have e12183 : (op (op a a) (op a a)) = (op (op (op b b) a) (op (op b b) a)) := congr (congrArg op (((e1431.trans e12117).trans e10833.symm).trans e10143.symm)) (((e1431.trans e12117).trans e10833.symm).trans e10143.symm)
  have e10661 : (op (op a b) (op (op (op b b) b) (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b))))) = (op (op a b) b) := congrArg (op (op a b)) e10648.symm
  have e10165 : (op (op b b) b) = (op (op a b) (op (op (op b b) b) (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b))))) := h (op (op b b) b) a b
  have e10760 : (op (op (op a b) b) a) = (op (op (op b b) b) a) := congrArg (fun t => op t a) (e10661.symm.trans e10165.symm)
  have e10834 : (op (op (op (op a b) b) a) (op (op (op a b) b) a)) = (op (op (op b b) a) (op (op b b) a)) := congr (congrArg op ((e10760.trans e10833.symm).trans e10143.symm)) ((e10760.trans e10833.symm).trans e10143.symm)
  have e10761 : (op (op (op (op a b) b) a) (op (op (op a b) b) a)) = (op (op (op (op b b) b) a) (op (op (op b b) b) a)) := congr (congrArg op e10760) e10760
  have e12187 : (op a (op (op a a) (op a a))) = (op a (op (op (op (op b b) b) a) (op (op (op b b) b) a))) := congrArg (op a) ((e12183.trans e10834.symm).trans e10761)
  have e10836 : (op (op (op b a) b) (op (op (op b b) a) (op b (op (op (op (op b b) a) b) (op (op (op b b) a) b))))) = (op (op (op b a) b) a) := congrArg (op (op (op b a) b)) e10832.symm
  have e9769 : (op (op b b) a) = (op (op (op b a) b) (op (op (op b b) a) (op b (op (op (op (op b b) a) b) (op (op (op b b) a) b))))) := h (op (op b b) a) (op b a) b
  have e10837 : (op (op (op (op b a) b) a) (op (op (op b a) b) a)) = (op (op (op b b) a) (op (op b b) a)) := congr (congrArg op (e10836.symm.trans e9769.symm)) (e10836.symm.trans e9769.symm)
  have e10838 : (op a (op (op (op (op b a) b) a) (op (op (op b a) b) a))) = (op a (op (op (op (op b b) b) a) (op (op (op b b) b) a))) := congrArg (op a) ((e10837.trans e10834.symm).trans e10761)
  have e529 : b = (op (op (op a a) b) (op b (op b (op (op b b) (op b b))))) := h b (op a a) b
  have e12338 : (op b (op b (op (op b b) (op b b)))) = (op a (op (op (op (op b a) b) a) (op (op (op b a) b) a))) := hinjL (op a a) b _ _ ((congrArg (fun t => op t (op b (op b (op (op b b) (op b b))))) (Eq.refl (op (op a a) b))).trans ((e529.symm.trans e11008).trans (congrArg (fun t => op t (op a (op (op (op (op b a) b) a) (op (op (op b a) b) a)))) (e9196.trans e11018))))
  have e8228 : (op (op a b) b) = (op (op a a) (op (op (op a b) b) (op a (op (op (op (op a b) b) a) (op (op (op a b) b) a))))) := h (op (op a b) b) a a
  have e551 : b = (op (op (op a b) b) (op b (op b (op (op b b) (op b b))))) := h b (op a b) b
  have e11324 : (op b (op b (op (op b b) (op b b)))) = (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b))) := hinjL (op a a) (op (op (op a b) b) (op a (op (op (op (op a b) b) a) (op (op (op a b) b) a)))) _ _ ((congrArg (fun t => op t (op b (op b (op (op b b) (op b b))))) e8228.symm).trans ((e551.symm.trans e10648).trans (congrArg (fun t => op t (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b)))) ((e10165.trans e10661).trans e8228))))
  have e10650 : (op (op (op (op b b) b) b) (op (op (op b b) b) b)) = (op (op (op b b) b) (op (op b b) b)) := congr (congrArg op (e10649.symm.trans e10275.symm)) (e10649.symm.trans e10275.symm)
  have e10651 : (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b))) = (op b (op (op (op b b) b) (op (op b b) b))) := congrArg (op b) e10650
  have e1915 : (op a b) = (op (op (op (op b b) b) b) (op (op a b) (op b (op (op (op a b) b) (op (op a b) b))))) := h (op a b) (op (op b b) b) b
  have e10695 : (op (op (op a b) b) (op (op a b) b)) = (op (op (op b b) b) (op (op b b) b)) := congr (congrArg op (e10661.symm.trans e10165.symm)) (e10661.symm.trans e10165.symm)
  have e10699 : (op b (op (op (op a b) b) (op (op a b) b))) = (op b (op (op (op b b) b) (op (op b b) b))) := congrArg (op b) e10695
  have e11589 : (op (op a b) (op b (op b (op (op b b) (op b b))))) = (op (op a b) (op b (op (op (op a b) b) (op (op a b) b)))) := congrArg (op (op a b)) ((e11324.trans e10651).trans e10699.symm)
  have e485 : b = (op (op a b) (op b (op b (op (op b b) (op b b))))) := h b a b
  have e11590 : (op (op (op (op b b) b) b) (op (op a b) (op b (op (op (op a b) b) (op (op a b) b))))) = (op (op (op b b) b) b) := congr (congrArg op (e10649.symm.trans e10275.symm)) (e11589.symm.trans e485.symm)
  have e11696 : (op (op a b) (op a b)) = (op (op (op b b) b) (op (op b b) b)) := congr (congrArg op (((e1915.trans e11590).trans e10649.symm).trans e10275.symm)) (((e1915.trans e11590).trans e10649.symm).trans e10275.symm)
  have e11700 : (op b (op (op a b) (op a b))) = (op b (op (op (op b b) b) (op (op b b) b))) := congrArg (op b) e11696
  have e12339 : (op a (op a (op (op a a) (op a a)))) = (op a (op b (op (op a b) (op a b)))) := congrArg (op a) (((((e12187.trans e10838.symm).trans e12338.symm).trans e11324).trans e10651).trans e11700.symm)
  have e11029 : (op (op (op b a) b) (op (op a a) b)) = (op (op (op b a) b) (op (op b a) b)) := congrArg (op (op (op b a) b)) (e11018.symm.trans e9196.symm)
  have e7723 : (op (op a a) b) = (op (op (op (op b b) b) b) (op (op (op a a) b) (op b (op (op (op (op a a) b) b) (op (op (op a a) b) b))))) := h (op (op a a) b) (op (op b b) b) b
  have e10658 : (op (op (op a a) b) (op (op (op b b) b) (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b))))) = (op (op (op a a) b) b) := congrArg (op (op (op a a) b)) e10648.symm
  have e10209 : (op (op b b) b) = (op (op (op a a) b) (op (op (op b b) b) (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b))))) := h (op (op b b) b) (op a a) b
  have e10659 : (op (op (op (op a a) b) b) (op (op (op a a) b) b)) = (op (op (op b b) b) (op (op b b) b)) := congr (congrArg op (e10658.symm.trans e10209.symm)) (e10658.symm.trans e10209.symm)
  have e10660 : (op b (op (op (op (op a a) b) b) (op (op (op a a) b) b))) = (op b (op (op (op b b) b) (op (op b b) b))) := congrArg (op b) e10659
  have e10652 : (op (op (op b a) b) (op (op (op b b) b) (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b))))) = (op (op (op b a) b) b) := congrArg (op (op (op b a) b)) e10648.symm
  have e10253 : (op (op b b) b) = (op (op (op b a) b) (op (op (op b b) b) (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b))))) := h (op (op b b) b) (op b a) b
  have e10653 : (op (op (op (op b a) b) b) (op (op (op b a) b) b)) = (op (op (op b b) b) (op (op b b) b)) := congr (congrArg op (e10652.symm.trans e10253.symm)) (e10652.symm.trans e10253.symm)
  have e10654 : (op b (op (op (op (op b a) b) b) (op (op (op b a) b) b))) = (op b (op (op (op b b) b) (op (op b b) b))) := congrArg (op b) e10653
  have e11019 : (op (op (op a a) b) (op b (op (op (op (op a a) b) b) (op (op (op a a) b) b)))) = (op (op (op b a) b) (op b (op (op (op (op b a) b) b) (op (op (op b a) b) b)))) := congr (congrArg op (e11018.symm.trans e9196.symm)) (e10660.trans e10654.symm)
  have e11325 : (op (op (op (op b b) a) b) (op b (op b (op (op b b) (op b b))))) = (op (op (op b a) b) (op b (op (op (op (op b a) b) b) (op (op (op b a) b) b)))) := congr (congrArg op (e11009.symm.trans e9658.symm)) ((e11324.trans e10651).trans e10654.symm)
  have e925 : b = (op (op (op (op b b) a) b) (op b (op b (op (op b b) (op b b))))) := h b (op (op b b) a) b
  have e11326 : (op (op (op (op b b) b) b) (op (op (op a a) b) (op b (op (op (op (op a a) b) b) (op (op (op a a) b) b))))) = (op (op (op b b) b) b) := congr (congrArg op (e10649.symm.trans e10275.symm)) ((e11019.trans e11325.symm).trans e925.symm)
  have e11336 : (op (op (op b a) b) (op (op a a) b)) = (op (op (op b b) b) (op (op b b) b)) := congr (congrArg op (((((e9196.trans e11018).trans e7723).trans e11326).trans e10649.symm).trans e10275.symm)) (((e7723.trans e11326).trans e10649.symm).trans e10275.symm)
  have e11340 : (op b (op (op (op a a) b) (op (op a a) b))) = (op b (op (op (op b b) b) (op (op b b) b))) := congrArg (op b) ((e11053.trans e11029.symm).trans e11336)
  have e12340 : (op (op (op (op b b) b) b) (op a (op b (op (op a b) (op a b))))) = (op (op (op b b) b) (op b (op (op (op (op b b) b) b) (op (op (op b b) b) b)))) := congr (congrArg op (e10649.symm.trans e10275.symm)) ((((e12339.symm.trans e11931).trans e11057.symm).trans e11340).trans e10651.symm)
  exact ((e463.trans e12340).trans e10648.symm)

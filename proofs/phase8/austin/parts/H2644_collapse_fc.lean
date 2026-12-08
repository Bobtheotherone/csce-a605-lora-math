import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (y*z)*(x*((x*z)*((z*z)*z)))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:16:21.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 12110, "merges": 12085, "passes": 2, "seconds": 0.56}; 86 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op y z) (op x (op (op x z) (op (op z z) z))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 p1 s t : M), op (op p0 p1) s = op (op p0 p1) t → s = t := by
    intro p0 p1
    exact (Finite.injective_iff_surjective (f := op (op p0 p1))).mpr (fun q => ⟨_, (h q p0 p1).symm⟩)
  have e463 : a = (op (op (op (op b b) b) b) (op a (op (op a b) (op (op b b) b)))) := h a (op (op b b) b) b
  have e2420 : (op b b) = (op (op a a) (op (op b b) (op (op (op b b) a) (op (op a a) a)))) := h (op b b) a a
  have e10187 : (op (op b b) b) = (op (op b b) (op (op (op b b) b) (op (op (op (op b b) b) b) (op (op b b) b)))) := h (op (op b b) b) b b
  have e10648 : b = (op (op (op b b) b) (op (op (op (op b b) b) b) (op (op b b) b))) := hinjL (op a a) (op (op b b) (op (op (op b b) a) (op (op a a) a))) _ _ ((congrArg (fun t => op t b) e2420.symm).trans (e10187.trans (congrArg (fun t => op t (op (op (op b b) b) (op (op (op (op b b) b) b) (op (op b b) b)))) e2420)))
  have e10649 : (op (op (op b b) b) (op (op (op b b) b) (op (op (op (op b b) b) b) (op (op b b) b)))) = (op (op (op b b) b) b) := congrArg (op (op (op b b) b)) e10648.symm
  have e10275 : (op (op b b) b) = (op (op (op b b) b) (op (op (op b b) b) (op (op (op (op b b) b) b) (op (op b b) b)))) := h (op (op b b) b) (op b b) b
  have e7239 : (op (op a a) a) = (op (op (op (op b b) b) b) (op (op (op a a) a) (op (op (op (op a a) a) b) (op (op b b) b)))) := h (op (op a a) a) (op (op b b) b) b
  have e1936 : (op b a) = (op (op a a) (op (op b a) (op (op (op b a) a) (op (op a a) a)))) := h (op b a) a a
  have e8734 : (op (op b a) a) = (op (op b a) (op (op (op b a) a) (op (op (op (op b a) a) a) (op (op a a) a)))) := h (op (op b a) a) b a
  have e11040 : a = (op (op (op b a) a) (op (op (op (op b a) a) a) (op (op a a) a))) := hinjL (op a a) (op (op b a) (op (op (op b a) a) (op (op a a) a))) _ _ ((congrArg (fun t => op t a) e1936.symm).trans (e8734.trans (congrArg (fun t => op t (op (op (op b a) a) (op (op (op (op b a) a) a) (op (op a a) a)))) e1936)))
  have e11047 : (op (op a a) (op (op (op b a) a) (op (op (op (op b a) a) a) (op (op a a) a)))) = (op (op a a) a) := congrArg (op (op a a)) e11040.symm
  have e8712 : (op (op b a) a) = (op (op a a) (op (op (op b a) a) (op (op (op (op b a) a) a) (op (op a a) a)))) := h (op (op b a) a) a a
  have e9218 : (op (op b a) b) = (op (op b a) (op (op (op b a) b) (op (op (op (op b a) b) a) (op (op a a) a)))) := h (op (op b a) b) b a
  have e10918 : b = (op (op (op b a) b) (op (op (op (op b a) b) a) (op (op a a) a))) := hinjL (op a a) (op (op b a) (op (op (op b a) a) (op (op a a) a))) _ _ ((congrArg (fun t => op t b) e1936.symm).trans (e9218.trans (congrArg (fun t => op t (op (op (op b a) b) (op (op (op (op b a) b) a) (op (op a a) a)))) e1936)))
  have e10923 : (op (op (op a a) a) (op (op (op b a) b) (op (op (op (op b a) b) a) (op (op a a) a)))) = (op (op (op a a) a) b) := congrArg (op (op (op a a) a)) e10918.symm
  have e9240 : (op (op b a) b) = (op (op (op a a) a) (op (op (op b a) b) (op (op (op (op b a) b) a) (op (op a a) a)))) := h (op (op b a) b) (op a a) a
  have e10924 : (op (op (op (op a a) a) b) (op (op b b) b)) = (op (op (op b a) b) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) (e10923.symm.trans e9240.symm)
  have e10921 : (op (op (op b a) a) (op (op (op b a) b) (op (op (op (op b a) b) a) (op (op a a) a)))) = (op (op (op b a) a) b) := congrArg (op (op (op b a) a)) e10918.symm
  have e9284 : (op (op b a) b) = (op (op (op b a) a) (op (op (op b a) b) (op (op (op (op b a) b) a) (op (op a a) a)))) := h (op (op b a) b) (op b a) a
  have e10922 : (op (op (op (op b a) a) b) (op (op b b) b)) = (op (op (op b a) b) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) (e10921.symm.trans e9284.symm)
  have e11050 : (op (op (op a a) a) (op (op (op (op a a) a) b) (op (op b b) b))) = (op (op (op b a) a) (op (op (op (op b a) a) b) (op (op b b) b))) := congr (congrArg op (e11047.symm.trans e8712.symm)) (e10924.trans e10922.symm)
  have e9703 : (op (op b b) a) = (op (op b b) (op (op (op b b) a) (op (op (op (op b b) a) b) (op (op b b) b)))) := h (op (op b b) a) b b
  have e10786 : a = (op (op (op b b) a) (op (op (op (op b b) a) b) (op (op b b) b))) := hinjL (op a a) (op (op b b) (op (op (op b b) a) (op (op a a) a))) _ _ ((congrArg (fun t => op t a) e2420.symm).trans (e9703.trans (congrArg (fun t => op t (op (op (op b b) a) (op (op (op (op b b) a) b) (op (op b b) b)))) e2420)))
  have e10787 : (op (op (op (op b b) b) b) (op (op (op b b) a) (op (op (op (op b b) a) b) (op (op b b) b)))) = (op (op (op b b) b) a) := congr (congrArg op (e10649.symm.trans e10275.symm)) e10786.symm
  have e10143 : (op (op b b) a) = (op (op (op (op b b) b) b) (op (op (op b b) a) (op (op (op (op b b) a) b) (op (op b b) b)))) := h (op (op b b) a) (op (op b b) b) b
  have e11041 : (op (op (op (op b b) b) a) (op (op (op b a) a) (op (op (op (op b a) a) a) (op (op a a) a)))) = (op (op (op b b) a) a) := congr (congrArg op (e10787.symm.trans e10143.symm)) e11040.symm
  have e9174 : (op (op b a) a) = (op (op (op (op b b) b) a) (op (op (op b a) a) (op (op (op (op b a) a) a) (op (op a a) a)))) := h (op (op b a) a) (op (op b b) b) a
  have e7744 : (op (op a b) a) = (op (op a a) (op (op (op a b) a) (op (op (op (op a b) a) a) (op (op a a) a)))) := h (op (op a b) a) a a
  have e9681 : (op (op b b) a) = (op (op a b) (op (op (op b b) a) (op (op (op (op b b) a) b) (op (op b b) b)))) := h (op (op b b) a) a b
  have e10793 : (op (op a b) (op (op (op b b) a) (op (op (op (op b b) a) b) (op (op b b) b)))) = (op (op a b) a) := congrArg (op (op a b)) e10786.symm
  have e66 : a = (op (op (op a b) a) (op a (op (op a a) (op (op a a) a)))) := h a (op a b) a
  have e11618 : (op a (op (op a a) (op (op a a) a))) = (op (op (op (op b b) a) b) (op (op b b) b)) := hinjL (op a a) (op (op (op a b) a) (op (op (op (op a b) a) a) (op (op a a) a))) _ _ ((congrArg (fun t => op t (op a (op (op a a) (op (op a a) a)))) e7744.symm).trans ((e66.symm.trans e10786).trans (congrArg (fun t => op t (op (op (op (op b b) a) b) (op (op b b) b))) ((e9681.trans e10793).trans e7744))))
  have e10852 : (op (op (op a b) a) b) = (op (op (op b b) a) b) := congrArg (fun t => op t b) (e10793.symm.trans e9681.symm)
  have e10853 : (op (op (op (op a b) a) b) (op (op b b) b)) = (op (op (op (op b b) a) b) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) e10852
  have e10919 : (op (op (op (op b b) b) a) (op (op (op b a) b) (op (op (op (op b a) b) a) (op (op a a) a)))) = (op (op (op b b) a) b) := congr (congrArg op (e10787.symm.trans e10143.symm)) e10918.symm
  have e9658 : (op (op b a) b) = (op (op (op (op b b) b) a) (op (op (op b a) b) (op (op (op (op b a) b) a) (op (op a a) a)))) := h (op (op b a) b) (op (op b b) b) a
  have e10920 : (op (op (op (op a b) a) b) (op (op b b) b)) = (op (op (op b a) b) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) ((e10852.trans e10919.symm).trans e9658.symm)
  have e11619 : (op (op (op (op b b) a) a) (op a (op (op a a) (op (op a a) a)))) = (op (op (op b a) a) (op (op (op (op b a) a) b) (op (op b b) b))) := congr (congrArg op (e11041.symm.trans e9174.symm)) (((e11618.trans e10853.symm).trans e10920).trans e10922.symm)
  have e440 : a = (op (op (op (op b b) a) a) (op a (op (op a a) (op (op a a) a)))) := h a (op (op b b) a) a
  have e11620 : (op (op (op (op b b) b) b) (op (op (op a a) a) (op (op (op (op a a) a) b) (op (op b b) b)))) = (op (op (op b b) b) a) := congr (congrArg op (e10649.symm.trans e10275.symm)) ((e11050.trans e11619.symm).trans e440.symm)
  have e11689 : (op (op a a) (op (op a a) a)) = (op (op a a) (op (op b b) a)) := congrArg (op (op a a)) (((e7239.trans e11620).trans e10787.symm).trans e10143.symm)
  have e1431 : (op a a) = (op (op (op (op b b) b) b) (op (op a a) (op (op (op a a) b) (op (op b b) b)))) := h (op a a) (op (op b b) b) b
  have e10925 : (op (op a a) (op (op (op b a) b) (op (op (op (op b a) b) a) (op (op a a) a)))) = (op (op a a) b) := congrArg (op (op a a)) e10918.symm
  have e9196 : (op (op b a) b) = (op (op a a) (op (op (op b a) b) (op (op (op (op b a) b) a) (op (op a a) a)))) := h (op (op b a) b) a a
  have e10932 : (op (op (op a a) b) (op (op b b) b)) = (op (op (op b a) b) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) (e10925.symm.trans e9196.symm)
  have e11759 : (op (op a a) (op a (op (op a a) (op (op a a) a)))) = (op (op a a) (op (op (op a a) b) (op (op b b) b))) := congrArg (op (op a a)) (((e11618.trans e10853.symm).trans e10920).trans e10932.symm)
  have e0 : a = (op (op a a) (op a (op (op a a) (op (op a a) a)))) := h a a a
  have e11760 : (op (op (op (op b b) b) b) (op (op a a) (op (op (op a a) b) (op (op b b) b)))) = (op (op (op b b) b) a) := congr (congrArg op (e10649.symm.trans e10275.symm)) (e11759.symm.trans e0.symm)
  have e11773 : (op (op a a) (op (op b b) a)) = (op (op (op b b) a) (op (op b b) a)) := congrArg (fun t => op t (op (op b b) a)) (((e1431.trans e11760).trans e10787.symm).trans e10143.symm)
  have e11621 : (op (op (op (op b b) b) a) (op (op a a) a)) = (op (op (op b b) a) (op (op b b) a)) := congr (congrArg op (e10787.symm.trans e10143.symm)) (((e7239.trans e11620).trans e10787.symm).trans e10143.symm)
  have e10657 : (op (op a b) (op (op (op b b) b) (op (op (op (op b b) b) b) (op (op b b) b)))) = (op (op a b) b) := congrArg (op (op a b)) e10648.symm
  have e10165 : (op (op b b) b) = (op (op a b) (op (op (op b b) b) (op (op (op (op b b) b) b) (op (op b b) b)))) := h (op (op b b) b) a b
  have e10720 : (op (op (op a b) b) a) = (op (op (op b b) b) a) := congrArg (fun t => op t a) (e10657.symm.trans e10165.symm)
  have e10721 : (op (op (op (op a b) b) a) (op (op a a) a)) = (op (op (op (op b b) b) a) (op (op a a) a)) := congrArg (fun t => op t (op (op a a) a)) e10720
  have e10788 : (op (op (op (op a b) b) a) (op (op a a) a)) = (op (op (op b b) a) (op (op a a) a)) := congrArg (fun t => op t (op (op a a) a)) ((e10720.trans e10787.symm).trans e10143.symm)
  have e10789 : (op (op (op b a) b) (op (op (op b b) a) (op (op (op (op b b) a) b) (op (op b b) b)))) = (op (op (op b a) b) a) := congrArg (op (op (op b a) b)) e10786.symm
  have e9769 : (op (op b b) a) = (op (op (op b a) b) (op (op (op b b) a) (op (op (op (op b b) a) b) (op (op b b) b)))) := h (op (op b b) a) (op b a) b
  have e10790 : (op (op (op (op b a) b) a) (op (op a a) a)) = (op (op (op b b) a) (op (op a a) a)) := congrArg (fun t => op t (op (op a a) a)) (e10789.symm.trans e9769.symm)
  have e529 : b = (op (op (op a a) b) (op b (op (op b b) (op (op b b) b)))) := h b (op a a) b
  have e11930 : (op b (op (op b b) (op (op b b) b))) = (op (op (op (op b a) b) a) (op (op a a) a)) := hinjL (op a a) b _ _ ((congrArg (fun t => op t (op b (op (op b b) (op (op b b) b)))) (Eq.refl (op (op a a) b))).trans ((e529.symm.trans e10918).trans (congrArg (fun t => op t (op (op (op (op b a) b) a) (op (op a a) a))) (e9196.trans e10925))))
  have e8228 : (op (op a b) b) = (op (op a a) (op (op (op a b) b) (op (op (op (op a b) b) a) (op (op a a) a)))) := h (op (op a b) b) a a
  have e551 : b = (op (op (op a b) b) (op b (op (op b b) (op (op b b) b)))) := h b (op a b) b
  have e11156 : (op b (op (op b b) (op (op b b) b))) = (op (op (op (op b b) b) b) (op (op b b) b)) := hinjL (op a a) (op (op (op a b) b) (op (op (op (op a b) b) a) (op (op a a) a))) _ _ ((congrArg (fun t => op t (op b (op (op b b) (op (op b b) b)))) e8228.symm).trans ((e551.symm.trans e10648).trans (congrArg (fun t => op t (op (op (op (op b b) b) b) (op (op b b) b))) ((e10165.trans e10657).trans e8228))))
  have e10650 : (op (op (op (op b b) b) b) (op (op b b) b)) = (op (op (op b b) b) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) (e10649.symm.trans e10275.symm)
  have e1915 : (op a b) = (op (op (op (op b b) b) b) (op (op a b) (op (op (op a b) b) (op (op b b) b)))) := h (op a b) (op (op b b) b) b
  have e10663 : (op (op (op a b) b) (op (op b b) b)) = (op (op (op b b) b) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) (e10657.symm.trans e10165.symm)
  have e11357 : (op (op a b) (op b (op (op b b) (op (op b b) b)))) = (op (op a b) (op (op (op a b) b) (op (op b b) b))) := congrArg (op (op a b)) ((e11156.trans e10650).trans e10663.symm)
  have e485 : b = (op (op a b) (op b (op (op b b) (op (op b b) b)))) := h b a b
  have e11358 : (op (op (op (op b b) b) b) (op (op a b) (op (op (op a b) b) (op (op b b) b)))) = (op (op (op b b) b) b) := congr (congrArg op (e10649.symm.trans e10275.symm)) (e11357.symm.trans e485.symm)
  have e7723 : (op (op a a) b) = (op (op (op (op b b) b) b) (op (op (op a a) b) (op (op (op (op a a) b) b) (op (op b b) b)))) := h (op (op a a) b) (op (op b b) b) b
  have e10655 : (op (op (op a a) b) (op (op (op b b) b) (op (op (op (op b b) b) b) (op (op b b) b)))) = (op (op (op a a) b) b) := congrArg (op (op (op a a) b)) e10648.symm
  have e10209 : (op (op b b) b) = (op (op (op a a) b) (op (op (op b b) b) (op (op (op (op b b) b) b) (op (op b b) b)))) := h (op (op b b) b) (op a a) b
  have e10656 : (op (op (op (op a a) b) b) (op (op b b) b)) = (op (op (op b b) b) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) (e10655.symm.trans e10209.symm)
  have e10651 : (op (op (op b a) b) (op (op (op b b) b) (op (op (op (op b b) b) b) (op (op b b) b)))) = (op (op (op b a) b) b) := congrArg (op (op (op b a) b)) e10648.symm
  have e10253 : (op (op b b) b) = (op (op (op b a) b) (op (op (op b b) b) (op (op (op (op b b) b) b) (op (op b b) b)))) := h (op (op b b) b) (op b a) b
  have e10652 : (op (op (op (op b a) b) b) (op (op b b) b)) = (op (op (op b b) b) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) (e10651.symm.trans e10253.symm)
  have e10926 : (op (op (op a a) b) (op (op (op (op a a) b) b) (op (op b b) b))) = (op (op (op b a) b) (op (op (op (op b a) b) b) (op (op b b) b))) := congr (congrArg op (e10925.symm.trans e9196.symm)) (e10656.trans e10652.symm)
  have e11157 : (op (op (op (op b b) a) b) (op b (op (op b b) (op (op b b) b)))) = (op (op (op b a) b) (op (op (op (op b a) b) b) (op (op b b) b))) := congr (congrArg op (e10919.symm.trans e9658.symm)) ((e11156.trans e10650).trans e10652.symm)
  have e925 : b = (op (op (op (op b b) a) b) (op b (op (op b b) (op (op b b) b)))) := h b (op (op b b) a) b
  have e11158 : (op (op (op (op b b) b) b) (op (op (op a a) b) (op (op (op (op a a) b) b) (op (op b b) b)))) = (op (op (op b b) b) b) := congr (congrArg op (e10649.symm.trans e10275.symm)) ((e10926.trans e11157.symm).trans e925.symm)
  have e11375 : (op (op a b) (op (op b a) b)) = (op (op (op b b) b) (op (op b b) b)) := congr (congrArg op (((e1915.trans e11358).trans e10649.symm).trans e10275.symm)) (((((e9196.trans e10925).trans e7723).trans e11158).trans e10649.symm).trans e10275.symm)
  have e10994 : (op (op a b) (op (op a a) b)) = (op (op a b) (op (op b a) b)) := congrArg (op (op a b)) (e10925.symm.trans e9196.symm)
  have e11248 : (op (op a b) (op (op a a) b)) = (op (op a b) (op (op b b) b)) := congrArg (op (op a b)) (((e7723.trans e11158).trans e10649.symm).trans e10275.symm)
  have e11931 : (op a (op (op a a) (op (op a a) a))) = (op a (op (op a b) (op (op b b) b))) := congrArg (op a) (((((((((((e11689.trans e11773).trans e11621.symm).trans e10721.symm).trans e10788).trans e10790.symm).trans e11930.symm).trans e11156).trans e10650).trans e11375.symm).trans e10994.symm).trans e11248)
  have e11173 : (op (op (op a a) b) (op (op b b) b)) = (op (op (op b b) b) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) (((e7723.trans e11158).trans e10649.symm).trans e10275.symm)
  have e11932 : (op (op (op (op b b) b) b) (op a (op (op a b) (op (op b b) b)))) = (op (op (op b b) b) (op (op (op (op b b) b) b) (op (op b b) b))) := congr (congrArg op (e10649.symm.trans e10275.symm)) ((((((e11931.symm.trans e11618).trans e10853.symm).trans e10920).trans e10932.symm).trans e11173).trans e10650.symm)
  exact ((e463.trans e11932).trans e10648.symm)

import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (y*z)*(x*(z*(z*z)))`, written by p8/austincert.py fc (austincert v1 (G1, 2026-11-20)) at 2026-11-20 12:42:45.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "nodes": 11594, "merges": 11583, "passes": 2, "seconds": 0.17}; 86 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op y z) (op x (op z (op z z))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 p1 s t : M), op (op p0 p1) s = op (op p0 p1) t → s = t := by
    intro p0 p1
    exact (Finite.injective_iff_surjective (f := op (op p0 p1))).mpr (fun q => ⟨_, (h q p0 p1).symm⟩)
  have e484 : b = (op (op a a) (op b (op a (op a a)))) := h b a a
  have e2420 : (op b b) = (op (op a a) (op (op b b) (op a (op a a)))) := h (op b b) a a
  have e10187 : (op (op b b) b) = (op (op b b) (op (op (op b b) b) (op b (op b b)))) := h (op (op b b) b) b b
  have e10648 : b = (op (op (op b b) b) (op b (op b b))) := hinjL (op a a) (op (op b b) (op a (op a a))) _ _ ((congrArg (fun t => op t b) e2420.symm).trans (e10187.trans (congrArg (fun t => op t (op (op (op b b) b) (op b (op b b)))) e2420)))
  have e2411 : (op b a) = (op (op (op (op b b) b) (op b (op b b))) (op (op b a) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b a) (op (op b b) b) (op b (op b b))
  have e11348 : a = (op (op b a) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op b (op a (op a a))) _ _ ((congrArg (fun t => op t a) e484.symm).trans (e2411.trans (congrArg (fun t => op t (op (op b a) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10648.symm.trans e484))))
  have e6283 : (op b (op b a)) = (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op b a)) (op (op b b) b) (op b (op b b))
  have e11056 : (op b a) = (op (op b (op b a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op b (op a (op a a))) _ _ ((congrArg (fun t => op t (op b a)) e484.symm).trans (e6283.trans (congrArg (fun t => op t (op (op b (op b a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10648.symm.trans e484))))
  have e6281 : (op b (op b a)) = (op (op (op (op b b) b) (op b (op a b))) (op (op b (op b a)) (op (op b (op a b)) (op (op b (op a b)) (op b (op a b)))))) := h (op b (op b a)) (op (op b b) b) (op b (op a b))
  have e5777 : (op b (op a b)) = (op (op (op (op b b) a) (op b (op b b))) (op (op b (op a b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op a b)) (op (op b b) a) (op b (op b b))
  have e9703 : (op (op b b) a) = (op (op b b) (op (op (op b b) a) (op b (op b b)))) := h (op (op b b) a) b b
  have e10738 : a = (op (op (op b b) a) (op b (op b b))) := hinjL (op a a) (op (op b b) (op a (op a a))) _ _ ((congrArg (fun t => op t a) e2420.symm).trans (e9703.trans (congrArg (fun t => op t (op (op (op b b) a) (op b (op b b)))) e2420)))
  have e5799 : (op b (op a b)) = (op (op (op (op b b) b) (op b (op b b))) (op (op b (op a b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op a b)) (op (op b b) b) (op b (op b b))
  have e11124 : (op a b) = (op (op b (op a b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op b (op a (op a a))) _ _ ((congrArg (fun t => op t (op a b)) e484.symm).trans (e5799.trans (congrArg (fun t => op t (op (op b (op a b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10648.symm.trans e484))))
  have e11125 : (op (op (op (op b b) a) (op b (op b b))) (op (op b (op a b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) = (op a (op a b)) := congr (congrArg op e10738.symm) e11124.symm
  have e11140 : (op (op (op b b) b) (op b (op a b))) = (op (op (op b b) b) (op a (op a b))) := congrArg (op (op (op b b) b)) (e5777.trans e11125)
  have e6764 : (op b (op b b)) = (op (op (op (op b b) b) (op b (op a a))) (op (op b (op b b)) (op (op b (op a a)) (op (op b (op a a)) (op b (op a a)))))) := h (op b (op b b)) (op (op b b) b) (op b (op a a))
  have e5293 : (op b (op a a)) = (op (op (op (op b b) a) (op b (op b b))) (op (op b (op a a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op a a)) (op (op b b) a) (op b (op b b))
  have e5315 : (op b (op a a)) = (op (op (op (op b b) b) (op b (op b b))) (op (op b (op a a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op a a)) (op (op b b) b) (op b (op b b))
  have e11188 : (op a a) = (op (op b (op a a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op b (op a (op a a))) _ _ ((congrArg (fun t => op t (op a a)) e484.symm).trans (e5315.trans (congrArg (fun t => op t (op (op b (op a a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10648.symm.trans e484))))
  have e11189 : (op (op (op (op b b) a) (op b (op b b))) (op (op b (op a a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) = (op a (op a a)) := congr (congrArg op e10738.symm) e11188.symm
  have e11203 : (op (op (op b b) b) (op b (op a a))) = (op (op (op b b) b) (op a (op a a))) := congrArg (op (op (op b b) b)) (e5293.trans e11189)
  have e10653 : (op (op a b) (op (op (op b b) b) (op b (op b b)))) = (op (op a b) b) := congrArg (op (op a b)) e10648.symm
  have e10165 : (op (op b b) b) = (op (op a b) (op (op (op b b) b) (op b (op b b)))) := h (op (op b b) b) a b
  have e10692 : (op (op (op a b) b) (op a (op a a))) = (op (op (op b b) b) (op a (op a a))) := congrArg (fun t => op t (op a (op a a))) (e10653.symm.trans e10165.symm)
  have e6745 : (op b (op b b)) = (op (op (op (op b b) a) (op b (op b b))) (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op b b)) (op (op b b) a) (op b (op b b))
  have e6767 : (op b (op b b)) = (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op b b)) (op (op b b) b) (op b (op b b))
  have e10984 : (op b b) = (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op b (op a (op a a))) _ _ ((congrArg (fun t => op t (op b b)) e484.symm).trans (e6767.trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10648.symm.trans e484))))
  have e10985 : (op (op (op (op b b) a) (op b (op b b))) (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) = (op a (op b b)) := congr (congrArg op e10738.symm) e10984.symm
  have e11230 : (op (op b (op a a)) (op b (op a a))) = (op (op a (op a a)) (op a (op a a))) := congr (congrArg op (e5293.trans e11189)) (e5293.trans e11189)
  have e11231 : (op (op b (op a a)) (op (op b (op a a)) (op b (op a a)))) = (op (op a (op a a)) (op (op a (op a a)) (op a (op a a)))) := congr (congrArg op (e5293.trans e11189)) e11230
  have e11236 : (op (op b (op b b)) (op (op b (op a a)) (op (op b (op a a)) (op b (op a a))))) = (op (op a (op b b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) := congr (congrArg op (e6745.trans e10985)) e11231
  have e10997 : (op (op b (op b b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) = (op (op a (op b b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) := congrArg (fun t => op t (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) (e6745.trans e10985)
  have e0 : a = (op (op a a) (op a (op a (op a a)))) := h a a a
  have e1936 : (op b a) = (op (op a a) (op (op b a) (op a (op a a)))) := h (op b a) a a
  have e8734 : (op (op b a) a) = (op (op b a) (op (op (op b a) a) (op a (op a a)))) := h (op (op b a) a) b a
  have e10904 : a = (op (op (op b a) a) (op a (op a a))) := hinjL (op a a) (op (op b a) (op a (op a a))) _ _ ((congrArg (fun t => op t a) e1936.symm).trans (e8734.trans (congrArg (fun t => op t (op (op (op b a) a) (op a (op a a)))) e1936)))
  have e10908 : (op (op a a) (op (op (op b a) a) (op a (op a a)))) = (op (op a a) a) := congrArg (op (op a a)) e10904.symm
  have e8712 : (op (op b a) a) = (op (op a a) (op (op (op b a) a) (op a (op a a)))) := h (op (op b a) a) a a
  have e10941 : (op (op (op a a) a) (op a (op a a))) = (op (op (op b a) a) (op a (op a a))) := congrArg (fun t => op t (op a (op a a))) (e10908.symm.trans e8712.symm)
  have e6606 : (op b (op b b)) = (op (op (op (op a a) a) (op a (op a a))) (op (op b (op b b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a)))))) := h (op b (op b b)) (op (op a a) a) (op a (op a a))
  have e11055 : (op (op b (op b b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) = (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op a (op a (op a a))) _ _ ((congrArg (fun t => op t (op (op b (op b b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a)))))) ((e0.symm.trans e10904).trans e10941.symm)).trans ((e6606.symm.trans e6745).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10738.symm.trans e0))))
  have e2873 : (op b b) = (op (op (op (op b b) a) (op b (op b b))) (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b b) (op (op b b) a) (op b (op b b))
  have e2895 : (op b b) = (op (op (op (op b b) b) (op b (op b b))) (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b b) (op (op b b) b) (op b (op b b))
  have e11248 : b = (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op b (op a (op a a))) _ _ ((congrArg (fun t => op t b) e484.symm).trans (e2895.trans (congrArg (fun t => op t (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10648.symm.trans e484))))
  have e11249 : (op (op (op (op b b) a) (op b (op b b))) (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) = (op a b) := congr (congrArg op e10738.symm) e11248.symm
  have e5638 : (op b (op a b)) = (op (op (op (op a a) a) (op a (op a a))) (op (op b (op a b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a)))))) := h (op b (op a b)) (op (op a a) a) (op a (op a a))
  have e11187 : (op (op b (op a b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) = (op (op b (op a b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op a (op a (op a a))) _ _ ((congrArg (fun t => op t (op (op b (op a b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a)))))) ((e0.symm.trans e10904).trans e10941.symm)).trans ((e5638.symm.trans e5777).trans (congrArg (fun t => op t (op (op b (op a b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10738.symm.trans e0))))
  have e11135 : (op (op b (op a b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) = (op (op a (op a b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) := congrArg (fun t => op t (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) (e5777.trans e11125)
  have e11250 : (op (op (op (op b b) b) (op b (op a a))) (op (op b (op b b)) (op (op b (op a a)) (op (op b (op a a)) (op b (op a a)))))) = (op (op (op (op a b) b) (op a (op a a))) (op (op a (op a b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a)))))) := congr (congrArg op (e11203.trans e10692.symm)) ((((((((e11236.trans e10997.symm).trans e11055).trans e10984.symm).trans e2873).trans e11249).trans e11124).trans e11187.symm).trans e11135)
  have e3768 : (op a (op a b)) = (op (op (op (op a b) b) (op a (op a a))) (op (op a (op a b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a)))))) := h (op a (op a b)) (op (op a b) b) (op a (op a a))
  have e11261 : (op (op (op b b) b) (op b (op b b))) = (op (op (op b b) b) (op a (op a b))) := congrArg (op (op (op b b) b)) ((e6764.trans e11250).trans e3768.symm)
  have e6261 : (op b (op b a)) = (op (op (op (op b b) a) (op b (op b b))) (op (op b (op b a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op b a)) (op (op b b) a) (op b (op b b))
  have e11057 : (op (op (op (op b b) a) (op b (op b b))) (op (op b (op b a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) = (op a (op b a)) := congr (congrArg op e10738.symm) e11056.symm
  have e11169 : (op (op b (op a b)) (op b (op a b))) = (op (op a (op a b)) (op a (op a b))) := congr (congrArg op (e5777.trans e11125)) (e5777.trans e11125)
  have e11170 : (op (op b (op a b)) (op (op b (op a b)) (op b (op a b)))) = (op (op a (op a b)) (op (op a (op a b)) (op a (op a b)))) := congr (congrArg op (e5777.trans e11125)) e11169
  have e11176 : (op (op b (op b a)) (op (op b (op a b)) (op (op b (op a b)) (op b (op a b))))) = (op (op a (op b a)) (op (op a (op a b)) (op (op a (op a b)) (op a (op a b))))) := congr (congrArg op (e6261.trans e11057)) e11170
  have e11035 : (op (op b (op b b)) (op b (op b b))) = (op (op a (op b b)) (op a (op b b))) := congr (congrArg op (e6745.trans e10985)) (e6745.trans e10985)
  have e11013 : (op (op b (op b b)) (op a (op b b))) = (op (op a (op b b)) (op a (op b b))) := congrArg (fun t => op t (op a (op b b))) (e6745.trans e10985)
  have e11272 : (op (op b (op b b)) (op a (op b b))) = (op (op a (op a b)) (op a (op a b))) := congr (congrArg op ((e6764.trans e11250).trans e3768.symm)) ((((e10985.symm.trans e6745.symm).trans e6764).trans e11250).trans e3768.symm)
  have e11273 : (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))) = (op (op a (op a b)) (op (op a (op a b)) (op a (op a b)))) := congr (congrArg op ((e6764.trans e11250).trans e3768.symm)) ((e11035.trans e11013.symm).trans e11272)
  have e11279 : (op (op b (op b a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) = (op (op a (op b a)) (op (op a (op a b)) (op (op a (op a b)) (op a (op a b))))) := congr (congrArg op (e6261.trans e11057)) e11273
  have e2389 : (op b a) = (op (op (op (op b b) a) (op b (op b b))) (op (op b a) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b a) (op (op b b) a) (op b (op b b))
  have e11349 : (op (op (op (op b b) a) (op b (op b b))) (op (op b a) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) = (op a a) := congr (congrArg op e10738.symm) e11348.symm
  have e11350 : (op (op (op (op b b) b) (op b (op a b))) (op (op b (op b a)) (op (op b (op a b)) (op (op b (op a b)) (op b (op a b)))))) = (op b (op a a)) := congr (congrArg op ((e11140.trans e11261.symm).trans e10648.symm)) ((((e11176.trans e11279.symm).trans e11056.symm).trans e2389).trans e11349)
  have e10649 : (op (op (op b b) b) (op (op (op b b) b) (op b (op b b)))) = (op (op (op b b) b) b) := congrArg (op (op (op b b) b)) e10648.symm
  have e10275 : (op (op b b) b) = (op (op (op b b) b) (op (op (op b b) b) (op b (op b b)))) := h (op (op b b) b) (op b b) b
  have e10739 : (op (op (op (op b b) b) b) (op (op (op b b) a) (op b (op b b)))) = (op (op (op b b) b) a) := congr (congrArg op (e10649.symm.trans e10275.symm)) e10738.symm
  have e10143 : (op (op b b) a) = (op (op (op (op b b) b) b) (op (op (op b b) a) (op b (op b b)))) := h (op (op b b) a) (op (op b b) b) b
  have e9218 : (op (op b a) b) = (op (op b a) (op (op (op b a) b) (op a (op a a)))) := h (op (op b a) b) b a
  have e10824 : b = (op (op (op b a) b) (op a (op a a))) := hinjL (op a a) (op (op b a) (op a (op a a))) _ _ ((congrArg (fun t => op t b) e1936.symm).trans (e9218.trans (congrArg (fun t => op t (op (op (op b a) b) (op a (op a a)))) e1936)))
  have e10825 : (op (op (op (op b b) b) a) (op (op (op b a) b) (op a (op a a)))) = (op (op (op b b) a) b) := congr (congrArg op (e10739.symm.trans e10143.symm)) e10824.symm
  have e9658 : (op (op b a) b) = (op (op (op (op b b) b) a) (op (op (op b a) b) (op a (op a a)))) := h (op (op b a) b) (op (op b b) b) a
  have e9196 : (op (op b a) b) = (op (op a a) (op (op (op b a) b) (op a (op a a)))) := h (op (op b a) b) a a
  have e10828 : (op (op a a) (op (op (op b a) b) (op a (op a a)))) = (op (op a a) b) := congrArg (op (op a a)) e10824.symm
  have e10863 : (op (op (op a a) b) (op a (op a a))) = (op (op (op b a) b) (op a (op a a))) := congrArg (fun t => op t (op a (op a a))) (e10828.symm.trans e9196.symm)
  have e925 : b = (op (op (op (op b b) a) b) (op b (op b (op b b)))) := h b (op (op b b) a) b
  have e11504 : (op a (op a a)) = (op b (op b (op b b))) := hinjL (op a a) b _ _ ((congrArg (fun t => op t (op a (op a a))) (Eq.refl (op (op a a) b))).trans (((e10863.trans e10824.symm).trans e925).trans (congrArg (fun t => op t (op b (op b (op b b)))) (((e10825.symm.trans e9658.symm).trans e9196).trans e10828))))
  have e8228 : (op (op a b) b) = (op (op a a) (op (op (op a b) b) (op a (op a a)))) := h (op (op a b) b) a a
  have e10685 : (op (op (op a b) b) (op b (op b b))) = (op (op (op b b) b) (op b (op b b))) := congrArg (fun t => op t (op b (op b b))) (e10653.symm.trans e10165.symm)
  have e947 : b = (op (op (op (op b b) b) b) (op b (op b (op b b)))) := h b (op (op b b) b) b
  have e11433 : (op b (op b b)) = (op b (op b (op b b))) := hinjL (op a a) (op (op (op a b) b) (op a (op a a))) _ _ ((congrArg (fun t => op t (op b (op b b))) e8228.symm).trans (((e10685.trans e10648.symm).trans e947).trans (congrArg (fun t => op t (op b (op b (op b b)))) ((((e10649.symm.trans e10275.symm).trans e10165).trans e10653).trans e8228))))
  have e11508 : (op (op b (op b a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) = (op (op a (op a b)) (op (op a (op a b)) (op (op a (op a b)) (op a (op a b))))) := congr (congrArg op ((((((((e6281.trans e11350).trans e5293).trans e11189).trans e11504).trans e11433.symm).trans e6764).trans e11250).trans e3768.symm)) e11273
  have e11278 : (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) = (op (op a (op a b)) (op (op a (op a b)) (op (op a (op a b)) (op a (op a b))))) := congr (congrArg op ((e6764.trans e11250).trans e3768.symm)) e11273
  have e11536 : (op (op b a) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) = (op (op a b) (op (op a (op a b)) (op (op a (op a b)) (op a (op a b))))) := congr (congrArg op (((((e11056.trans e11508).trans e11278.symm).trans e10984.symm).trans e2873).trans e11249)) e11273
  have e11281 : (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) = (op (op a b) (op (op a (op a b)) (op (op a (op a b)) (op a (op a b))))) := congr (congrArg op (e2873.trans e11249)) e11273
  exact (((e11348.trans e11536).trans e11281.symm).trans e11248.symm)

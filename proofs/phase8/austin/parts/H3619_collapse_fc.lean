import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*(z*(y*(y*(x*y))))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:18:39.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 22722, "merges": 22721, "passes": 2, "seconds": 0.71}; 34 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op z (op y (op y (op x y)))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e9811 : (op (op b b) a) = (op (op b b) (op (op (op b b) b) (op (op b b) (op (op b b) (op (op (op b b) a) (op b b)))))) := h (op (op b b) a) (op b b) (op (op b b) b)
  have e11447 : a = (op (op (op b b) b) (op (op b b) (op (op b b) (op (op (op b b) a) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t a) (Eq.refl (op b b))).trans (e9811.trans (congrArg (fun t => op t (op (op (op b b) b) (op (op b b) (op (op b b) (op (op (op b b) a) (op b b)))))) (Eq.refl (op b b)))))
  have e506 : b = (op b (op a (op b (op b (op b b))))) := h b b a
  have e519 : b = (op b (op (op b (op b b)) (op b (op b (op b b))))) := h b b (op b (op b b))
  have e20336 : (op a (op b (op b (op b b)))) = (op (op b (op b b)) (op b (op b (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op a (op b (op b (op b b))))) (Eq.refl b)).trans ((e506.symm.trans e519).trans (congrArg (fun t => op t (op (op b (op b b)) (op b (op b (op b b))))) (Eq.refl b))))
  have e10275 : (op (op b b) b) = (op (op b b) (op b (op (op b b) (op (op b b) (op (op (op b b) b) (op b b)))))) := h (op (op b b) b) (op b b) b
  have e11004 : b = (op b (op (op b b) (op (op b b) (op (op (op b b) b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b b))).trans (e10275.trans (congrArg (fun t => op t (op b (op (op b b) (op (op b b) (op (op (op b b) b) (op b b)))))) (Eq.refl (op b b)))))
  have e20852 : (op a (op b (op b (op b b)))) = (op (op b b) (op (op b b) (op (op (op b b) b) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op a (op b (op b (op b b))))) (Eq.refl b)).trans ((e506.symm.trans e11004).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op (op b b) b) (op b b))))) (Eq.refl b))))
  have e20853 : (op (op b (op b b)) (op (op b (op b b)) (op b (op b (op b b))))) = (op (op b (op b b)) (op (op b b) (op (op b b) (op (op (op b b) b) (op b b))))) := congrArg (op (op b (op b b))) (e20336.symm.trans e20852)
  have e10287 : (op (op b b) b) = (op (op b b) (op (op b (op b b)) (op (op b b) (op (op b b) (op (op (op b b) b) (op b b)))))) := h (op (op b b) b) (op b b) (op b (op b b))
  have e10992 : b = (op (op b (op b b)) (op (op b b) (op (op b b) (op (op (op b b) b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b b))).trans (e10287.trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b b) (op (op b b) (op (op (op b b) b) (op b b)))))) (Eq.refl (op b b)))))
  have e20854 : (op (op (op b b) b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b (op b b)))))) = (op (op (op b b) b) b) := congrArg (op (op (op b b) b)) (e20853.trans e10992.symm)
  have e770 : b = (op (op b (op b b)) (op a (op (op b (op b b)) (op (op b (op b b)) (op b (op b (op b b))))))) := h b (op b (op b b)) a
  have e791 : b = (op (op b (op b b)) (op (op (op b b) b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b (op b b))))))) := h b (op b (op b b)) (op (op b b) b)
  have e20076 : (op a (op (op b (op b b)) (op (op b (op b b)) (op b (op b (op b b)))))) = (op (op (op b b) b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b (op b b)))))) := hinjL (op b (op b b)) _ _ ((congrArg (fun t => op t (op a (op (op b (op b b)) (op (op b (op b b)) (op b (op b (op b b))))))) (Eq.refl (op b (op b b)))).trans ((e770.symm.trans e791).trans (congrArg (fun t => op t (op (op (op b b) b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b (op b b))))))) (Eq.refl (op b (op b b))))))
  have e20840 : (op a (op (op b (op b b)) (op (op b (op b b)) (op b (op b (op b b)))))) = (op (op b b) (op (op b b) (op (op (op b b) b) (op b b)))) := hinjL (op b (op b b)) _ _ ((congrArg (fun t => op t (op a (op (op b (op b b)) (op (op b (op b b)) (op b (op b (op b b))))))) (Eq.refl (op b (op b b)))).trans ((e770.symm.trans e10992).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op (op b b) b) (op b b))))) (Eq.refl (op b (op b b))))))
  have e20855 : (op b (op (op (op b b) b) b)) = (op b (op (op b b) (op (op b b) (op (op (op b b) b) (op b b))))) := congrArg (op b) ((e20854.symm.trans e20076.symm).trans e20840)
  have e20856 : (op b (op b (op (op (op b b) b) b))) = (op b b) := congrArg (op b) (e20855.trans e11004.symm)
  have e20858 : (op (op (op b b) a) (op b (op b (op (op (op b b) b) b)))) = (op (op (op b b) a) (op b b)) := congrArg (op (op (op b b) a)) e20856
  have e10186 : (op (op b b) b) = (op b (op a (op b (op b (op (op (op b b) b) b))))) := h (op (op b b) b) b a
  have e10206 : (op (op b b) b) = (op b (op (op (op b b) a) (op b (op b (op (op (op b b) b) b))))) := h (op (op b b) b) b (op (op b b) a)
  have e11070 : (op a (op b (op b (op (op (op b b) b) b)))) = (op (op (op b b) a) (op b (op b (op (op (op b b) b) b)))) := hinjL b _ _ ((congrArg (fun t => op t (op a (op b (op b (op (op (op b b) b) b))))) (Eq.refl b)).trans ((e10186.symm.trans e10206).trans (congrArg (fun t => op t (op (op (op b b) a) (op b (op b (op (op (op b b) b) b))))) (Eq.refl b))))
  have e10207 : (op (op b b) b) = (op b (op (op (op b b) b) (op b (op b (op (op (op b b) b) b))))) := h (op (op b b) b) b (op (op b b) b)
  have e11069 : (op a (op b (op b (op (op (op b b) b) b)))) = (op (op (op b b) b) (op b (op b (op (op (op b b) b) b)))) := hinjL b _ _ ((congrArg (fun t => op t (op a (op b (op b (op (op (op b b) b) b))))) (Eq.refl b)).trans ((e10186.symm.trans e10207).trans (congrArg (fun t => op t (op (op (op b b) b) (op b (op b (op (op (op b b) b) b))))) (Eq.refl b))))
  have e20857 : (op (op (op b b) b) (op b (op b (op (op (op b b) b) b)))) = (op (op (op b b) b) (op b b)) := congrArg (op (op (op b b) b)) e20856
  have e20859 : (op (op b b) (op (op (op b b) a) (op b b))) = (op (op b b) (op (op (op b b) b) (op b b))) := congrArg (op (op b b)) (((e20858.symm.trans e11070.symm).trans e11069).trans e20857)
  have e20860 : (op (op b b) (op (op b b) (op (op (op b b) a) (op b b)))) = (op (op b b) (op (op b b) (op (op (op b b) b) (op b b)))) := congrArg (op (op b b)) e20859
  have e946 : b = (op (op (op b b) b) (op a (op (op (op b b) b) (op (op (op b b) b) (op b (op (op b b) b)))))) := h b (op (op b b) b) a
  have e10295 : (op (op b b) b) = (op (op b b) (op (op (op b b) b) (op (op b b) (op (op b b) (op (op (op b b) b) (op b b)))))) := h (op (op b b) b) (op b b) (op (op b b) b)
  have e10984 : b = (op (op (op b b) b) (op (op b b) (op (op b b) (op (op (op b b) b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b b))).trans (e10295.trans (congrArg (fun t => op t (op (op (op b b) b) (op (op b b) (op (op b b) (op (op (op b b) b) (op b b)))))) (Eq.refl (op b b)))))
  have e20832 : (op a (op (op (op b b) b) (op (op (op b b) b) (op b (op (op b b) b))))) = (op (op b b) (op (op b b) (op (op (op b b) b) (op b b)))) := hinjL (op (op b b) b) _ _ ((congrArg (fun t => op t (op a (op (op (op b b) b) (op (op (op b b) b) (op b (op (op b b) b)))))) (Eq.refl (op (op b b) b))).trans ((e946.symm.trans e10984).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op (op b b) b) (op b b))))) (Eq.refl (op (op b b) b)))))
  have e967 : b = (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op b (op (op b b) b)))))) := h b (op (op b b) b) (op (op b b) b)
  have e19908 : (op a (op (op (op b b) b) (op (op (op b b) b) (op b (op (op b b) b))))) = (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op b (op (op b b) b))))) := hinjL (op (op b b) b) _ _ ((congrArg (fun t => op t (op a (op (op (op b b) b) (op (op (op b b) b) (op b (op (op b b) b)))))) (Eq.refl (op (op b b) b))).trans ((e946.symm.trans e967).trans (congrArg (fun t => op t (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op b (op (op b b) b)))))) (Eq.refl (op (op b b) b)))))
  have e20861 : (op (op (op b b) b) (op (op b b) (op (op b b) (op (op (op b b) a) (op b b))))) = (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op b (op (op b b) b)))))) := congrArg (op (op (op b b) b)) ((e20860.trans e20832.symm).trans e19908)
  exact ((e11447.trans e20861).trans e967.symm)

import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*((x*(y*x))*(y*(z*y)))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:05:51.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 502, "merges": 496, "passes": 4, "seconds": 0.03}; 40 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op (op x (op y x)) (op y (op z y))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e7 : a = (op b (op (op a (op b a)) (op b (op b b)))) := h a b b
  have e6 : a = (op b (op (op a (op b a)) (op b (op a b)))) := h a b a
  have e394 : (op (op a (op b a)) (op b (op a b))) = (op (op a (op b a)) (op b (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a (op b a)) (op b (op a b)))) (Eq.refl b)).trans ((e6.symm.trans e7).trans (congrArg (fun t => op t (op (op a (op b a)) (op b (op b b)))) (Eq.refl b))))
  have e11 : a = (op b (op (op a (op b a)) (op b (op (op b b) b)))) := h a b (op b b)
  have e390 : (op (op a (op b a)) (op b (op a b))) = (op (op a (op b a)) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a (op b a)) (op b (op a b)))) (Eq.refl b)).trans ((e6.symm.trans e11).trans (congrArg (fun t => op t (op (op a (op b a)) (op b (op (op b b) b)))) (Eq.refl b))))
  have e180 : (op b b) = (op a (op (op (op b b) (op a (op b b))) (op a (op a a)))) := h (op b b) a a
  have e181 : (op b b) = (op a (op (op (op b b) (op a (op b b))) (op a (op b a)))) := h (op b b) a b
  have e246 : (op (op (op b b) (op a (op b b))) (op a (op a a))) = (op (op (op b b) (op a (op b b))) (op a (op b a))) := hinjL a _ _ ((congrArg (fun t => op t (op (op (op b b) (op a (op b b))) (op a (op a a)))) (Eq.refl a)).trans ((e180.symm.trans e181).trans (congrArg (fun t => op t (op (op (op b b) (op a (op b b))) (op a (op b a)))) (Eq.refl a))))
  have e429 : (op a (op a a)) = (op a (op b a)) := hinjL (op (op b b) (op a (op b b))) _ _ ((congrArg (fun t => op t (op a (op a a))) (Eq.refl (op (op b b) (op a (op b b))))).trans (e246.trans (congrArg (fun t => op t (op a (op b a))) (Eq.refl (op (op b b) (op a (op b b)))))))
  have e210 : (op b b) = (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op a (op b b))))) := h (op b b) (op b b) a
  have e211 : (op b b) = (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b (op b b))))) := h (op b b) (op b b) b
  have e220 : (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op a (op b b)))) = (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op a (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e211).trans (congrArg (fun t => op t (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b (op b b))))) (Eq.refl (op b b)))))
  have e404 : (op (op b b) (op a (op b b))) = (op (op b b) (op b (op b b))) := hinjL (op (op b b) (op (op b b) (op b b))) _ _ ((congrArg (fun t => op t (op (op b b) (op a (op b b)))) (Eq.refl (op (op b b) (op (op b b) (op b b))))).trans (e220.trans (congrArg (fun t => op t (op (op b b) (op b (op b b)))) (Eq.refl (op (op b b) (op (op b b) (op b b)))))))
  have e215 : (op b b) = (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op (op b b) (op b b))))) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op a (op b b)))) = (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op a (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (fun t => op t (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e400 : (op (op b b) (op a (op b b))) = (op (op b b) (op (op b b) (op b b))) := hinjL (op (op b b) (op (op b b) (op b b))) _ _ ((congrArg (fun t => op t (op (op b b) (op a (op b b)))) (Eq.refl (op (op b b) (op (op b b) (op b b))))).trans (e216.trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op (op b b) (op b b)))))))
  have e186 : (op b b) = (op b (op (op (op b b) (op b (op b b))) (op b (op a b)))) := h (op b b) b a
  have e241 : b = (op (op (op b b) (op b (op b b))) (op b (op a b))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e186.trans (congrArg (fun t => op t (op (op (op b b) (op b (op b b))) (op b (op a b)))) (Eq.refl b))))
  have e187 : (op b b) = (op b (op (op (op b b) (op b (op b b))) (op b (op b b)))) := h (op b b) b b
  have e240 : b = (op (op (op b b) (op b (op b b))) (op b (op b b))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e187.trans (congrArg (fun t => op t (op (op (op b b) (op b (op b b))) (op b (op b b)))) (Eq.refl b))))
  have e424 : (op b (op a b)) = (op b (op b b)) := hinjL (op (op b b) (op b (op b b))) _ _ ((congrArg (fun t => op t (op b (op a b))) (Eq.refl (op (op b b) (op b (op b b))))).trans ((e241.symm.trans e240).trans (congrArg (fun t => op t (op b (op b b))) (Eq.refl (op (op b b) (op b (op b b)))))))
  have e454 : (op a b) = (op b b) := hinjL b _ _ ((congrArg (fun t => op t (op a b)) (Eq.refl b)).trans (e424.trans (congrArg (fun t => op t (op b b)) (Eq.refl b))))
  have e430 : (op a (op b b)) = (op (op b b) (op b b)) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op b b))) (Eq.refl (op b b))).trans (e400.trans (congrArg (fun t => op t (op (op b b) (op b b))) (Eq.refl (op b b)))))
  have e434 : (op a (op b b)) = (op b (op b b)) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op b b))) (Eq.refl (op b b))).trans (e404.trans (congrArg (fun t => op t (op b (op b b))) (Eq.refl (op b b)))))
  have e455 : (op (op b b) (op (op b b) (op b b))) = (op (op a b) (op b (op a b))) := congr (congrArg op e454.symm) ((e430.symm.trans e434).trans e424.symm)
  have e198 : (op b b) = (op (op a b) (op (op (op b b) (op (op a b) (op b b))) (op (op a b) (op a (op a b))))) := h (op b b) (op a b) a
  have e199 : (op b b) = (op (op a b) (op (op (op b b) (op (op a b) (op b b))) (op (op a b) (op b (op a b))))) := h (op b b) (op a b) b
  have e230 : (op (op (op b b) (op (op a b) (op b b))) (op (op a b) (op a (op a b)))) = (op (op (op b b) (op (op a b) (op b b))) (op (op a b) (op b (op a b)))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op (op a b) (op b b))) (op (op a b) (op a (op a b))))) (Eq.refl (op a b))).trans ((e198.symm.trans e199).trans (congrArg (fun t => op t (op (op (op b b) (op (op a b) (op b b))) (op (op a b) (op b (op a b))))) (Eq.refl (op a b)))))
  have e414 : (op (op a b) (op a (op a b))) = (op (op a b) (op b (op a b))) := hinjL (op (op b b) (op (op a b) (op b b))) _ _ ((congrArg (fun t => op t (op (op a b) (op a (op a b)))) (Eq.refl (op (op b b) (op (op a b) (op b b))))).trans (e230.trans (congrArg (fun t => op t (op (op a b) (op b (op a b)))) (Eq.refl (op (op b b) (op (op a b) (op b b)))))))
  have e108 : (op a b) = (op a (op (op (op a b) (op a (op a b))) (op a (op a a)))) := h (op a b) a a
  have e308 : b = (op (op (op a b) (op a (op a b))) (op a (op a a))) := hinjL a _ _ ((congrArg (fun t => op t b) (Eq.refl a)).trans (e108.trans (congrArg (fun t => op t (op (op (op a b) (op a (op a b))) (op a (op a a)))) (Eq.refl a))))
  have e191 : (op b b) = (op b (op (op (op b b) (op b (op b b))) (op b (op (op b b) b)))) := h (op b b) b (op b b)
  have e236 : b = (op (op (op b b) (op b (op b b))) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e191.trans (congrArg (fun t => op t (op (op (op b b) (op b (op b b))) (op b (op (op b b) b)))) (Eq.refl b))))
  have e484 : (op a (op a a)) = (op b (op (op b b) b)) := hinjL (op (op a b) (op a (op a b))) _ _ ((congrArg (fun t => op t (op a (op a a))) (Eq.refl (op (op a b) (op a (op a b))))).trans ((e308.symm.trans e236).trans (congrArg (fun t => op t (op b (op (op b b) b))) (((e404.symm.trans e400).trans e455).trans e414.symm))))
  have e420 : (op b (op a b)) = (op b (op (op b b) b)) := hinjL (op (op b b) (op b (op b b))) _ _ ((congrArg (fun t => op t (op b (op a b))) (Eq.refl (op (op b b) (op b (op b b))))).trans ((e241.symm.trans e236).trans (congrArg (fun t => op t (op b (op (op b b) b))) (Eq.refl (op (op b b) (op b (op b b)))))))
  have e486 : (op (op a (op b a)) (op b (op (op b b) b))) = (op (op b (op b b)) (op b (op a b))) := congr (congrArg op (((e429.symm.trans e484).trans e420.symm).trans e424)) e420.symm
  have e42 : b = (op b (op (op b (op b b)) (op b (op a b)))) := h b b a
  have e47 : b = (op b (op (op b (op b b)) (op b (op (op b b) b)))) := h b b (op b b)
  have e360 : (op (op b (op b b)) (op b (op a b))) = (op (op b (op b b)) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op b (op b b)) (op b (op a b)))) (Eq.refl b)).trans ((e42.symm.trans e47).trans (congrArg (fun t => op t (op (op b (op b b)) (op b (op (op b b) b)))) (Eq.refl b))))
  have e487 : (op b (op (op a (op b a)) (op b (op b b)))) = (op b (op (op b (op b b)) (op b (op (op b b) b)))) := congrArg (op b) (((e394.symm.trans e390).trans e486).trans e360)
  exact ((e7.trans e487).trans e47.symm)

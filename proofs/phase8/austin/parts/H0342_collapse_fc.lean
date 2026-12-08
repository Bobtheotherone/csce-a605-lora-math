import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*(y*(z*((y*y)*(x*y))))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:04:27.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 718, "merges": 717, "passes": 5, "seconds": 0.01}; 39 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op y (op z (op (op y y) (op x y)))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e150 : (op b a) = (op b (op b (op a (op (op b b) (op (op b a) b))))) := h (op b a) b a
  have e272 : a = (op b (op a (op (op b b) (op (op b a) b)))) := hinjL b _ _ ((congrArg (fun t => op t a) (Eq.refl b)).trans (e150.trans (congrArg (fun t => op t (op b (op a (op (op b b) (op (op b a) b))))) (Eq.refl b))))
  have e6 : a = (op b (op b (op a (op (op b b) (op a b))))) := h a b a
  have e456 : (op b (op a (op (op b b) (op a b)))) = (op a (op (op b b) (op (op b a) b))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op a (op (op b b) (op a b))))) (Eq.refl b)).trans ((e6.symm.trans e272).trans (congrArg (fun t => op t (op a (op (op b b) (op (op b a) b)))) (Eq.refl b))))
  have e155 : (op b a) = (op b (op b (op (op b b) (op (op b b) (op (op b a) b))))) := h (op b a) b (op b b)
  have e267 : a = (op b (op (op b b) (op (op b b) (op (op b a) b)))) := hinjL b _ _ ((congrArg (fun t => op t a) (Eq.refl b)).trans (e155.trans (congrArg (fun t => op t (op b (op (op b b) (op (op b b) (op (op b a) b))))) (Eq.refl b))))
  have e451 : (op b (op a (op (op b b) (op a b)))) = (op (op b b) (op (op b b) (op (op b a) b))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op a (op (op b b) (op a b))))) (Eq.refl b)).trans ((e6.symm.trans e267).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op b a) b)))) (Eq.refl b))))
  have e42 : b = (op b (op b (op a (op (op b b) (op b b))))) := h b b a
  have e47 : b = (op b (op b (op (op b b) (op (op b b) (op b b))))) := h b b (op b b)
  have e360 : (op b (op a (op (op b b) (op b b)))) = (op b (op (op b b) (op (op b b) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op a (op (op b b) (op b b))))) (Eq.refl b)).trans ((e42.symm.trans e47).trans (congrArg (fun t => op t (op b (op (op b b) (op (op b b) (op b b))))) (Eq.refl b))))
  have e544 : (op a (op (op b b) (op b b))) = (op (op b b) (op (op b b) (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op a (op (op b b) (op b b)))) (Eq.refl b)).trans (e360.trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e187 : (op b b) = (op b (op b (op b (op (op b b) (op (op b b) b))))) := h (op b b) b b
  have e240 : b = (op b (op b (op (op b b) (op (op b b) b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e187.trans (congrArg (fun t => op t (op b (op b (op (op b b) (op (op b b) b))))) (Eq.refl b))))
  have e424 : (op b (op a (op (op b b) (op b b)))) = (op b (op (op b b) (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op a (op (op b b) (op b b))))) (Eq.refl b)).trans ((e42.symm.trans e240).trans (congrArg (fun t => op t (op b (op (op b b) (op (op b b) b)))) (Eq.refl b))))
  have e584 : (op a (op (op b b) (op b b))) = (op (op b b) (op (op b b) b)) := hinjL b _ _ ((congrArg (fun t => op t (op a (op (op b b) (op b b)))) (Eq.refl b)).trans (e424.trans (congrArg (fun t => op t (op (op b b) (op (op b b) b))) (Eq.refl b))))
  have e588 : (op (op b b) (op b b)) = (op (op b b) b) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op b b))) (Eq.refl (op b b))).trans ((e544.symm.trans e584).trans (congrArg (fun t => op t (op (op b b) b)) (Eq.refl (op b b)))))
  have e592 : (op b b) = b := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b b)) (Eq.refl (op b b))).trans (e588.trans (congrArg (fun t => op t b) (Eq.refl (op b b)))))
  have e151 : (op b a) = (op b (op b (op b (op (op b b) (op (op b a) b))))) := h (op b a) b b
  have e271 : a = (op b (op b (op (op b b) (op (op b a) b)))) := hinjL b _ _ ((congrArg (fun t => op t a) (Eq.refl b)).trans (e151.trans (congrArg (fun t => op t (op b (op b (op (op b b) (op (op b a) b))))) (Eq.refl b))))
  have e455 : (op b (op a (op (op b b) (op a b)))) = (op b (op (op b b) (op (op b a) b))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op a (op (op b b) (op a b))))) (Eq.refl b)).trans ((e6.symm.trans e271).trans (congrArg (fun t => op t (op b (op (op b b) (op (op b a) b)))) (Eq.refl b))))
  have e585 : (op a (op (op b b) (op a b))) = (op (op b b) (op (op b a) b)) := hinjL b _ _ ((congrArg (fun t => op t (op a (op (op b b) (op a b)))) (Eq.refl b)).trans (e455.trans (congrArg (fun t => op t (op (op b b) (op (op b a) b))) (Eq.refl b))))
  have e11 : a = (op b (op b (op (op b b) (op (op b b) (op a b))))) := h a b (op b b)
  have e390 : (op b (op a (op (op b b) (op a b)))) = (op b (op (op b b) (op (op b b) (op a b)))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op a (op (op b b) (op a b))))) (Eq.refl b)).trans ((e6.symm.trans e11).trans (congrArg (fun t => op t (op b (op (op b b) (op (op b b) (op a b))))) (Eq.refl b))))
  have e574 : (op a (op (op b b) (op a b))) = (op (op b b) (op (op b b) (op a b))) := hinjL b _ _ ((congrArg (fun t => op t (op a (op (op b b) (op a b)))) (Eq.refl b)).trans (e390.trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op a b)))) (Eq.refl b))))
  have e589 : (op (op b b) (op a b)) = (op (op b a) b) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op a b))) (Eq.refl (op b b))).trans ((e574.symm.trans e585).trans (congrArg (fun t => op t (op (op b a) b)) (Eq.refl (op b b)))))
  have e601 : (op (op b b) b) = (op b b) := congrArg (fun t => op t b) e592
  have e602 : (op (op (op b b) (op b b)) (op (op b b) (op b b))) = (op b b) := congr (congrArg op ((e588.trans e601).trans e592)) ((e588.trans e601).trans e592)
  have e605 : (op (op b a) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) = (op (op b a) b) := congrArg (op (op b a)) (e602.trans e592)
  have e210 : (op b b) = (op (op b b) (op (op b b) (op a (op (op (op b b) (op b b)) (op (op b b) (op b b)))))) := h (op b b) (op b b) a
  have e214 : (op b b) = (op (op b b) (op (op b b) (op (op b a) (op (op (op b b) (op b b)) (op (op b b) (op b b)))))) := h (op b b) (op b b) (op b a)
  have e217 : (op (op b b) (op a (op (op (op b b) (op b b)) (op (op b b) (op b b))))) = (op (op b b) (op (op b a) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op a (op (op (op b b) (op b b)) (op (op b b) (op b b)))))) (Eq.refl (op b b))).trans ((e210.symm.trans e214).trans (congrArg (fun t => op t (op (op b b) (op (op b a) (op (op (op b b) (op b b)) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e401 : (op a (op (op (op b b) (op b b)) (op (op b b) (op b b)))) = (op (op b a) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op (op (op b b) (op b b)) (op (op b b) (op b b))))) (Eq.refl (op b b))).trans (e217.trans (congrArg (fun t => op t (op (op b a) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e215 : (op b b) = (op (op b b) (op (op b b) (op (op b b) (op (op (op b b) (op b b)) (op (op b b) (op b b)))))) := h (op b b) (op b b) (op b b)
  have e216 : (op (op b b) (op a (op (op (op b b) (op b b)) (op (op b b) (op b b))))) = (op (op b b) (op (op b b) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op a (op (op (op b b) (op b b)) (op (op b b) (op b b)))))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op (op b b) (op b b)) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e400 : (op a (op (op (op b b) (op b b)) (op (op b b) (op b b)))) = (op (op b b) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op (op (op b b) (op b b)) (op (op b b) (op b b))))) (Eq.refl (op b b))).trans (e216.trans (congrArg (fun t => op t (op (op b b) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e603 : (op (op b b) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) = (op b b) := congr (congrArg op e592) (e602.trans e592)
  have e606 : (op (op b b) (op (op b b) (op a b))) = (op b b) := congr (congrArg op e592) (((((e589.trans e605.symm).trans e401.symm).trans e400).trans e603).trans e592)
  have e607 : (op (op b b) (op (op b b) (op (op b a) b))) = (op b b) := congr (congrArg op e592) (((e585.symm.trans e574).trans e606).trans e592)
  have e608 : (op b (op a (op (op b b) (op (op b a) b)))) = (op b b) := congrArg (op b) (((e456.symm.trans e451).trans e607).trans e592)
  exact ((e272.trans e608).trans e592)

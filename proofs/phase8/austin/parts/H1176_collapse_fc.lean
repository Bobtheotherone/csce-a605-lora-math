import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((y*z)*((x*y)*x))*y)*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:06:54.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 32870, "merges": 32857, "passes": 3, "seconds": 0.95}; 28 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y z) (op (op x y) x)) y) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e1474 : (op a b) = (op (op (op (op b a) (op (op (op a b) b) (op a b))) b) b) := h (op a b) b a
  have e19423 : a = (op (op (op b a) (op (op (op a b) b) (op a b))) b) := hinjR b _ _ ((congrArg (op a) (Eq.refl b)).trans (e1474.trans (congrArg (op (op (op (op b a) (op (op (op a b) b) (op a b))) b)) (Eq.refl b))))
  have e22 : a = (op (op (op (op b a) (op (op a b) a)) b) b) := h a b a
  have e29607 : (op (op (op b a) (op (op a b) a)) b) = (op (op b a) (op (op (op a b) b) (op a b))) := hinjR b _ _ ((congrArg (op (op (op (op b a) (op (op a b) a)) b)) (Eq.refl b)).trans ((e22.symm.trans e19423).trans (congrArg (op (op (op b a) (op (op (op a b) b) (op a b)))) (Eq.refl b))))
  have e23 : a = (op (op (op (op b b) (op (op a b) a)) b) b) := h a b b
  have e20810 : (op (op (op b a) (op (op a b) a)) b) = (op (op (op b b) (op (op a b) a)) b) := hinjR b _ _ ((congrArg (op (op (op (op b a) (op (op a b) a)) b)) (Eq.refl b)).trans ((e22.symm.trans e23).trans (congrArg (op (op (op (op b b) (op (op a b) a)) b)) (Eq.refl b))))
  have e30994 : (op (op b a) (op (op a b) a)) = (op (op b b) (op (op a b) a)) := hinjR b _ _ ((congrArg (op (op (op b a) (op (op a b) a))) (Eq.refl b)).trans (e20810.trans (congrArg (op (op (op b b) (op (op a b) a))) (Eq.refl b))))
  have e27 : a = (op (op (op (op b (op b b)) (op (op a b) a)) b) b) := h a b (op b b)
  have e20806 : (op (op (op b a) (op (op a b) a)) b) = (op (op (op b (op b b)) (op (op a b) a)) b) := hinjR b _ _ ((congrArg (op (op (op (op b a) (op (op a b) a)) b)) (Eq.refl b)).trans ((e22.symm.trans e27).trans (congrArg (op (op (op (op b (op b b)) (op (op a b) a)) b)) (Eq.refl b))))
  have e30990 : (op (op b a) (op (op a b) a)) = (op (op b (op b b)) (op (op a b) a)) := hinjR b _ _ ((congrArg (op (op (op b a) (op (op a b) a))) (Eq.refl b)).trans (e20806.trans (congrArg (op (op (op b (op b b)) (op (op a b) a))) (Eq.refl b))))
  have e10450 : (op (op b b) b) = (op (op (op (op (op b (op b b)) a) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) (op b (op b b))) (op b (op b b))) := h (op (op b b) b) (op b (op b b)) a
  have e10466 : (op (op b b) b) = (op (op (op (op (op b (op b b)) (op (op a b) a)) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) (op b (op b b))) (op b (op b b))) := h (op (op b b) b) (op b (op b b)) (op (op a b) a)
  have e10821 : (op (op (op (op b (op b b)) a) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) (op b (op b b))) = (op (op (op (op b (op b b)) (op (op a b) a)) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) (op b (op b b))) := hinjR (op b (op b b)) _ _ ((congrArg (op (op (op (op (op b (op b b)) a) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) (op b (op b b)))) (Eq.refl (op b (op b b)))).trans ((e10450.symm.trans e10466).trans (congrArg (op (op (op (op (op b (op b b)) (op (op a b) a)) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) (op b (op b b)))) (Eq.refl (op b (op b b))))))
  have e21005 : (op (op (op b (op b b)) a) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) = (op (op (op b (op b b)) (op (op a b) a)) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) := hinjR (op b (op b b)) _ _ ((congrArg (op (op (op (op b (op b b)) a) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)))) (Eq.refl (op b (op b b)))).trans (e10821.trans (congrArg (op (op (op (op b (op b b)) (op (op a b) a)) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)))) (Eq.refl (op b (op b b))))))
  have e31442 : (op (op b (op b b)) a) = (op (op b (op b b)) (op (op a b) a)) := hinjR (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) _ _ ((congrArg (op (op (op b (op b b)) a)) (Eq.refl (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)))).trans (e21005.trans (congrArg (op (op (op b (op b b)) (op (op a b) a))) (Eq.refl (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))))))
  have e10471 : (op (op b b) b) = (op (op (op (op (op b (op b b)) (op (op b b) b)) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) (op b (op b b))) (op b (op b b))) := h (op (op b b) b) (op b (op b b)) (op (op b b) b)
  have e10816 : (op (op (op (op b (op b b)) a) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) (op b (op b b))) = (op (op (op (op b (op b b)) (op (op b b) b)) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) (op b (op b b))) := hinjR (op b (op b b)) _ _ ((congrArg (op (op (op (op (op b (op b b)) a) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) (op b (op b b)))) (Eq.refl (op b (op b b)))).trans ((e10450.symm.trans e10471).trans (congrArg (op (op (op (op (op b (op b b)) (op (op b b) b)) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) (op b (op b b)))) (Eq.refl (op b (op b b))))))
  have e21000 : (op (op (op b (op b b)) a) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) = (op (op (op b (op b b)) (op (op b b) b)) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))) := hinjR (op b (op b b)) _ _ ((congrArg (op (op (op (op b (op b b)) a) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)))) (Eq.refl (op b (op b b)))).trans (e10816.trans (congrArg (op (op (op (op b (op b b)) (op (op b b) b)) (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)))) (Eq.refl (op b (op b b))))))
  have e31432 : (op (op b (op b b)) a) = (op (op b (op b b)) (op (op b b) b)) := hinjR (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)) _ _ ((congrArg (op (op (op b (op b b)) a)) (Eq.refl (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b)))).trans (e21000.trans (congrArg (op (op (op b (op b b)) (op (op b b) b))) (Eq.refl (op (op (op (op b b) b) (op b (op b b))) (op (op b b) b))))))
  have e506 : b = (op (op (op (op b a) (op (op b b) b)) b) b) := h b b a
  have e511 : b = (op (op (op (op b (op b b)) (op (op b b) b)) b) b) := h b b (op b b)
  have e20344 : (op (op (op b a) (op (op b b) b)) b) = (op (op (op b (op b b)) (op (op b b) b)) b) := hinjR b _ _ ((congrArg (op (op (op (op b a) (op (op b b) b)) b)) (Eq.refl b)).trans ((e506.symm.trans e511).trans (congrArg (op (op (op (op b (op b b)) (op (op b b) b)) b)) (Eq.refl b))))
  have e30528 : (op (op b a) (op (op b b) b)) = (op (op b (op b b)) (op (op b b) b)) := hinjR b _ _ ((congrArg (op (op (op b a) (op (op b b) b))) (Eq.refl b)).trans (e20344.trans (congrArg (op (op (op b (op b b)) (op (op b b) b))) (Eq.refl b))))
  have e527 : b = (op (op (op (op b (op (op b b) b)) (op (op b b) b)) b) b) := h b b (op (op b b) b)
  have e20328 : (op (op (op b a) (op (op b b) b)) b) = (op (op (op b (op (op b b) b)) (op (op b b) b)) b) := hinjR b _ _ ((congrArg (op (op (op (op b a) (op (op b b) b)) b)) (Eq.refl b)).trans ((e506.symm.trans e527).trans (congrArg (op (op (op (op b (op (op b b) b)) (op (op b b) b)) b)) (Eq.refl b))))
  have e30512 : (op (op b a) (op (op b b) b)) = (op (op b (op (op b b) b)) (op (op b b) b)) := hinjR b _ _ ((congrArg (op (op (op b a) (op (op b b) b))) (Eq.refl b)).trans (e20328.trans (congrArg (op (op (op b (op (op b b) b)) (op (op b b) b))) (Eq.refl b))))
  have e31444 : (op (op (op b b) (op (op a b) a)) b) = (op (op (op b (op (op b b) b)) (op (op b b) b)) b) := congrArg (fun t => op t b) (((((e30994.symm.trans e30990).trans e31442.symm).trans e31432).trans e30528.symm).trans e30512)
  have e31445 : (op (op (op b a) (op (op (op a b) b) (op a b))) b) = (op (op (op (op b (op (op b b) b)) (op (op b b) b)) b) b) := congrArg (fun t => op t b) ((e29607.symm.trans e20810).trans e31444)
  exact ((e19423.trans e31445).trans e527.symm)

import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*(x*(y*(y*(z*y))))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:16:50.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 538, "merges": 537, "passes": 3, "seconds": 0.03}; 126 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op x (op y (op y (op z y)))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e13 : a = (op (op a a) (op a (op (op a a) (op (op a a) (op b (op a a)))))) := h a (op a a) b
  have e12 : a = (op (op a a) (op a (op (op a a) (op (op a a) (op a (op a a)))))) := h a (op a a) a
  have e389 : (op a (op (op a a) (op (op a a) (op a (op a a))))) = (op a (op (op a a) (op (op a a) (op b (op a a))))) := hinjL (op a a) _ _ ((congrArg (fun t => op t (op a (op (op a a) (op (op a a) (op a (op a a)))))) (Eq.refl (op a a))).trans ((e12.symm.trans e13).trans (congrArg (fun t => op t (op a (op (op a a) (op (op a a) (op b (op a a)))))) (Eq.refl (op a a)))))
  have e77 : (op a a) = (op a (op (op a a) (op a (op a (op (op b b) a))))) := h (op a a) a (op b b)
  have e334 : a = (op (op a a) (op a (op a (op (op b b) a)))) := hinjL a _ _ ((congrArg (fun t => op t a) (Eq.refl a)).trans (e77.trans (congrArg (fun t => op t (op (op a a) (op a (op a (op (op b b) a))))) (Eq.refl a))))
  have e433 : (op a (op (op a a) (op (op a a) (op a (op a a))))) = (op a (op a (op (op b b) a))) := hinjL (op a a) _ _ ((congrArg (fun t => op t (op a (op (op a a) (op (op a a) (op a (op a a)))))) (Eq.refl (op a a))).trans ((e12.symm.trans e334).trans (congrArg (fun t => op t (op a (op a (op (op b b) a)))) (Eq.refl (op a a)))))
  have e180 : (op b b) = (op a (op (op b b) (op a (op a (op a a))))) := h (op b b) a a
  have e185 : (op b b) = (op a (op (op b b) (op a (op a (op (op b b) a))))) := h (op b b) a (op b b)
  have e242 : (op (op b b) (op a (op a (op a a)))) = (op (op b b) (op a (op a (op (op b b) a)))) := hinjL a _ _ ((congrArg (fun t => op t (op (op b b) (op a (op a (op a a))))) (Eq.refl a)).trans ((e180.symm.trans e185).trans (congrArg (fun t => op t (op (op b b) (op a (op a (op (op b b) a))))) (Eq.refl a))))
  have e426 : (op a (op a (op a a))) = (op a (op a (op (op b b) a))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op a (op a a)))) (Eq.refl (op b b))).trans (e242.trans (congrArg (fun t => op t (op a (op a (op (op b b) a)))) (Eq.refl (op b b)))))
  have e17 : a = (op (op a a) (op a (op (op a a) (op (op a a) (op (op b b) (op a a)))))) := h a (op a a) (op b b)
  have e385 : (op a (op (op a a) (op (op a a) (op a (op a a))))) = (op a (op (op a a) (op (op a a) (op (op b b) (op a a))))) := hinjL (op a a) _ _ ((congrArg (fun t => op t (op a (op (op a a) (op (op a a) (op a (op a a)))))) (Eq.refl (op a a))).trans ((e12.symm.trans e17).trans (congrArg (fun t => op t (op a (op (op a a) (op (op a a) (op (op b b) (op a a)))))) (Eq.refl (op a a)))))
  have e451 : (op a (op a a)) = (op (op a a) (op (op a a) (op (op b b) (op a a)))) := hinjL a _ _ ((congrArg (fun t => op t (op a (op a a))) (Eq.refl a)).trans (((e426.trans e433.symm).trans e385).trans (congrArg (fun t => op t (op (op a a) (op (op a a) (op (op b b) (op a a))))) (Eq.refl a))))
  have e192 : (op b b) = (op (op a a) (op (op b b) (op (op a a) (op (op a a) (op a (op a a)))))) := h (op b b) (op a a) a
  have e197 : (op b b) = (op (op a a) (op (op b b) (op (op a a) (op (op a a) (op (op b b) (op a a)))))) := h (op b b) (op a a) (op b b)
  have e231 : (op (op b b) (op (op a a) (op (op a a) (op a (op a a))))) = (op (op b b) (op (op a a) (op (op a a) (op (op b b) (op a a))))) := hinjL (op a a) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a a) (op (op a a) (op a (op a a)))))) (Eq.refl (op a a))).trans ((e192.symm.trans e197).trans (congrArg (fun t => op t (op (op b b) (op (op a a) (op (op a a) (op (op b b) (op a a)))))) (Eq.refl (op a a)))))
  have e415 : (op (op a a) (op (op a a) (op a (op a a)))) = (op (op a a) (op (op a a) (op (op b b) (op a a)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a a) (op (op a a) (op a (op a a))))) (Eq.refl (op b b))).trans (e231.trans (congrArg (fun t => op t (op (op a a) (op (op a a) (op (op b b) (op a a))))) (Eq.refl (op b b)))))
  have e452 : (op (op a a) (op a (op a a))) = (op (op a a) (op (op a a) (op (op a a) (op (op b b) (op a a))))) := congrArg (op (op a a)) e451
  have e453 : (op (op a a) (op (op a a) (op a (op a a)))) = (op (op a a) (op (op a a) (op (op a a) (op (op a a) (op (op b b) (op a a)))))) := congrArg (op (op a a)) e452
  have e89 : (op a a) = (op (op a a) (op (op a a) (op (op a a) (op (op a a) (op (op b b) (op a a)))))) := h (op a a) (op a a) (op b b)
  have e457 : (op a (op a (op a a))) = (op a (op a a)) := congrArg (op a) (((e451.trans e415.symm).trans e453).trans e89.symm)
  have e458 : (op (op a a) (op a (op (op a a) (op (op a a) (op b (op a a)))))) = (op (op a a) (op a a)) := congrArg (op (op a a)) (((((((e389.symm.trans e433).trans e426.symm).trans e457).trans e451).trans e415.symm).trans e453).trans e89.symm)
  have e139 : (op a b) = (op (op b b) (op (op a b) (op (op b b) (op (op b b) (op b (op b b)))))) := h (op a b) (op b b) b
  have e138 : (op a b) = (op (op b b) (op (op a b) (op (op b b) (op (op b b) (op a (op b b)))))) := h (op a b) (op b b) a
  have e282 : (op (op a b) (op (op b b) (op (op b b) (op a (op b b))))) = (op (op a b) (op (op b b) (op (op b b) (op b (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a b) (op (op b b) (op (op b b) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e138.symm.trans e139).trans (congrArg (fun t => op t (op (op a b) (op (op b b) (op (op b b) (op b (op b b)))))) (Eq.refl (op b b)))))
  have e143 : (op a b) = (op (op b b) (op (op a b) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) := h (op a b) (op b b) (op b b)
  have e278 : (op (op a b) (op (op b b) (op (op b b) (op a (op b b))))) = (op (op a b) (op (op b b) (op (op b b) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a b) (op (op b b) (op (op b b) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e138.symm.trans e143).trans (congrArg (fun t => op t (op (op a b) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e66 : b = (op (op b b) (op b (op (op b b) (op (op b b) (op a (op b b)))))) := h b (op b b) a
  have e186 : (op b b) = (op b (op (op b b) (op b (op b (op a b))))) := h (op b b) b a
  have e241 : b = (op (op b b) (op b (op b (op a b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e186.trans (congrArg (fun t => op t (op (op b b) (op b (op b (op a b))))) (Eq.refl b))))
  have e425 : (op b (op (op b b) (op (op b b) (op a (op b b))))) = (op b (op b (op a b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b (op (op b b) (op (op b b) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e66.symm.trans e241).trans (congrArg (fun t => op t (op b (op b (op a b)))) (Eq.refl (op b b)))))
  have e71 : b = (op (op b b) (op b (op (op b b) (op (op b b) (op (op b b) (op b b)))))) := h b (op b b) (op b b)
  have e340 : (op b (op (op b b) (op (op b b) (op a (op b b))))) = (op b (op (op b b) (op (op b b) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b (op (op b b) (op (op b b) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e66.symm.trans e71).trans (congrArg (fun t => op t (op b (op (op b b) (op (op b b) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e434 : (op b (op a b)) = (op (op b b) (op (op b b) (op (op b b) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op a b))) (Eq.refl b)).trans ((e425.symm.trans e340).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op b b) (op b b))))) (Eq.refl b))))
  have e435 : (op (op a b) (op b (op a b))) = (op (op a b) (op (op b b) (op (op b b) (op (op b b) (op b b))))) := congrArg (op (op a b)) e434
  have e198 : (op b b) = (op (op a b) (op (op b b) (op (op a b) (op (op a b) (op a (op a b)))))) := h (op b b) (op a b) a
  have e199 : (op b b) = (op (op a b) (op (op b b) (op (op a b) (op (op a b) (op b (op a b)))))) := h (op b b) (op a b) b
  have e230 : (op (op b b) (op (op a b) (op (op a b) (op a (op a b))))) = (op (op b b) (op (op a b) (op (op a b) (op b (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a b) (op (op a b) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e198.symm.trans e199).trans (congrArg (fun t => op t (op (op b b) (op (op a b) (op (op a b) (op b (op a b)))))) (Eq.refl (op a b)))))
  have e414 : (op (op a b) (op (op a b) (op a (op a b)))) = (op (op a b) (op (op a b) (op b (op a b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a b) (op (op a b) (op a (op a b))))) (Eq.refl (op b b))).trans (e230.trans (congrArg (fun t => op t (op (op a b) (op (op a b) (op b (op a b))))) (Eq.refl (op b b)))))
  have e450 : (op (op a b) (op a (op a b))) = (op (op a b) (op b (op a b))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op a b) (op a (op a b)))) (Eq.refl (op a b))).trans (e414.trans (congrArg (fun t => op t (op (op a b) (op b (op a b)))) (Eq.refl (op a b)))))
  have e454 : (op (op a a) (op a (op a a))) = (op (op a a) (op a a)) := congrArg (op (op a a)) (((e451.trans e415.symm).trans e453).trans e89.symm)
  have e455 : (op (op a a) (op (op a a) (op a a))) = (op (op a a) (op (op a a) (op (op a a) (op (op a a) (op (op b b) (op a a)))))) := congrArg (op (op a a)) (e454.symm.trans e452)
  have e456 : (op (op a a) (op (op a a) (op (op a a) (op a a)))) = (op (op a a) (op a a)) := congrArg (op (op a a)) (e455.trans e89.symm)
  have e194 : (op b b) = (op (op a a) (op (op b b) (op (op a a) (op (op a a) (op (op a a) (op a a)))))) := h (op b b) (op a a) (op a a)
  have e234 : (op (op b b) (op (op a a) (op (op a a) (op a (op a a))))) = (op (op b b) (op (op a a) (op (op a a) (op (op a a) (op a a))))) := hinjL (op a a) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a a) (op (op a a) (op a (op a a)))))) (Eq.refl (op a a))).trans ((e192.symm.trans e194).trans (congrArg (fun t => op t (op (op b b) (op (op a a) (op (op a a) (op (op a a) (op a a)))))) (Eq.refl (op a a)))))
  have e418 : (op (op a a) (op (op a a) (op a (op a a)))) = (op (op a a) (op (op a a) (op (op a a) (op a a)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a a) (op (op a a) (op a (op a a))))) (Eq.refl (op b b))).trans (e234.trans (congrArg (fun t => op t (op (op a a) (op (op a a) (op (op a a) (op a a))))) (Eq.refl (op b b)))))
  have e467 : (op a (op a b)) = (op (op a a) (op a b)) := congrArg (fun t => op t (op a b)) (((((e13.trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)
  have e474 : (op (op a b) a) = (op (op a b) (op a a)) := congrArg (op (op a b)) (((((e13.trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)
  have e54 : b = (op (op a b) (op b (op (op a b) (op (op a b) (op a (op a b)))))) := h b (op a b) a
  have e55 : b = (op (op a b) (op b (op (op a b) (op (op a b) (op b (op a b)))))) := h b (op a b) b
  have e354 : (op b (op (op a b) (op (op a b) (op a (op a b))))) = (op b (op (op a b) (op (op a b) (op b (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op b (op (op a b) (op (op a b) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e54.symm.trans e55).trans (congrArg (fun t => op t (op b (op (op a b) (op (op a b) (op b (op a b)))))) (Eq.refl (op a b)))))
  have e113 : (op a b) = (op a (op (op a b) (op a (op a (op (op b b) a))))) := h (op a b) a (op b b)
  have e303 : b = (op (op a b) (op a (op a (op (op b b) a)))) := hinjL a _ _ ((congrArg (fun t => op t b) (Eq.refl a)).trans (e113.trans (congrArg (fun t => op t (op (op a b) (op a (op a (op (op b b) a))))) (Eq.refl a))))
  have e432 : (op b (op (op a b) (op (op a b) (op a (op a b))))) = (op a (op a (op (op b b) a))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op b (op (op a b) (op (op a b) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e54.symm.trans e303).trans (congrArg (fun t => op t (op a (op a (op (op b b) a)))) (Eq.refl (op a b)))))
  have e479 : (op (op a b) (op b (op (op a b) (op (op a b) (op b (op a b)))))) = (op (op a b) (op a a)) := congrArg (op (op a b)) (((((((e354.symm.trans e432).trans e426.symm).trans e457).trans e451).trans e415.symm).trans e453).trans e89.symm)
  have e480 : (op a (op (op a b) a)) = (op (op a a) b) := congr (congrArg op (((((e13.trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)) ((e474.trans e479.symm).trans e55.symm)
  have e461 : (op a (op (op a b) (op a (op a (op (op b b) a))))) = (op (op a a) b) := congr (congrArg op (((((e13.trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)) e303.symm
  have e481 : (op a (op a (op (op a b) a))) = (op (op a a) (op a b)) := congr (congrArg op (((((e13.trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)) ((e480.trans e461.symm).trans e113.symm)
  have e183 : (op b b) = (op a (op (op b b) (op a (op a (op (op a b) a))))) := h (op b b) a (op a b)
  have e244 : (op (op b b) (op a (op a (op a a)))) = (op (op b b) (op a (op a (op (op a b) a)))) := hinjL a _ _ ((congrArg (fun t => op t (op (op b b) (op a (op a (op a a))))) (Eq.refl a)).trans ((e180.symm.trans e183).trans (congrArg (fun t => op t (op (op b b) (op a (op a (op (op a b) a))))) (Eq.refl a))))
  have e428 : (op a (op a (op a a))) = (op a (op a (op (op a b) a))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op a (op a a)))) (Eq.refl (op b b))).trans (e244.trans (congrArg (fun t => op t (op a (op a (op (op a b) a)))) (Eq.refl (op b b)))))
  have e482 : (op (op a b) (op a (op a b))) = (op (op a b) (op a a)) := congrArg (op (op a b)) (((((((e467.trans e481.symm).trans e428.symm).trans e457).trans e451).trans e415.symm).trans e453).trans e89.symm)
  have e493 : (op (op b b) (op (op a b) (op (op b b) (op (op b b) (op b (op b b)))))) = (op (op b b) b) := congrArg (op (op b b)) ((((((e282.symm.trans e278).trans e435.symm).trans e450.symm).trans e482).trans e479.symm).trans e55.symm)
  have e210 : (op b b) = (op (op b b) (op (op b b) (op (op b b) (op (op b b) (op a (op b b)))))) := h (op b b) (op b b) a
  have e211 : (op b b) = (op (op b b) (op (op b b) (op (op b b) (op (op b b) (op b (op b b)))))) := h (op b b) (op b b) b
  have e220 : (op (op b b) (op (op b b) (op (op b b) (op a (op b b))))) = (op (op b b) (op (op b b) (op (op b b) (op b (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b b) (op (op b b) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e210.symm.trans e211).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op b b) (op b (op b b)))))) (Eq.refl (op b b)))))
  have e404 : (op (op b b) (op (op b b) (op a (op b b)))) = (op (op b b) (op (op b b) (op b (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b b) (op a (op b b))))) (Eq.refl (op b b))).trans (e220.trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op b (op b b))))) (Eq.refl (op b b)))))
  have e440 : (op (op b b) (op a (op b b))) = (op (op b b) (op b (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op a (op b b)))) (Eq.refl (op b b))).trans (e404.trans (congrArg (fun t => op t (op (op b b) (op b (op b b)))) (Eq.refl (op b b)))))
  have e464 : (op a (op b b)) = (op (op a a) (op b b)) := congrArg (fun t => op t (op b b)) (((((e13.trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)
  have e470 : (op (op b b) a) = (op (op b b) (op a a)) := congrArg (op (op b b)) (((((e13.trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)
  have e181 : (op b b) = (op a (op (op b b) (op a (op a (op b a))))) := h (op b b) a b
  have e246 : (op (op b b) (op a (op a (op a a)))) = (op (op b b) (op a (op a (op b a)))) := hinjL a _ _ ((congrArg (fun t => op t (op (op b b) (op a (op a (op a a))))) (Eq.refl a)).trans ((e180.symm.trans e181).trans (congrArg (fun t => op t (op (op b b) (op a (op a (op b a))))) (Eq.refl a))))
  have e430 : (op a (op a (op a a))) = (op a (op a (op b a))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op a (op a a)))) (Eq.refl (op b b))).trans (e246.trans (congrArg (fun t => op t (op a (op a (op b a)))) (Eq.refl (op b b)))))
  have e495 : (op (op b b) (op a (op a (op b a)))) = (op (op b b) (op a a)) := congrArg (op (op b b)) (((((e430.symm.trans e457).trans e451).trans e415.symm).trans e453).trans e89.symm)
  have e496 : (op a (op (op b b) a)) = (op a (op (op b b) (op a (op a (op a a))))) := congrArg (op a) ((e470.trans e495.symm).trans e246.symm)
  have e497 : (op a (op a (op (op b b) a))) = (op (op a a) (op b b)) := congr (congrArg op (((((e13.trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)) (e496.trans e180.symm)
  have e498 : (op (op b b) (op a (op b b))) = (op (op b b) (op a a)) := congrArg (op (op b b)) (((((((e464.trans e497.symm).trans e426.symm).trans e457).trans e451).trans e415.symm).trans e453).trans e89.symm)
  have e189 : (op b b) = (op b (op (op b b) (op b (op b (op (op a b) b))))) := h (op b b) b (op a b)
  have e238 : b = (op (op b b) (op b (op b (op (op a b) b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e189.trans (congrArg (fun t => op t (op (op b b) (op b (op b (op (op a b) b))))) (Eq.refl b))))
  have e422 : (op b (op (op b b) (op (op b b) (op a (op b b))))) = (op b (op b (op (op a b) b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b (op (op b b) (op (op b b) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e66.symm.trans e238).trans (congrArg (fun t => op t (op b (op b (op (op a b) b)))) (Eq.refl (op b b)))))
  have e200 : (op b b) = (op (op a b) (op (op b b) (op (op a b) (op (op a b) (op (op a a) (op a b)))))) := h (op b b) (op a b) (op a a)
  have e229 : (op (op b b) (op (op a b) (op (op a b) (op a (op a b))))) = (op (op b b) (op (op a b) (op (op a b) (op (op a a) (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a b) (op (op a b) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e198.symm.trans e200).trans (congrArg (fun t => op t (op (op b b) (op (op a b) (op (op a b) (op (op a a) (op a b)))))) (Eq.refl (op a b)))))
  have e413 : (op (op a b) (op (op a b) (op a (op a b)))) = (op (op a b) (op (op a b) (op (op a a) (op a b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a b) (op (op a b) (op a (op a b))))) (Eq.refl (op b b))).trans (e229.trans (congrArg (fun t => op t (op (op a b) (op (op a b) (op (op a a) (op a b))))) (Eq.refl (op b b)))))
  have e449 : (op (op a b) (op a (op a b))) = (op (op a b) (op (op a a) (op a b))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op a b) (op a (op a b)))) (Eq.refl (op a b))).trans (e413.trans (congrArg (fun t => op t (op (op a b) (op (op a a) (op a b)))) (Eq.refl (op a b)))))
  have e483 : (op (op a b) (op (op a b) (op (op a a) (op a b)))) = (op (op a b) b) := congrArg (op (op a b)) (((e449.symm.trans e482).trans e479.symm).trans e55.symm)
  have e203 : (op b b) = (op (op a b) (op (op b b) (op (op a b) (op (op a b) (op (op b b) (op a b)))))) := h (op b b) (op a b) (op b b)
  have e226 : (op (op b b) (op (op a b) (op (op a b) (op a (op a b))))) = (op (op b b) (op (op a b) (op (op a b) (op (op b b) (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a b) (op (op a b) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e198.symm.trans e203).trans (congrArg (fun t => op t (op (op b b) (op (op a b) (op (op a b) (op (op b b) (op a b)))))) (Eq.refl (op a b)))))
  have e410 : (op (op a b) (op (op a b) (op a (op a b)))) = (op (op a b) (op (op a b) (op (op b b) (op a b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a b) (op (op a b) (op a (op a b))))) (Eq.refl (op b b))).trans (e226.trans (congrArg (fun t => op t (op (op a b) (op (op a b) (op (op b b) (op a b))))) (Eq.refl (op b b)))))
  have e484 : (op b (op (op a b) b)) = (op b (op (op a b) (op (op a b) (op (op b b) (op a b))))) := congrArg (op b) ((e483.symm.trans e413.symm).trans e410)
  have e59 : b = (op (op a b) (op b (op (op a b) (op (op a b) (op (op b b) (op a b)))))) := h b (op a b) (op b b)
  have e350 : (op b (op (op a b) (op (op a b) (op a (op a b))))) = (op b (op (op a b) (op (op a b) (op (op b b) (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op b (op (op a b) (op (op a b) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e54.symm.trans e59).trans (congrArg (fun t => op t (op b (op (op a b) (op (op a b) (op (op b b) (op a b)))))) (Eq.refl (op a b)))))
  have e485 : (op b (op b (op (op a b) b))) = (op b (op a a)) := congrArg (op b) ((((((((e484.trans e350.symm).trans e432).trans e426.symm).trans e457).trans e451).trans e415.symm).trans e453).trans e89.symm)
  have e6 : a = (op b (op a (op b (op b (op a b))))) := h a b a
  have e7 : a = (op b (op a (op b (op b (op b b))))) := h a b b
  have e394 : (op a (op b (op b (op a b)))) = (op a (op b (op b (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op a (op b (op b (op a b))))) (Eq.refl b)).trans ((e6.symm.trans e7).trans (congrArg (fun t => op t (op a (op b (op b (op b b))))) (Eq.refl b))))
  have e11 : a = (op b (op a (op b (op b (op (op b b) b))))) := h a b (op b b)
  have e390 : (op a (op b (op b (op a b)))) = (op a (op b (op b (op (op b b) b)))) := hinjL b _ _ ((congrArg (fun t => op t (op a (op b (op b (op a b))))) (Eq.refl b)).trans ((e6.symm.trans e11).trans (congrArg (fun t => op t (op a (op b (op b (op (op b b) b))))) (Eq.refl b))))
  have e468 : (op a (op b (op b (op (op b b) b)))) = (op (op a a) (op b (op b (op (op b b) b)))) := congrArg (fun t => op t (op b (op b (op (op b b) b)))) (((((e13.trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)
  have e78 : (op a a) = (op b (op (op a a) (op b (op b (op a b))))) := h (op a a) b a
  have e83 : (op a a) = (op b (op (op a a) (op b (op b (op (op b b) b))))) := h (op a a) b (op b b)
  have e329 : (op (op a a) (op b (op b (op a b)))) = (op (op a a) (op b (op b (op (op b b) b)))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a a) (op b (op b (op a b))))) (Eq.refl b)).trans ((e78.symm.trans e83).trans (congrArg (fun t => op t (op (op a a) (op b (op b (op (op b b) b))))) (Eq.refl b))))
  have e150 : (op b a) = (op b (op (op b a) (op b (op b (op a b))))) := h (op b a) b a
  have e272 : a = (op (op b a) (op b (op b (op a b)))) := hinjL b _ _ ((congrArg (fun t => op t a) (Eq.refl b)).trans (e150.trans (congrArg (fun t => op t (op (op b a) (op b (op b (op a b))))) (Eq.refl b))))
  have e459 : (op b (op (op b a) (op b (op b (op a b))))) = (op b (op a a)) := congrArg (op b) ((((((e272.symm.trans e13).trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)
  have e491 : (op (op a a) (op b (op b (op a b)))) = (op (op a a) (op b a)) := congrArg (op (op a a)) ((((e425.symm.trans e422).trans e485).trans e459.symm).trans e150.symm)
  have e472 : (op (op b a) a) = (op (op b a) (op a a)) := congrArg (op (op b a)) (((((e13.trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)
  have e473 : (op a (op (op b a) a)) = (op (op a a) (op (op b a) (op a a))) := congr (congrArg op (((((e13.trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)) e472
  have e499 : (op (op b a) (op a (op a (op b a)))) = (op (op b a) (op a a)) := congrArg (op (op b a)) (((((e430.symm.trans e457).trans e451).trans e415.symm).trans e453).trans e89.symm)
  have e500 : (op a (op (op b a) (op a (op a (op b a))))) = (op (op a a) (op (op b a) (op a a))) := congr (congrArg op (((((e13.trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)) e499
  have e145 : (op b a) = (op a (op (op b a) (op a (op a (op b a))))) := h (op b a) a b
  have e501 : (op a (op a (op (op b a) a))) = (op (op a a) (op b a)) := congr (congrArg op (((((e13.trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)) ((e473.trans e500.symm).trans e145.symm)
  have e184 : (op b b) = (op a (op (op b b) (op a (op a (op (op b a) a))))) := h (op b b) a (op b a)
  have e243 : (op (op b b) (op a (op a (op a a)))) = (op (op b b) (op a (op a (op (op b a) a)))) := hinjL a _ _ ((congrArg (fun t => op t (op (op b b) (op a (op a (op a a))))) (Eq.refl a)).trans ((e180.symm.trans e184).trans (congrArg (fun t => op t (op (op b b) (op a (op a (op (op b a) a))))) (Eq.refl a))))
  have e427 : (op a (op a (op a a))) = (op a (op a (op (op b a) a))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op a (op a a)))) (Eq.refl (op b b))).trans (e243.trans (congrArg (fun t => op t (op a (op a (op (op b a) a)))) (Eq.refl (op b b)))))
  have e502 : (op b (op a (op b (op b (op b b))))) = (op b (op a a)) := congrArg (op b) (((((((((((e394.symm.trans e390).trans e468).trans e329.symm).trans e491).trans e501.symm).trans e427.symm).trans e457).trans e451).trans e415.symm).trans e453).trans e89.symm)
  have e503 : (op (op b b) (op b (op b (op a b)))) = (op (op b b) (op a a)) := congrArg (op (op b b)) ((((((((((e425.symm.trans e422).trans e485).trans e502.symm).trans e7.symm).trans e13).trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)
  have e504 : (op (op b b) (op (op b b) (op b (op b b)))) = (op (op b b) b) := congrArg (op (op b b)) (((e440.symm.trans e498).trans e503.symm).trans e241.symm)
  have e215 : (op b b) = (op (op b b) (op (op b b) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) := h (op b b) (op b b) (op b b)
  have e216 : (op (op b b) (op (op b b) (op (op b b) (op a (op b b))))) = (op (op b b) (op (op b b) (op (op b b) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b b) (op (op b b) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e400 : (op (op b b) (op (op b b) (op a (op b b)))) = (op (op b b) (op (op b b) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b b) (op a (op b b))))) (Eq.refl (op b b))).trans (e216.trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e494 : (op b (op (op b b) b)) = (op b (op a b)) := congrArg (op b) (e493.symm.trans e139.symm)
  have e505 : (op b (op b (op (op b b) b))) = (op b (op a b)) := congrArg (op b) ((((((e494.trans e434).trans e400.symm).trans e404).trans e504).trans e493.symm).trans e139.symm)
  have e191 : (op b b) = (op b (op (op b b) (op b (op b (op (op b b) b))))) := h (op b b) b (op b b)
  have e236 : b = (op (op b b) (op b (op b (op (op b b) b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e191.trans (congrArg (fun t => op t (op (op b b) (op b (op b (op (op b b) b))))) (Eq.refl b))))
  have e420 : (op b (op (op b b) (op (op b b) (op a (op b b))))) = (op b (op b (op (op b b) b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b (op (op b b) (op (op b b) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e66.symm.trans e236).trans (congrArg (fun t => op t (op b (op b (op (op b b) b)))) (Eq.refl (op b b)))))
  have e506 : (op (op a b) (op b (op a b))) = (op (op a a) (op a a)) := congr (congrArg op (((((((((((((((((e139.trans e493).trans e504.symm).trans e404.symm).trans e400).trans e434.symm).trans e505.symm).trans e420.symm).trans e422).trans e485).trans e502.symm).trans e7.symm).trans e13).trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)) (((((((((((e505.symm.trans e420.symm).trans e422).trans e485).trans e502.symm).trans e7.symm).trans e13).trans e458).trans e456.symm).trans e418.symm).trans e453).trans e89.symm)
  exact ((((((e13.trans e458).trans e506.symm).trans e450.symm).trans e482).trans e479.symm).trans e55.symm)

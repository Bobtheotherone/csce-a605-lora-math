import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((((y*x)*y)*z)*x)*z`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:09:44.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 710, "merges": 709, "passes": 3, "seconds": 0.04}; 105 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op (op y x) y) z) x) z)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q q p0).symm⟩)
  have e33 : a = (op (op (op (op (op (op b b) a) (op b b)) (op a b)) a) (op a b)) := h a (op b b) (op a b)
  have e113 : (op a b) = (op (op (op (op (op a (op a b)) a) (op b b)) (op a b)) (op b b)) := h (op a b) a (op b b)
  have e119 : (op a b) = (op (op (op (op (op b (op a b)) b) (op b b)) (op a b)) (op b b)) := h (op a b) b (op b b)
  have e302 : (op (op (op (op a (op a b)) a) (op b b)) (op a b)) = (op (op (op (op b (op a b)) b) (op b b)) (op a b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op a (op a b)) a) (op b b)) (op a b))) (Eq.refl (op b b))).trans ((e113.symm.trans e119).trans (congrArg (op (op (op (op (op b (op a b)) b) (op b b)) (op a b))) (Eq.refl (op b b)))))
  have e486 : (op (op (op a (op a b)) a) (op b b)) = (op (op (op b (op a b)) b) (op b b)) := hinjR (op a b) _ _ ((congrArg (op (op (op (op a (op a b)) a) (op b b))) (Eq.refl (op a b))).trans (e302.trans (congrArg (op (op (op (op b (op a b)) b) (op b b))) (Eq.refl (op a b)))))
  have e143 : (op a b) = (op (op (op (op (op (op b b) (op a b)) (op b b)) (op b b)) (op a b)) (op b b)) := h (op a b) (op b b) (op b b)
  have e278 : (op (op (op (op a (op a b)) a) (op b b)) (op a b)) = (op (op (op (op (op b b) (op a b)) (op b b)) (op b b)) (op a b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op a (op a b)) a) (op b b)) (op a b))) (Eq.refl (op b b))).trans ((e113.symm.trans e143).trans (congrArg (op (op (op (op (op (op b b) (op a b)) (op b b)) (op b b)) (op a b))) (Eq.refl (op b b)))))
  have e462 : (op (op (op a (op a b)) a) (op b b)) = (op (op (op (op b b) (op a b)) (op b b)) (op b b)) := hinjR (op a b) _ _ ((congrArg (op (op (op (op a (op a b)) a) (op b b))) (Eq.refl (op a b))).trans (e278.trans (congrArg (op (op (op (op (op b b) (op a b)) (op b b)) (op b b))) (Eq.refl (op a b)))))
  have e191 : (op b b) = (op (op (op (op (op b (op b b)) b) (op b b)) (op b b)) (op b b)) := h (op b b) b (op b b)
  have e185 : (op b b) = (op (op (op (op (op a (op b b)) a) (op b b)) (op b b)) (op b b)) := h (op b b) a (op b b)
  have e240 : (op (op (op (op a (op b b)) a) (op b b)) (op b b)) = (op (op (op (op b (op b b)) b) (op b b)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op a (op b b)) a) (op b b)) (op b b))) (Eq.refl (op b b))).trans ((e185.symm.trans e191).trans (congrArg (op (op (op (op (op b (op b b)) b) (op b b)) (op b b))) (Eq.refl (op b b)))))
  have e215 : (op b b) = (op (op (op (op (op (op b b) (op b b)) (op b b)) (op b b)) (op b b)) (op b b)) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op (op a (op b b)) a) (op b b)) (op b b)) = (op (op (op (op (op b b) (op b b)) (op b b)) (op b b)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op a (op b b)) a) (op b b)) (op b b))) (Eq.refl (op b b))).trans ((e185.symm.trans e215).trans (congrArg (op (op (op (op (op (op b b) (op b b)) (op b b)) (op b b)) (op b b))) (Eq.refl (op b b)))))
  have e41 : b = (op (op (op (op (op a b) a) (op b b)) b) (op b b)) := h b a (op b b)
  have e47 : b = (op (op (op (op (op b b) b) (op b b)) b) (op b b)) := h b b (op b b)
  have e364 : (op (op (op (op a b) a) (op b b)) b) = (op (op (op (op b b) b) (op b b)) b) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op a b) a) (op b b)) b)) (Eq.refl (op b b))).trans ((e41.symm.trans e47).trans (congrArg (op (op (op (op (op b b) b) (op b b)) b)) (Eq.refl (op b b)))))
  have e548 : (op (op (op a b) a) (op b b)) = (op (op (op b b) b) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op a b) a) (op b b))) (Eq.refl b)).trans (e364.trans (congrArg (op (op (op (op b b) b) (op b b))) (Eq.refl b))))
  have e37 : b = (op (op (op (op (op a b) a) b) b) b) := h b a b
  have e67 : b = (op (op (op (op (op (op b b) b) (op b b)) b) b) b) := h b (op b b) b
  have e344 : (op (op (op (op a b) a) b) b) = (op (op (op (op (op b b) b) (op b b)) b) b) := hinjR b _ _ ((congrArg (op (op (op (op (op a b) a) b) b)) (Eq.refl b)).trans ((e37.symm.trans e67).trans (congrArg (op (op (op (op (op (op b b) b) (op b b)) b) b)) (Eq.refl b))))
  have e528 : (op (op (op a b) a) b) = (op (op (op (op b b) b) (op b b)) b) := hinjR b _ _ ((congrArg (op (op (op (op a b) a) b)) (Eq.refl b)).trans (e344.trans (congrArg (op (op (op (op (op b b) b) (op b b)) b)) (Eq.refl b))))
  have e211 : (op b b) = (op (op (op (op (op (op b b) (op b b)) (op b b)) b) (op b b)) b) := h (op b b) (op b b) b
  have e220 : b = (op (op (op (op (op b b) (op b b)) (op b b)) b) (op b b)) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e211.trans (congrArg (op (op (op (op (op (op b b) (op b b)) (op b b)) b) (op b b))) (Eq.refl b))))
  have e404 : (op (op (op (op a b) a) (op b b)) b) = (op (op (op (op b b) (op b b)) (op b b)) b) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op a b) a) (op b b)) b)) (Eq.refl (op b b))).trans ((e41.symm.trans e220).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) b)) (Eq.refl (op b b)))))
  have e585 : (op (op a b) a) = (op (op (op b b) (op b b)) (op b b)) := hinjR b _ _ ((congrArg (op (op (op a b) a)) (Eq.refl b)).trans (((e528.trans e364.symm).trans e404).trans (congrArg (op (op (op (op b b) (op b b)) (op b b))) (Eq.refl b))))
  have e586 : (op (op (op a b) a) (op b b)) = (op (op (op (op b b) (op b b)) (op b b)) (op b b)) := congrArg (fun t => op t (op b b)) e585
  have e587 : (op (op (op (op b b) b) (op b b)) (op b b)) = (op (op (op (op (op b b) (op b b)) (op b b)) (op b b)) (op b b)) := congrArg (fun t => op t (op b b)) (e548.symm.trans e586)
  have e71 : b = (op (op (op (op (op (op b b) b) (op b b)) (op b b)) b) (op b b)) := h b (op b b) (op b b)
  have e340 : (op (op (op (op a b) a) (op b b)) b) = (op (op (op (op (op b b) b) (op b b)) (op b b)) b) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op a b) a) (op b b)) b)) (Eq.refl (op b b))).trans ((e41.symm.trans e71).trans (congrArg (op (op (op (op (op (op b b) b) (op b b)) (op b b)) b)) (Eq.refl (op b b)))))
  have e524 : (op (op (op a b) a) (op b b)) = (op (op (op (op b b) b) (op b b)) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op a b) a) (op b b))) (Eq.refl b)).trans (e340.trans (congrArg (op (op (op (op (op b b) b) (op b b)) (op b b))) (Eq.refl b))))
  have e588 : (op (op (op (op (op b (op b b)) b) (op b b)) (op b b)) (op b b)) = (op (op (op (op (op b b) (op b b)) (op b b)) (op b b)) (op b b)) := congrArg (fun t => op t (op b b)) ((((e240.symm.trans e216).trans e587.symm).trans e524.symm).trans e586)
  have e589 : (op (op (op (op (op b (op b b)) b) (op b b)) (op b b)) (op b b)) = (op (op b b) (op b b)) := congrArg (fun t => op t (op b b)) (((e240.symm.trans e216).trans e588.symm).trans e191.symm)
  have e590 : (op (op (op b b) (op b b)) (op b b)) = (op (op b b) (op b b)) := congrArg (fun t => op t (op b b)) (e589.symm.trans e191.symm)
  have e593 : (op (op (op a b) a) b) = (op (op b b) b) := congrArg (fun t => op t b) (((e585.trans e590).trans e589.symm).trans e191.symm)
  have e594 : (op (op (op b b) b) (op b b)) = (op (op (op (op (op (op b b) b) (op b b)) (op b b)) b) (op b b)) := congrArg (fun t => op t (op b b)) (((e593.symm.trans e528).trans e364.symm).trans e340)
  have e617 : (op (op (op (op b b) (op a b)) (op b b)) (op b b)) = (op (op (op (op b b) (op a b)) (op b b)) b) := congrArg (op (op (op (op b b) (op a b)) (op b b))) ((((((e191.trans e588).trans e587.symm).trans e524.symm).trans e548).trans e594).trans e71.symm)
  have e3 : a = (op (op (op (op (op a a) a) (op a b)) a) (op a b)) := h a a (op a b)
  have e139 : (op a b) = (op (op (op (op (op (op b b) (op a b)) (op b b)) b) (op a b)) b) := h (op a b) (op b b) b
  have e282 : a = (op (op (op (op (op b b) (op a b)) (op b b)) b) (op a b)) := hinjR b _ _ ((congrArg (op a) (Eq.refl b)).trans (e139.trans (congrArg (op (op (op (op (op (op b b) (op a b)) (op b b)) b) (op a b))) (Eq.refl b))))
  have e466 : (op (op (op (op a a) a) (op a b)) a) = (op (op (op (op b b) (op a b)) (op b b)) b) := hinjR (op a b) _ _ ((congrArg (op (op (op (op (op a a) a) (op a b)) a)) (Eq.refl (op a b))).trans ((e3.symm.trans e282).trans (congrArg (op (op (op (op (op b b) (op a b)) (op b b)) b)) (Eq.refl (op a b)))))
  have e372 : (op (op (op (op a a) a) (op a b)) a) = (op (op (op (op (op b b) a) (op b b)) (op a b)) a) := hinjR (op a b) _ _ ((congrArg (op (op (op (op (op a a) a) (op a b)) a)) (Eq.refl (op a b))).trans ((e3.symm.trans e33).trans (congrArg (op (op (op (op (op (op b b) a) (op b b)) (op a b)) a)) (Eq.refl (op a b)))))
  have e618 : (op (op (op (op b (op a b)) b) (op b b)) (op a b)) = (op (op (op (op (op (op b b) a) (op b b)) (op a b)) a) (op a b)) := congrArg (fun t => op t (op a b)) ((((e486.symm.trans e462).trans e617).trans e466.symm).trans e372)
  have e9 : a = (op (op (op (op (op b a) b) (op a b)) a) (op a b)) := h a b (op a b)
  have e396 : (op (op (op (op a a) a) (op a b)) a) = (op (op (op (op b a) b) (op a b)) a) := hinjR (op a b) _ _ ((congrArg (op (op (op (op (op a a) a) (op a b)) a)) (Eq.refl (op a b))).trans ((e3.symm.trans e9).trans (congrArg (op (op (op (op (op b a) b) (op a b)) a)) (Eq.refl (op a b)))))
  have e580 : (op (op (op a a) a) (op a b)) = (op (op (op b a) b) (op a b)) := hinjR a _ _ ((congrArg (op (op (op (op a a) a) (op a b))) (Eq.refl a)).trans (e396.trans (congrArg (op (op (op (op b a) b) (op a b))) (Eq.refl a))))
  have e21 : a = (op (op (op (op (op (op a b) a) (op a b)) (op a b)) a) (op a b)) := h a (op a b) (op a b)
  have e384 : (op (op (op (op a a) a) (op a b)) a) = (op (op (op (op (op a b) a) (op a b)) (op a b)) a) := hinjR (op a b) _ _ ((congrArg (op (op (op (op (op a a) a) (op a b)) a)) (Eq.refl (op a b))).trans ((e3.symm.trans e21).trans (congrArg (op (op (op (op (op (op a b) a) (op a b)) (op a b)) a)) (Eq.refl (op a b)))))
  have e568 : (op (op (op a a) a) (op a b)) = (op (op (op (op a b) a) (op a b)) (op a b)) := hinjR a _ _ ((congrArg (op (op (op (op a a) a) (op a b))) (Eq.refl a)).trans (e384.trans (congrArg (op (op (op (op (op a b) a) (op a b)) (op a b))) (Eq.refl a))))
  have e111 : (op a b) = (op (op (op (op (op a (op a b)) a) (op a b)) (op a b)) (op a b)) := h (op a b) a (op a b)
  have e117 : (op a b) = (op (op (op (op (op b (op a b)) b) (op a b)) (op a b)) (op a b)) := h (op a b) b (op a b)
  have e304 : (op (op (op (op a (op a b)) a) (op a b)) (op a b)) = (op (op (op (op b (op a b)) b) (op a b)) (op a b)) := hinjR (op a b) _ _ ((congrArg (op (op (op (op (op a (op a b)) a) (op a b)) (op a b))) (Eq.refl (op a b))).trans ((e111.symm.trans e117).trans (congrArg (op (op (op (op (op b (op a b)) b) (op a b)) (op a b))) (Eq.refl (op a b)))))
  have e488 : (op (op (op a (op a b)) a) (op a b)) = (op (op (op b (op a b)) b) (op a b)) := hinjR (op a b) _ _ ((congrArg (op (op (op (op a (op a b)) a) (op a b))) (Eq.refl (op a b))).trans (e304.trans (congrArg (op (op (op (op b (op a b)) b) (op a b))) (Eq.refl (op a b)))))
  have e141 : (op a b) = (op (op (op (op (op (op b b) (op a b)) (op b b)) (op a b)) (op a b)) (op a b)) := h (op a b) (op b b) (op a b)
  have e280 : (op (op (op (op a (op a b)) a) (op a b)) (op a b)) = (op (op (op (op (op b b) (op a b)) (op b b)) (op a b)) (op a b)) := hinjR (op a b) _ _ ((congrArg (op (op (op (op (op a (op a b)) a) (op a b)) (op a b))) (Eq.refl (op a b))).trans ((e111.symm.trans e141).trans (congrArg (op (op (op (op (op (op b b) (op a b)) (op b b)) (op a b)) (op a b))) (Eq.refl (op a b)))))
  have e464 : (op (op (op a (op a b)) a) (op a b)) = (op (op (op (op b b) (op a b)) (op b b)) (op a b)) := hinjR (op a b) _ _ ((congrArg (op (op (op (op a (op a b)) a) (op a b))) (Eq.refl (op a b))).trans (e280.trans (congrArg (op (op (op (op (op b b) (op a b)) (op b b)) (op a b))) (Eq.refl (op a b)))))
  have e205 : (op b b) = (op (op (op (op (op (op b a) (op b b)) (op b a)) b) (op b b)) b) := h (op b b) (op b a) b
  have e226 : b = (op (op (op (op (op b a) (op b b)) (op b a)) b) (op b b)) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e205.trans (congrArg (op (op (op (op (op (op b a) (op b b)) (op b a)) b) (op b b))) (Eq.refl b))))
  have e410 : (op (op (op (op a b) a) (op b b)) b) = (op (op (op (op b a) (op b b)) (op b a)) b) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op a b) a) (op b b)) b)) (Eq.refl (op b b))).trans ((e41.symm.trans e226).trans (congrArg (op (op (op (op (op b a) (op b b)) (op b a)) b)) (Eq.refl (op b b)))))
  have e144 : (op b a) = (op (op (op (op (op a (op b a)) a) a) (op b a)) a) := h (op b a) a a
  have e277 : b = (op (op (op (op a (op b a)) a) a) (op b a)) := hinjR a _ _ ((congrArg (op b) (Eq.refl a)).trans (e144.trans (congrArg (op (op (op (op (op a (op b a)) a) a) (op b a))) (Eq.refl a))))
  have e595 : (op (op (op (op (op a (op b a)) a) a) (op b a)) a) = (op (op b b) a) := congrArg (fun t => op t a) (((((((e277.symm.trans e71).trans e594.symm).trans e548.symm).trans e524).trans e587).trans e588.symm).trans e191.symm)
  have e596 : (op (op (op b b) a) (op b b)) = (op (op b a) (op b b)) := congrArg (fun t => op t (op b b)) (e595.symm.trans e144.symm)
  have e599 : (op (op (op (op b b) a) (op b b)) (op b a)) = (op (op (op b a) (op b b)) (op b a)) := congrArg (fun t => op t (op b a)) e596
  have e4 : a = (op (op (op (op (op a a) a) (op b a)) a) (op b a)) := h a a (op b a)
  have e34 : a = (op (op (op (op (op (op b b) a) (op b b)) (op b a)) a) (op b a)) := h a (op b b) (op b a)
  have e371 : (op (op (op (op a a) a) (op b a)) a) = (op (op (op (op (op b b) a) (op b b)) (op b a)) a) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op a a) a) (op b a)) a)) (Eq.refl (op b a))).trans ((e4.symm.trans e34).trans (congrArg (op (op (op (op (op (op b b) a) (op b b)) (op b a)) a)) (Eq.refl (op b a)))))
  have e555 : (op (op (op a a) a) (op b a)) = (op (op (op (op b b) a) (op b b)) (op b a)) := hinjR a _ _ ((congrArg (op (op (op (op a a) a) (op b a))) (Eq.refl a)).trans (e371.trans (congrArg (op (op (op (op (op b b) a) (op b b)) (op b a))) (Eq.refl a))))
  have e10 : a = (op (op (op (op (op b a) b) (op b a)) a) (op b a)) := h a b (op b a)
  have e395 : (op (op (op (op a a) a) (op b a)) a) = (op (op (op (op b a) b) (op b a)) a) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op a a) a) (op b a)) a)) (Eq.refl (op b a))).trans ((e4.symm.trans e10).trans (congrArg (op (op (op (op (op b a) b) (op b a)) a)) (Eq.refl (op b a)))))
  have e579 : (op (op (op a a) a) (op b a)) = (op (op (op b a) b) (op b a)) := hinjR a _ _ ((congrArg (op (op (op (op a a) a) (op b a))) (Eq.refl a)).trans (e395.trans (congrArg (op (op (op (op b a) b) (op b a))) (Eq.refl a))))
  have e614 : (op (op (op (op b a) (op b b)) (op b a)) b) = (op (op (op (op b a) b) (op b a)) (op b b)) := congr (congrArg op ((e599.symm.trans e555.symm).trans e579)) ((((((e71.trans e594.symm).trans e548.symm).trans e524).trans e587).trans e588.symm).trans e191.symm)
  have e65 : b = (op (op (op (op (op (op b a) b) (op b a)) (op b b)) b) (op b b)) := h b (op b a) (op b b)
  have e346 : (op (op (op (op a b) a) (op b b)) b) = (op (op (op (op (op b a) b) (op b a)) (op b b)) b) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op a b) a) (op b b)) b)) (Eq.refl (op b b))).trans ((e41.symm.trans e65).trans (congrArg (op (op (op (op (op (op b a) b) (op b a)) (op b b)) b)) (Eq.refl (op b b)))))
  have e530 : (op (op (op a b) a) (op b b)) = (op (op (op (op b a) b) (op b a)) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op a b) a) (op b b))) (Eq.refl b)).trans (e346.trans (congrArg (op (op (op (op (op b a) b) (op b a)) (op b b))) (Eq.refl b))))
  have e615 : (op (op (op b b) b) (op a b)) = (op (op b b) (op a b)) := congrArg (fun t => op t (op a b)) (((((((((e593.symm.trans e528).trans e364.symm).trans e410).trans e614).trans e530.symm).trans e524).trans e587).trans e588.symm).trans e191.symm)
  have e39 : b = (op (op (op (op (op a b) a) (op a b)) b) (op a b)) := h b a (op a b)
  have e45 : b = (op (op (op (op (op b b) b) (op a b)) b) (op a b)) := h b b (op a b)
  have e366 : (op (op (op (op a b) a) (op a b)) b) = (op (op (op (op b b) b) (op a b)) b) := hinjR (op a b) _ _ ((congrArg (op (op (op (op (op a b) a) (op a b)) b)) (Eq.refl (op a b))).trans ((e39.symm.trans e45).trans (congrArg (op (op (op (op (op b b) b) (op a b)) b)) (Eq.refl (op a b)))))
  have e550 : (op (op (op a b) a) (op a b)) = (op (op (op b b) b) (op a b)) := hinjR b _ _ ((congrArg (op (op (op (op a b) a) (op a b))) (Eq.refl b)).trans (e366.trans (congrArg (op (op (op (op b b) b) (op a b))) (Eq.refl b))))
  have e616 : (op (op (op b b) (op a b)) (op b b)) = (op (op (op (op a b) a) (op a b)) (op b b)) := congrArg (fun t => op t (op b b)) (e615.symm.trans e550.symm)
  have e5 : a = (op (op (op (op (op a a) a) (op b b)) a) (op b b)) := h a a (op b b)
  have e23 : a = (op (op (op (op (op (op a b) a) (op a b)) (op b b)) a) (op b b)) := h a (op a b) (op b b)
  have e382 : (op (op (op (op a a) a) (op b b)) a) = (op (op (op (op (op a b) a) (op a b)) (op b b)) a) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op a a) a) (op b b)) a)) (Eq.refl (op b b))).trans ((e5.symm.trans e23).trans (congrArg (op (op (op (op (op (op a b) a) (op a b)) (op b b)) a)) (Eq.refl (op b b)))))
  have e566 : (op (op (op a a) a) (op b b)) = (op (op (op (op a b) a) (op a b)) (op b b)) := hinjR a _ _ ((congrArg (op (op (op (op a a) a) (op b b))) (Eq.refl a)).trans (e382.trans (congrArg (op (op (op (op (op a b) a) (op a b)) (op b b))) (Eq.refl a))))
  have e35 : a = (op (op (op (op (op (op b b) a) (op b b)) (op b b)) a) (op b b)) := h a (op b b) (op b b)
  have e370 : (op (op (op (op a a) a) (op b b)) a) = (op (op (op (op (op b b) a) (op b b)) (op b b)) a) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op a a) a) (op b b)) a)) (Eq.refl (op b b))).trans ((e5.symm.trans e35).trans (congrArg (op (op (op (op (op (op b b) a) (op b b)) (op b b)) a)) (Eq.refl (op b b)))))
  have e554 : (op (op (op a a) a) (op b b)) = (op (op (op (op b b) a) (op b b)) (op b b)) := hinjR a _ _ ((congrArg (op (op (op (op a a) a) (op b b))) (Eq.refl a)).trans (e370.trans (congrArg (op (op (op (op (op b b) a) (op b b)) (op b b))) (Eq.refl a))))
  have e597 : (op (op (op (op b b) a) (op b b)) (op b b)) = (op (op (op (op b b) a) (op b b)) b) := congrArg (op (op (op (op b b) a) (op b b))) ((((((e191.trans e588).trans e587.symm).trans e524.symm).trans e548).trans e594).trans e71.symm)
  have e1 : a = (op (op (op (op (op a a) a) b) a) b) := h a a b
  have e31 : a = (op (op (op (op (op (op b b) a) (op b b)) b) a) b) := h a (op b b) b
  have e374 : (op (op (op (op a a) a) b) a) = (op (op (op (op (op b b) a) (op b b)) b) a) := hinjR b _ _ ((congrArg (op (op (op (op (op a a) a) b) a)) (Eq.refl b)).trans ((e1.symm.trans e31).trans (congrArg (op (op (op (op (op (op b b) a) (op b b)) b) a)) (Eq.refl b))))
  have e558 : (op (op (op a a) a) b) = (op (op (op (op b b) a) (op b b)) b) := hinjR a _ _ ((congrArg (op (op (op (op a a) a) b)) (Eq.refl a)).trans (e374.trans (congrArg (op (op (op (op (op b b) a) (op b b)) b)) (Eq.refl a))))
  have e19 : a = (op (op (op (op (op (op a b) a) (op a b)) b) a) b) := h a (op a b) b
  have e386 : (op (op (op (op a a) a) b) a) = (op (op (op (op (op a b) a) (op a b)) b) a) := hinjR b _ _ ((congrArg (op (op (op (op (op a a) a) b) a)) (Eq.refl b)).trans ((e1.symm.trans e19).trans (congrArg (op (op (op (op (op (op a b) a) (op a b)) b) a)) (Eq.refl b))))
  have e570 : (op (op (op a a) a) b) = (op (op (op (op a b) a) (op a b)) b) := hinjR a _ _ ((congrArg (op (op (op (op a a) a) b)) (Eq.refl a)).trans (e386.trans (congrArg (op (op (op (op (op a b) a) (op a b)) b)) (Eq.refl a))))
  have e69 : b = (op (op (op (op (op (op b b) b) (op b b)) (op a b)) b) (op a b)) := h b (op b b) (op a b)
  have e342 : (op (op (op (op a b) a) (op a b)) b) = (op (op (op (op (op b b) b) (op b b)) (op a b)) b) := hinjR (op a b) _ _ ((congrArg (op (op (op (op (op a b) a) (op a b)) b)) (Eq.refl (op a b))).trans ((e39.symm.trans e69).trans (congrArg (op (op (op (op (op (op b b) b) (op b b)) (op a b)) b)) (Eq.refl (op a b)))))
  have e620 : (op (op (op (op b b) (op a b)) (op b b)) (op a b)) = (op (op (op (op (op (op b b) b) (op b b)) (op a b)) b) (op a b)) := congrArg (fun t => op t (op a b)) ((((((e616.trans e566.symm).trans e554).trans e597).trans e558.symm).trans e570).trans e342)
  have e621 : (op (op (op (op b (op a b)) b) (op a b)) (op a b)) = (op (op b b) (op a b)) := congrArg (fun t => op t (op a b)) ((((((((((e488.symm.trans e464).trans e620).trans e69.symm).trans e71).trans e594.symm).trans e548.symm).trans e524).trans e587).trans e588.symm).trans e191.symm)
  have e622 : (op (op (op (op (op b (op a b)) b) (op a b)) (op a b)) (op a b)) = (op (op (op (op a b) a) (op a b)) (op a b)) := congrArg (fun t => op t (op a b)) ((e621.trans e615.symm).trans e550.symm)
  have e623 : (op (op (op (op b a) b) (op a b)) a) = (op (op a b) a) := congrArg (fun t => op t a) (((e580.symm.trans e568).trans e622.symm).trans e117.symm)
  have e624 : (op (op (op (op b (op a b)) b) (op b b)) (op a b)) = (op (op b b) (op a b)) := congrArg (fun t => op t (op a b)) (((((((((e486.symm.trans e462).trans e617).trans e466.symm).trans e396).trans e623).trans e585).trans e590).trans e589.symm).trans e191.symm)
  have e625 : (op (op (op (op (op b (op a b)) b) (op a b)) (op a b)) (op a b)) = (op a (op a b)) := congrArg (fun t => op t (op a b)) (((e621.trans e624.symm).trans e618).trans e33.symm)
  have e626 : (op (op a (op a b)) a) = (op (op a b) a) := congrArg (fun t => op t a) (e625.symm.trans e117.symm)
  have e628 : (op (op (op a (op a b)) a) (op a b)) = (op (op b b) (op a b)) := congrArg (fun t => op t (op a b)) ((((e626.trans e585).trans e590).trans e589.symm).trans e191.symm)
  exact ((((((e33.trans e618.symm).trans e624).trans e628.symm).trans e464).trans e620).trans e69.symm)

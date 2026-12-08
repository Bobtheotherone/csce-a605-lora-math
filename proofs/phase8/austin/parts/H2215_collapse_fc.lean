import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((y*y)*z)*((y*x)*y))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:13:19.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 522, "merges": 521, "passes": 2, "seconds": 0.01}; 64 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y y) z) (op (op y x) y)) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e31 : a = (op (op (op (op (op b b) (op b b)) b) (op (op (op b b) a) (op b b))) (op b b)) := h a (op b b) b
  have e30 : a = (op (op (op (op (op b b) (op b b)) a) (op (op (op b b) a) (op b b))) (op b b)) := h a (op b b) a
  have e374 : (op (op (op (op b b) (op b b)) a) (op (op (op b b) a) (op b b))) = (op (op (op (op b b) (op b b)) b) (op (op (op b b) a) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op (op b b) a) (op b b)))) (Eq.refl (op b b))).trans ((e30.symm.trans e31).trans (congrArg (op (op (op (op (op b b) (op b b)) b) (op (op (op b b) a) (op b b)))) (Eq.refl (op b b)))))
  have e35 : a = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) a) (op b b))) (op b b)) := h a (op b b) (op b b)
  have e370 : (op (op (op (op b b) (op b b)) a) (op (op (op b b) a) (op b b))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) a) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op (op b b) a) (op b b)))) (Eq.refl (op b b))).trans ((e30.symm.trans e35).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) a) (op b b)))) (Eq.refl (op b b)))))
  have e186 : (op b b) = (op (op (op (op b b) a) (op (op b (op b b)) b)) b) := h (op b b) b a
  have e241 : b = (op (op (op b b) a) (op (op b (op b b)) b)) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e186.trans (congrArg (op (op (op (op b b) a) (op (op b (op b b)) b))) (Eq.refl b))))
  have e191 : (op b b) = (op (op (op (op b b) (op b b)) (op (op b (op b b)) b)) b) := h (op b b) b (op b b)
  have e236 : b = (op (op (op b b) (op b b)) (op (op b (op b b)) b)) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e191.trans (congrArg (op (op (op (op b b) (op b b)) (op (op b (op b b)) b))) (Eq.refl b))))
  have e420 : (op (op b b) a) = (op (op b b) (op b b)) := hinjR (op (op b (op b b)) b) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op (op b (op b b)) b))).trans ((e241.symm.trans e236).trans (congrArg (op (op (op b b) (op b b))) (Eq.refl (op (op b (op b b)) b)))))
  have e421 : (op (op (op b b) a) (op b b)) = (op (op (op b b) (op b b)) (op b b)) := congrArg (fun t => op t (op b b)) e420
  have e422 : (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) a) (op b b))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) := congrArg (op (op (op (op b b) (op b b)) (op b b))) e421
  have e423 : (op (op (op (op (op b b) (op b b)) b) (op (op (op b b) a) (op b b))) (op b b)) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) := congrArg (fun t => op t (op b b)) ((e374.symm.trans e370).trans e422)
  have e215 : (op b b) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) := h (op b b) (op b b) (op b b)
  have e204 : (op b b) = (op (op (op (op (op b a) (op b a)) a) (op (op (op b a) (op b b)) (op b a))) (op b a)) := h (op b b) (op b a) a
  have e205 : (op b b) = (op (op (op (op (op b a) (op b a)) b) (op (op (op b a) (op b b)) (op b a))) (op b a)) := h (op b b) (op b a) b
  have e225 : (op (op (op (op b a) (op b a)) a) (op (op (op b a) (op b b)) (op b a))) = (op (op (op (op b a) (op b a)) b) (op (op (op b a) (op b b)) (op b a))) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op b a) (op b a)) a) (op (op (op b a) (op b b)) (op b a)))) (Eq.refl (op b a))).trans ((e204.symm.trans e205).trans (congrArg (op (op (op (op (op b a) (op b a)) b) (op (op (op b a) (op b b)) (op b a)))) (Eq.refl (op b a)))))
  have e409 : (op (op (op b a) (op b a)) a) = (op (op (op b a) (op b a)) b) := hinjR (op (op (op b a) (op b b)) (op b a)) _ _ ((congrArg (op (op (op (op b a) (op b a)) a)) (Eq.refl (op (op (op b a) (op b b)) (op b a)))).trans (e225.trans (congrArg (op (op (op (op b a) (op b a)) b)) (Eq.refl (op (op (op b a) (op b b)) (op b a))))))
  have e207 : (op b b) = (op (op (op (op (op b a) (op b a)) (op a b)) (op (op (op b a) (op b b)) (op b a))) (op b a)) := h (op b b) (op b a) (op a b)
  have e223 : (op (op (op (op b a) (op b a)) a) (op (op (op b a) (op b b)) (op b a))) = (op (op (op (op b a) (op b a)) (op a b)) (op (op (op b a) (op b b)) (op b a))) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op b a) (op b a)) a) (op (op (op b a) (op b b)) (op b a)))) (Eq.refl (op b a))).trans ((e204.symm.trans e207).trans (congrArg (op (op (op (op (op b a) (op b a)) (op a b)) (op (op (op b a) (op b b)) (op b a)))) (Eq.refl (op b a)))))
  have e407 : (op (op (op b a) (op b a)) a) = (op (op (op b a) (op b a)) (op a b)) := hinjR (op (op (op b a) (op b b)) (op b a)) _ _ ((congrArg (op (op (op (op b a) (op b a)) a)) (Eq.refl (op (op (op b a) (op b b)) (op b a)))).trans (e223.trans (congrArg (op (op (op (op b a) (op b a)) (op a b))) (Eq.refl (op (op (op b a) (op b b)) (op b a))))))
  have e157 : (op b a) = (op (op (op (op (op a a) (op a a)) b) (op (op (op a a) (op b a)) (op a a))) (op a a)) := h (op b a) (op a a) b
  have e156 : (op b a) = (op (op (op (op (op a a) (op a a)) a) (op (op (op a a) (op b a)) (op a a))) (op a a)) := h (op b a) (op a a) a
  have e266 : (op (op (op (op a a) (op a a)) a) (op (op (op a a) (op b a)) (op a a))) = (op (op (op (op a a) (op a a)) b) (op (op (op a a) (op b a)) (op a a))) := hinjR (op a a) _ _ ((congrArg (op (op (op (op (op a a) (op a a)) a) (op (op (op a a) (op b a)) (op a a)))) (Eq.refl (op a a))).trans ((e156.symm.trans e157).trans (congrArg (op (op (op (op (op a a) (op a a)) b) (op (op (op a a) (op b a)) (op a a)))) (Eq.refl (op a a)))))
  have e161 : (op b a) = (op (op (op (op (op a a) (op a a)) (op b b)) (op (op (op a a) (op b a)) (op a a))) (op a a)) := h (op b a) (op a a) (op b b)
  have e262 : (op (op (op (op a a) (op a a)) a) (op (op (op a a) (op b a)) (op a a))) = (op (op (op (op a a) (op a a)) (op b b)) (op (op (op a a) (op b a)) (op a a))) := hinjR (op a a) _ _ ((congrArg (op (op (op (op (op a a) (op a a)) a) (op (op (op a a) (op b a)) (op a a)))) (Eq.refl (op a a))).trans ((e156.symm.trans e161).trans (congrArg (op (op (op (op (op a a) (op a a)) (op b b)) (op (op (op a a) (op b a)) (op a a)))) (Eq.refl (op a a)))))
  have e436 : (op (op b b) (op b b)) = (op a a) := congr (congrArg op ((e215.trans e423.symm).trans e31.symm)) ((e215.trans e423.symm).trans e31.symm)
  have e439 : (op (op (op b b) (op b b)) (op b a)) = (op (op a a) (op b a)) := congrArg (fun t => op t (op b a)) e436
  have e210 : (op b b) = (op (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op b b)) (op b b))) (op b b)) := h (op b b) (op b b) a
  have e214 : (op b b) = (op (op (op (op (op b b) (op b b)) (op b a)) (op (op (op b b) (op b b)) (op b b))) (op b b)) := h (op b b) (op b b) (op b a)
  have e217 : (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op b b)) (op b b))) = (op (op (op (op b b) (op b b)) (op b a)) (op (op (op b b) (op b b)) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b))).trans ((e210.symm.trans e214).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b a)) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b)))))
  have e401 : (op (op (op b b) (op b b)) a) = (op (op (op b b) (op b b)) (op b a)) := hinjR (op (op (op b b) (op b b)) (op b b)) _ _ ((congrArg (op (op (op (op b b) (op b b)) a)) (Eq.refl (op (op (op b b) (op b b)) (op b b)))).trans (e217.trans (congrArg (op (op (op (op b b) (op b b)) (op b a))) (Eq.refl (op (op (op b b) (op b b)) (op b b))))))
  have e216 : (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op b b)) (op b b))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b)))))
  have e400 : (op (op (op b b) (op b b)) a) = (op (op (op b b) (op b b)) (op b b)) := hinjR (op (op (op b b) (op b b)) (op b b)) _ _ ((congrArg (op (op (op (op b b) (op b b)) a)) (Eq.refl (op (op (op b b) (op b b)) (op b b)))).trans (e216.trans (congrArg (op (op (op (op b b) (op b b)) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op b b))))))
  have e437 : (op (op (op b b) a) (op b b)) = (op (op a a) a) := congr (congrArg op (e420.trans e436)) ((e215.trans e423.symm).trans e31.symm)
  have e440 : (op (op (op a a) (op b a)) (op a a)) = (op (op (op a a) a) (op a a)) := congrArg (fun t => op t (op a a)) ((((e439.symm.trans e401.symm).trans e400).trans e421.symm).trans e437)
  have e441 : (op (op (op (op a a) (op a a)) (op b b)) (op (op (op a a) (op b a)) (op a a))) = (op (op (op (op a a) (op a a)) (op b b)) (op (op (op a a) a) (op a a))) := congrArg (op (op (op (op a a) (op a a)) (op b b))) e440
  have e442 : (op (op (op (op (op a a) (op a a)) b) (op (op (op a a) (op b a)) (op a a))) (op a a)) = (op (op (op (op (op a a) (op a a)) (op b b)) (op (op (op a a) a) (op a a))) (op a a)) := congrArg (fun t => op t (op a a)) ((e266.symm.trans e262).trans e441)
  have e17 : a = (op (op (op (op (op a a) (op a a)) (op b b)) (op (op (op a a) a) (op a a))) (op a a)) := h a (op a a) (op b b)
  have e462 : (op (op b a) (op b a)) = (op a a) := congr (congrArg op ((e157.trans e442).trans e17.symm)) ((e157.trans e442).trans e17.symm)
  have e469 : (op (op (op b a) (op b a)) (op a b)) = (op (op a a) (op a b)) := congrArg (fun t => op t (op a b)) e462
  have e430 : (op b (op b b)) = (op b a) := congrArg (op b) ((e215.trans e423.symm).trans e31.symm)
  have e443 : (op (op b (op b b)) b) = (op a b) := congrArg (fun t => op t b) (((e430.trans e157).trans e442).trans e17.symm)
  have e444 : (op (op (op b b) (op b b)) (op (op b (op b b)) b)) = (op (op a a) (op a b)) := congr (congrArg op e436) e443
  have e447 : (op (op b a) (op b b)) = (op a a) := congr (congrArg op ((e157.trans e442).trans e17.symm)) ((e215.trans e423.symm).trans e31.symm)
  have e448 : (op (op (op b a) (op b b)) (op b a)) = (op (op a a) a) := congr (congrArg op e447) ((e157.trans e442).trans e17.symm)
  have e463 : (op (op (op b a) (op b a)) (op b b)) = (op (op a a) a) := congr (congrArg op e462) ((e215.trans e423.symm).trans e31.symm)
  have e209 : (op b b) = (op (op (op (op (op b a) (op b a)) (op b b)) (op (op (op b a) (op b b)) (op b a))) (op b a)) := h (op b b) (op b a) (op b b)
  have e221 : (op (op (op (op b a) (op b a)) a) (op (op (op b a) (op b b)) (op b a))) = (op (op (op (op b a) (op b a)) (op b b)) (op (op (op b a) (op b b)) (op b a))) := hinjR (op b a) _ _ ((congrArg (op (op (op (op (op b a) (op b a)) a) (op (op (op b a) (op b b)) (op b a)))) (Eq.refl (op b a))).trans ((e204.symm.trans e209).trans (congrArg (op (op (op (op (op b a) (op b a)) (op b b)) (op (op (op b a) (op b b)) (op b a)))) (Eq.refl (op b a)))))
  have e405 : (op (op (op b a) (op b a)) a) = (op (op (op b a) (op b a)) (op b b)) := hinjR (op (op (op b a) (op b b)) (op b a)) _ _ ((congrArg (op (op (op (op b a) (op b a)) a)) (Eq.refl (op (op (op b a) (op b b)) (op b a)))).trans (e221.trans (congrArg (op (op (op (op b a) (op b a)) (op b b))) (Eq.refl (op (op (op b a) (op b b)) (op b a))))))
  have e470 : (op (op (op (op b a) (op b a)) b) (op (op (op b a) (op b b)) (op b a))) = (op b b) := congr (congrArg op ((((e409.symm.trans e407).trans e469).trans e444.symm).trans e236.symm)) ((((((e448.trans e463.symm).trans e405.symm).trans e407).trans e469).trans e444.symm).trans e236.symm)
  have e464 : (op (op (op (op b a) (op b a)) b) (op (op (op b a) (op b b)) (op b a))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) := congr (congrArg op ((((e409.symm.trans e405).trans e463).trans e437.symm).trans e421)) ((e448.trans e437.symm).trans e421)
  have e433 : (op a (op b b)) = (op a a) := congrArg (op a) ((e215.trans e423.symm).trans e31.symm)
  have e434 : (op (op a (op b b)) a) = (op (op a a) a) := congrArg (fun t => op t a) e433
  have e438 : (op (op (op a a) a) (op (op a (op b b)) a)) = (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op b b))) := congr (congrArg op (e437.symm.trans e421)) ((e434.trans e437.symm).trans e421)
  have e180 : (op b b) = (op (op (op (op a a) a) (op (op a (op b b)) a)) a) := h (op b b) a a
  have e185 : (op b b) = (op (op (op (op a a) (op b b)) (op (op a (op b b)) a)) a) := h (op b b) a (op b b)
  have e242 : (op (op (op a a) a) (op (op a (op b b)) a)) = (op (op (op a a) (op b b)) (op (op a (op b b)) a)) := hinjR a _ _ ((congrArg (op (op (op (op a a) a) (op (op a (op b b)) a))) (Eq.refl a)).trans ((e180.symm.trans e185).trans (congrArg (op (op (op (op a a) (op b b)) (op (op a (op b b)) a))) (Eq.refl a))))
  have e435 : (op (op (op a a) (op b b)) (op (op a (op b b)) a)) = (op (op (op a a) (op b b)) (op (op a a) a)) := congrArg (op (op (op a a) (op b b))) e434
  have e455 : (op a (op b a)) = (op a a) := congrArg (op a) ((e157.trans e442).trans e17.symm)
  have e456 : (op (op a (op b a)) a) = (op (op a a) a) := congrArg (fun t => op t a) e455
  have e457 : (op (op (op a a) (op b b)) (op (op a (op b a)) a)) = (op (op (op a a) (op b b)) (op (op a a) a)) := congrArg (op (op (op a a) (op b b))) e456
  have e149 : (op b a) = (op (op (op (op a a) (op b b)) (op (op a (op b a)) a)) a) := h (op b a) a (op b b)
  have e272 : b = (op (op (op a a) (op b b)) (op (op a (op b a)) a)) := hinjR a _ _ ((congrArg (op b) (Eq.refl a)).trans (e149.trans (congrArg (op (op (op (op a a) (op b b)) (op (op a (op b a)) a))) (Eq.refl a))))
  exact (((((((((e31.trans e423).trans e215.symm).trans e470.symm).trans e464).trans e438.symm).trans e242).trans e435).trans e457.symm).trans e272.symm)

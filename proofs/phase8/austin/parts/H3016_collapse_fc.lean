import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((y*z)*((x*(y*(y*y)))*x))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:17:24.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 546, "merges": 536, "passes": 3, "seconds": 0.01}; 63 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op y z) (op (op x (op y (op y y))) x)) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e72 : (op a a) = (op (op (op a a) (op (op (op a a) (op a (op a a))) (op a a))) a) := h (op a a) a a
  have e339 : a = (op (op a a) (op (op (op a a) (op a (op a a))) (op a a))) := hinjR a _ _ ((congrArg (op a) (Eq.refl a)).trans (e72.trans (congrArg (op (op (op a a) (op (op (op a a) (op a (op a a))) (op a a)))) (Eq.refl a))))
  have e180 : (op b b) = (op (op (op a a) (op (op (op b b) (op a (op a a))) (op b b))) a) := h (op b b) a a
  have e185 : (op b b) = (op (op (op a (op b b)) (op (op (op b b) (op a (op a a))) (op b b))) a) := h (op b b) a (op b b)
  have e242 : (op (op a a) (op (op (op b b) (op a (op a a))) (op b b))) = (op (op a (op b b)) (op (op (op b b) (op a (op a a))) (op b b))) := hinjR a _ _ ((congrArg (op (op (op a a) (op (op (op b b) (op a (op a a))) (op b b)))) (Eq.refl a)).trans ((e180.symm.trans e185).trans (congrArg (op (op (op a (op b b)) (op (op (op b b) (op a (op a a))) (op b b)))) (Eq.refl a))))
  have e468 : (op a a) = (op a (op b b)) := hinjR (op (op (op b b) (op a (op a a))) (op b b)) _ _ ((congrArg (op (op a a)) (Eq.refl (op (op (op b b) (op a (op a a))) (op b b)))).trans (e242.trans (congrArg (op (op a (op b b))) (Eq.refl (op (op (op b b) (op a (op a a))) (op b b))))))
  have e182 : (op b b) = (op (op (op a (op a a)) (op (op (op b b) (op a (op a a))) (op b b))) a) := h (op b b) a (op a a)
  have e245 : (op (op a a) (op (op (op b b) (op a (op a a))) (op b b))) = (op (op a (op a a)) (op (op (op b b) (op a (op a a))) (op b b))) := hinjR a _ _ ((congrArg (op (op (op a a) (op (op (op b b) (op a (op a a))) (op b b)))) (Eq.refl a)).trans ((e180.symm.trans e182).trans (congrArg (op (op (op a (op a a)) (op (op (op b b) (op a (op a a))) (op b b)))) (Eq.refl a))))
  have e471 : (op a a) = (op a (op a a)) := hinjR (op (op (op b b) (op a (op a a))) (op b b)) _ _ ((congrArg (op (op a a)) (Eq.refl (op (op (op b b) (op a (op a a))) (op b b)))).trans (e245.trans (congrArg (op (op a (op a a))) (Eq.refl (op (op (op b b) (op a (op a a))) (op b b))))))
  have e474 : (op (op a b) (op a (op a a))) = (op (op a b) (op a a)) := congrArg (op (op a b)) e471.symm
  have e198 : (op b b) = (op (op (op (op a b) a) (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b))) (op a b)) := h (op b b) (op a b) a
  have e200 : (op b b) = (op (op (op (op a b) (op a a)) (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b))) (op a b)) := h (op b b) (op a b) (op a a)
  have e229 : (op (op (op a b) a) (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b))) = (op (op (op a b) (op a a)) (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b))) := hinjR (op a b) _ _ ((congrArg (op (op (op (op a b) a) (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b)))) (Eq.refl (op a b))).trans ((e198.symm.trans e200).trans (congrArg (op (op (op (op a b) (op a a)) (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b)))) (Eq.refl (op a b)))))
  have e413 : (op (op a b) a) = (op (op a b) (op a a)) := hinjR (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b)) _ _ ((congrArg (op (op (op a b) a)) (Eq.refl (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b)))).trans (e229.trans (congrArg (op (op (op a b) (op a a))) (Eq.refl (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b))))))
  have e202 : (op b b) = (op (op (op (op a b) (op b a)) (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b))) (op a b)) := h (op b b) (op a b) (op b a)
  have e227 : (op (op (op a b) a) (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b))) = (op (op (op a b) (op b a)) (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b))) := hinjR (op a b) _ _ ((congrArg (op (op (op (op a b) a) (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b)))) (Eq.refl (op a b))).trans ((e198.symm.trans e202).trans (congrArg (op (op (op (op a b) (op b a)) (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b)))) (Eq.refl (op a b)))))
  have e411 : (op (op a b) a) = (op (op a b) (op b a)) := hinjR (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b)) _ _ ((congrArg (op (op (op a b) a)) (Eq.refl (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b)))).trans (e227.trans (congrArg (op (op (op a b) (op b a))) (Eq.refl (op (op (op b b) (op (op a b) (op (op a b) (op a b)))) (op b b))))))
  have e186 : (op b b) = (op (op (op b a) (op (op (op b b) (op b (op b b))) (op b b))) b) := h (op b b) b a
  have e241 : b = (op (op b a) (op (op (op b b) (op b (op b b))) (op b b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e186.trans (congrArg (op (op (op b a) (op (op (op b b) (op b (op b b))) (op b b)))) (Eq.refl b))))
  have e191 : (op b b) = (op (op (op b (op b b)) (op (op (op b b) (op b (op b b))) (op b b))) b) := h (op b b) b (op b b)
  have e236 : b = (op (op b (op b b)) (op (op (op b b) (op b (op b b))) (op b b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e191.trans (congrArg (op (op (op b (op b b)) (op (op (op b b) (op b (op b b))) (op b b)))) (Eq.refl b))))
  have e420 : (op b a) = (op b (op b b)) := hinjR (op (op (op b b) (op b (op b b))) (op b b)) _ _ ((congrArg (op (op b a)) (Eq.refl (op (op (op b b) (op b (op b b))) (op b b)))).trans ((e241.symm.trans e236).trans (congrArg (op (op b (op b b))) (Eq.refl (op (op (op b b) (op b (op b b))) (op b b))))))
  have e423 : (op (op a b) (op b (op b b))) = (op (op a b) (op b a)) := congrArg (op (op a b)) e420.symm
  have e181 : (op b b) = (op (op (op a b) (op (op (op b b) (op a (op a a))) (op b b))) a) := h (op b b) a b
  have e246 : (op (op a a) (op (op (op b b) (op a (op a a))) (op b b))) = (op (op a b) (op (op (op b b) (op a (op a a))) (op b b))) := hinjR a _ _ ((congrArg (op (op (op a a) (op (op (op b b) (op a (op a a))) (op b b)))) (Eq.refl a)).trans ((e180.symm.trans e181).trans (congrArg (op (op (op a b) (op (op (op b b) (op a (op a a))) (op b b)))) (Eq.refl a))))
  have e483 : (op a a) = (op a b) := hinjR (op (op (op b b) (op a (op a a))) (op b b)) _ _ ((congrArg (op (op a a)) (Eq.refl (op (op (op b b) (op a (op a a))) (op b b)))).trans (e246.trans (congrArg (op (op a b)) (Eq.refl (op (op (op b b) (op a (op a a))) (op b b))))))
  have e493 : (op (op a b) (op b (op b b))) = (op (op a a) (op b a)) := congr (congrArg op e483.symm) e420.symm
  have e424 : (op (op a a) (op b (op b b))) = (op (op a a) (op b a)) := congrArg (op (op a a)) e420.symm
  have e494 : (op (op (op a b) (op a (op a a))) (op a b)) = (op (op (op a a) (op b (op b b))) (op a a)) := congr (congrArg op (((((e474.trans e413.symm).trans e411).trans e423.symm).trans e493).trans e424.symm)) e483.symm
  have e476 : (op (op a a) (op a (op a a))) = (op (op a a) (op a a)) := congrArg (op (op a a)) e471.symm
  have e192 : (op b b) = (op (op (op (op a a) a) (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b))) (op a a)) := h (op b b) (op a a) a
  have e194 : (op b b) = (op (op (op (op a a) (op a a)) (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b))) (op a a)) := h (op b b) (op a a) (op a a)
  have e234 : (op (op (op a a) a) (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b))) = (op (op (op a a) (op a a)) (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b))) := hinjR (op a a) _ _ ((congrArg (op (op (op (op a a) a) (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b)))) (Eq.refl (op a a))).trans ((e192.symm.trans e194).trans (congrArg (op (op (op (op a a) (op a a)) (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b)))) (Eq.refl (op a a)))))
  have e418 : (op (op a a) a) = (op (op a a) (op a a)) := hinjR (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b)) _ _ ((congrArg (op (op (op a a) a)) (Eq.refl (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b)))).trans (e234.trans (congrArg (op (op (op a a) (op a a))) (Eq.refl (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b))))))
  have e196 : (op b b) = (op (op (op (op a a) (op b a)) (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b))) (op a a)) := h (op b b) (op a a) (op b a)
  have e232 : (op (op (op a a) a) (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b))) = (op (op (op a a) (op b a)) (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b))) := hinjR (op a a) _ _ ((congrArg (op (op (op (op a a) a) (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b)))) (Eq.refl (op a a))).trans ((e192.symm.trans e196).trans (congrArg (op (op (op (op a a) (op b a)) (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b)))) (Eq.refl (op a a)))))
  have e416 : (op (op a a) a) = (op (op a a) (op b a)) := hinjR (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b)) _ _ ((congrArg (op (op (op a a) a)) (Eq.refl (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b)))).trans (e232.trans (congrArg (op (op (op a a) (op b a))) (Eq.refl (op (op (op b b) (op (op a a) (op (op a a) (op a a)))) (op b b))))))
  have e477 : (op (op (op a a) (op a (op a a))) (op a a)) = (op (op (op a a) (op b (op b b))) (op a a)) := congrArg (fun t => op t (op a a)) (((e476.trans e418.symm).trans e416).trans e424.symm)
  have e495 : (op (op a (op b b)) (op (op (op a b) (op a (op a a))) (op a b))) = (op (op a a) (op (op (op a a) (op a (op a a))) (op a a))) := congr (congrArg op e468.symm) (e494.trans e477.symm)
  have e187 : (op b b) = (op (op (op b b) (op (op (op b b) (op b (op b b))) (op b b))) b) := h (op b b) b b
  have e240 : b = (op (op b b) (op (op (op b b) (op b (op b b))) (op b b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e187.trans (congrArg (op (op (op b b) (op (op (op b b) (op b (op b b))) (op b b)))) (Eq.refl b))))
  have e432 : (op b a) = (op b b) := hinjR (op (op (op b b) (op b (op b b))) (op b b)) _ _ ((congrArg (op (op b a)) (Eq.refl (op (op (op b b) (op b (op b b))) (op b b)))).trans ((e241.symm.trans e240).trans (congrArg (op (op b b)) (Eq.refl (op (op (op b b) (op b (op b b))) (op b b))))))
  have e445 : (op (op b b) (op b (op b b))) = (op (op b a) (op b a)) := congr (congrArg op e432.symm) e420.symm
  have e422 : (op (op b a) (op b (op b b))) = (op (op b a) (op b a)) := congrArg (op (op b a)) e420.symm
  have e446 : (op (op (op b b) (op b (op b b))) (op b b)) = (op (op (op b a) (op b (op b b))) (op b a)) := congr (congrArg op (e445.trans e422.symm)) e432.symm
  have e472 : (op (op b b) (op a (op a a))) = (op (op b a) (op a a)) := congr (congrArg op e432.symm) e471.symm
  have e204 : (op b b) = (op (op (op (op b a) a) (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b))) (op b a)) := h (op b b) (op b a) a
  have e206 : (op b b) = (op (op (op (op b a) (op a a)) (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b))) (op b a)) := h (op b b) (op b a) (op a a)
  have e224 : (op (op (op b a) a) (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b))) = (op (op (op b a) (op a a)) (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b))) := hinjR (op b a) _ _ ((congrArg (op (op (op (op b a) a) (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b)))) (Eq.refl (op b a))).trans ((e204.symm.trans e206).trans (congrArg (op (op (op (op b a) (op a a)) (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b)))) (Eq.refl (op b a)))))
  have e408 : (op (op b a) a) = (op (op b a) (op a a)) := hinjR (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b)) _ _ ((congrArg (op (op (op b a) a)) (Eq.refl (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b)))).trans (e224.trans (congrArg (op (op (op b a) (op a a))) (Eq.refl (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b))))))
  have e208 : (op b b) = (op (op (op (op b a) (op b a)) (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b))) (op b a)) := h (op b b) (op b a) (op b a)
  have e222 : (op (op (op b a) a) (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b))) = (op (op (op b a) (op b a)) (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b))) := hinjR (op b a) _ _ ((congrArg (op (op (op (op b a) a) (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b)))) (Eq.refl (op b a))).trans ((e204.symm.trans e208).trans (congrArg (op (op (op (op b a) (op b a)) (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b)))) (Eq.refl (op b a)))))
  have e406 : (op (op b a) a) = (op (op b a) (op b a)) := hinjR (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b)) _ _ ((congrArg (op (op (op b a) a)) (Eq.refl (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b)))).trans (e222.trans (congrArg (op (op (op b a) (op b a))) (Eq.refl (op (op (op b b) (op (op b a) (op (op b a) (op b a)))) (op b b))))))
  have e473 : (op (op (op b b) (op a (op a a))) (op b b)) = (op (op (op b a) (op b (op b b))) (op b a)) := congr (congrArg op (((e472.trans e408.symm).trans e406).trans e422.symm)) e432.symm
  have e464 : (op (op b b) (op a (op a a))) = (op (op b a) (op a (op a a))) := congrArg (fun t => op t (op a (op a a))) e432.symm
  have e465 : (op (op (op b b) (op a (op a a))) (op b b)) = (op (op (op b a) (op a (op a a))) (op b a)) := congr (congrArg op e464) e432.symm
  have e144 : (op b a) = (op (op (op a a) (op (op (op b a) (op a (op a a))) (op b a))) a) := h (op b a) a a
  have e277 : b = (op (op a a) (op (op (op b a) (op a (op a a))) (op b a))) := hinjR a _ _ ((congrArg (op b) (Eq.refl a)).trans (e144.trans (congrArg (op (op (op a a) (op (op (op b a) (op a (op a a))) (op b a)))) (Eq.refl a))))
  have e512 : (op a a) = (op b (op b b)) := hinjR (op (op (op b a) (op a (op a a))) (op b a)) _ _ ((congrArg (op (op a a)) (Eq.refl (op (op (op b a) (op a (op a a))) (op b a)))).trans ((e277.symm.trans e236).trans (congrArg (op (op b (op b b))) ((e446.trans e473.symm).trans e465))))
  have e519 : (op (op a b) (op b (op b b))) = (op (op b a) (op b a)) := congr (congrArg op ((e483.symm.trans e512).trans e420.symm)) e420.symm
  have e520 : (op (op (op a b) (op a (op a a))) (op a b)) = (op (op (op b a) (op b (op b b))) (op b a)) := congr (congrArg op (((((e474.trans e413.symm).trans e411).trans e423.symm).trans e519).trans e422.symm)) ((e483.symm.trans e512).trans e420.symm)
  have e521 : (op (op a (op b b)) (op (op (op a b) (op a (op a a))) (op a b))) = (op (op b a) (op (op (op b a) (op b (op b b))) (op b a))) := congr (congrArg op ((e468.symm.trans e512).trans e420.symm)) e520
  have e447 : (op (op b (op b b)) (op (op (op b b) (op b (op b b))) (op b b))) = (op (op b a) (op (op (op b a) (op b (op b b))) (op b a))) := congr (congrArg op e420.symm) e446
  exact ((((e339.trans e495.symm).trans e521).trans e447.symm).trans e236.symm)

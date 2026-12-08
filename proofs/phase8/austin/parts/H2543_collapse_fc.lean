import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*((z*y)*(y*(x*y)))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:15:59.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 22206, "merges": 22205, "passes": 1, "seconds": 0.38}; 96 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op (op z y) (op y (op x y))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e989 : (op a a) = (op a (op (op (op (op b b) b) a) (op a (op (op a a) a)))) := h (op a a) a (op (op b b) b)
  have e19886 : a = (op (op (op (op b b) b) a) (op a (op (op a a) a))) := hinjL a _ _ ((congrArg (fun t => op t a) (Eq.refl a)).trans (e989.trans (congrArg (fun t => op t (op (op (op (op b b) b) a) (op a (op (op a a) a)))) (Eq.refl a))))
  have e6293 : (op b (op b b)) = (op a (op (op b a) (op a (op (op b (op b b)) a)))) := h (op b (op b b)) a b
  have e6292 : (op b (op b b)) = (op a (op (op a a) (op a (op (op b (op b b)) a)))) := h (op b (op b b)) a a
  have e14814 : (op (op a a) (op a (op (op b (op b b)) a))) = (op (op b a) (op a (op (op b (op b b)) a))) := hinjL a _ _ ((congrArg (fun t => op t (op (op a a) (op a (op (op b (op b b)) a)))) (Eq.refl a)).trans ((e6292.symm.trans e6293).trans (congrArg (fun t => op t (op (op b a) (op a (op (op b (op b b)) a)))) (Eq.refl a))))
  have e6313 : (op b (op b b)) = (op a (op (op (op (op b b) b) a) (op a (op (op b (op b b)) a)))) := h (op b (op b b)) a (op (op b b) b)
  have e14794 : (op (op a a) (op a (op (op b (op b b)) a))) = (op (op (op (op b b) b) a) (op a (op (op b (op b b)) a))) := hinjL a _ _ ((congrArg (fun t => op t (op (op a a) (op a (op (op b (op b b)) a)))) (Eq.refl a)).trans ((e6292.symm.trans e6313).trans (congrArg (fun t => op t (op (op (op (op b b) b) a) (op a (op (op b (op b b)) a)))) (Eq.refl a))))
  have e10451 : (op (op b b) b) = (op (op b (op b b)) (op (op b (op b (op b b))) (op (op b (op b b)) (op (op (op b b) b) (op b (op b b)))))) := h (op (op b b) b) (op b (op b b)) b
  have e10450 : (op (op b b) b) = (op (op b (op b b)) (op (op a (op b (op b b))) (op (op b (op b b)) (op (op (op b b) b) (op b (op b b)))))) := h (op (op b b) b) (op b (op b b)) a
  have e10836 : (op (op a (op b (op b b))) (op (op b (op b b)) (op (op (op b b) b) (op b (op b b))))) = (op (op b (op b (op b b))) (op (op b (op b b)) (op (op (op b b) b) (op b (op b b))))) := hinjL (op b (op b b)) _ _ ((congrArg (fun t => op t (op (op a (op b (op b b))) (op (op b (op b b)) (op (op (op b b) b) (op b (op b b)))))) (Eq.refl (op b (op b b)))).trans ((e10450.symm.trans e10451).trans (congrArg (fun t => op t (op (op b (op b (op b b))) (op (op b (op b b)) (op (op (op b b) b) (op b (op b b)))))) (Eq.refl (op b (op b b))))))
  have e10471 : (op (op b b) b) = (op (op b (op b b)) (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op (op b b) b) (op b (op b b)))))) := h (op (op b b) b) (op b (op b b)) (op (op b b) b)
  have e10816 : (op (op a (op b (op b b))) (op (op b (op b b)) (op (op (op b b) b) (op b (op b b))))) = (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op (op b b) b) (op b (op b b))))) := hinjL (op b (op b b)) _ _ ((congrArg (fun t => op t (op (op a (op b (op b b))) (op (op b (op b b)) (op (op (op b b) b) (op b (op b b)))))) (Eq.refl (op b (op b b)))).trans ((e10450.symm.trans e10471).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op (op b b) b) (op b (op b b)))))) (Eq.refl (op b (op b b))))))
  have e506 : b = (op b (op (op a b) (op b (op b b)))) := h b b a
  have e511 : b = (op b (op (op (op b b) b) (op b (op b b)))) := h b b (op b b)
  have e20344 : (op (op a b) (op b (op b b))) = (op (op (op b b) b) (op b (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op b (op b b)))) (Eq.refl b)).trans ((e506.symm.trans e511).trans (congrArg (fun t => op t (op (op (op b b) b) (op b (op b b)))) (Eq.refl b))))
  have e20345 : (op (op b (op b b)) (op (op (op b b) b) (op b (op b b)))) = (op (op b (op b b)) (op (op a b) (op b (op b b)))) := congrArg (op (op b (op b b))) e20344.symm
  have e20346 : (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op (op b b) b) (op b (op b b))))) = (op (op (op a b) (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b))))) := congr (congrArg op e20344.symm) e20345
  have e1738 : (op a b) = (op (op b (op b b)) (op (op a (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b)))))) := h (op a b) (op b (op b b)) a
  have e1741 : (op a b) = (op (op b (op b b)) (op (op (op a b) (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b)))))) := h (op a b) (op b (op b b)) (op a b)
  have e19168 : (op (op a (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b))))) = (op (op (op a b) (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b))))) := hinjL (op b (op b b)) _ _ ((congrArg (fun t => op t (op (op a (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b)))))) (Eq.refl (op b (op b b)))).trans ((e1738.symm.trans e1741).trans (congrArg (fun t => op t (op (op (op a b) (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b)))))) (Eq.refl (op b (op b b))))))
  have e1759 : (op a b) = (op (op b (op b b)) (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b)))))) := h (op a b) (op b (op b b)) (op (op b b) b)
  have e19150 : (op (op a (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b))))) = (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b))))) := hinjL (op b (op b b)) _ _ ((congrArg (fun t => op t (op (op a (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b)))))) (Eq.refl (op b (op b b)))).trans ((e1738.symm.trans e1759).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b)))))) (Eq.refl (op b (op b b))))))
  have e20347 : (op (op b (op b b)) (op (op b (op b (op b b))) (op (op b (op b b)) (op (op (op b b) b) (op b (op b b)))))) = (op (op b (op b b)) (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b)))))) := congrArg (op (op b (op b b))) ((((e10836.symm.trans e10816).trans e20346).trans e19168.symm).trans e19150)
  have e20409 : (op b (op (op b b) b)) = (op b (op a b)) := congrArg (op b) ((e10451.trans e20347).trans e1759.symm)
  have e20410 : (op (op (op (op b b) b) b) (op b (op (op b b) b))) = (op (op (op (op b b) b) b) (op b (op a b))) := congrArg (op (op (op (op b b) b) b)) e20409
  have e2463 : (op b b) = (op b (op (op (op (op b b) b) b) (op b (op (op b b) b)))) := h (op b b) b (op (op b b) b)
  have e18476 : b = (op (op (op (op b b) b) b) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e2463.trans (congrArg (fun t => op t (op (op (op (op b b) b) b) (op b (op (op b b) b)))) (Eq.refl b))))
  have e20411 : (op b (op (op (op (op b b) b) b) (op b (op a b)))) = (op b b) := congrArg (op b) (e20410.symm.trans e18476.symm)
  have e43 : a = (op b (op (op (op (op b b) b) b) (op b (op a b)))) := h a b (op (op b b) b)
  have e4356 : (op a (op b b)) = (op a (op (op a a) (op a (op (op a (op b b)) a)))) := h (op a (op b b)) a a
  have e16666 : (op b b) = (op (op a a) (op a (op (op a (op b b)) a))) := hinjL a _ _ ((congrArg (fun t => op t (op b b)) (Eq.refl a)).trans (e4356.trans (congrArg (fun t => op t (op (op a a) (op a (op (op a (op b b)) a)))) (Eq.refl a))))
  have e20412 : (op a (op (op a a) (op a (op (op a (op b b)) a)))) = (op a a) := congrArg (op a) ((e16666.symm.trans e20411.symm).trans e43.symm)
  have e20557 : (op (op a (op b b)) (op b b)) = (op (op a a) a) := congr (congrArg op (e4356.trans e20412)) (e20411.symm.trans e43.symm)
  have e6995 : (op (op a a) a) = (op (op a (op b b)) (op (op (op (op b b) b) (op a (op b b))) (op (op a (op b b)) (op (op (op a a) a) (op a (op b b)))))) := h (op (op a a) a) (op a (op b b)) (op (op b b) b)
  have e4379 : (op a (op b b)) = (op b (op (op b b) (op b (op (op a (op b b)) b)))) := h (op a (op b b)) b b
  have e4378 : (op a (op b b)) = (op b (op (op a b) (op b (op (op a (op b b)) b)))) := h (op a (op b b)) b a
  have e16644 : (op (op a b) (op b (op (op a (op b b)) b))) = (op (op b b) (op b (op (op a (op b b)) b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op b (op (op a (op b b)) b)))) (Eq.refl b)).trans ((e4378.symm.trans e4379).trans (congrArg (fun t => op t (op (op b b) (op b (op (op a (op b b)) b)))) (Eq.refl b))))
  have e4399 : (op a (op b b)) = (op b (op (op (op (op b b) b) b) (op b (op (op a (op b b)) b)))) := h (op a (op b b)) b (op (op b b) b)
  have e16624 : (op (op a b) (op b (op (op a (op b b)) b))) = (op (op (op (op b b) b) b) (op b (op (op a (op b b)) b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op b (op (op a (op b b)) b)))) (Eq.refl b)).trans ((e4378.symm.trans e4399).trans (congrArg (fun t => op t (op (op (op (op b b) b) b) (op b (op (op a (op b b)) b)))) (Eq.refl b))))
  have e20592 : (op (op a (op b b)) b) = (op (op a a) b) := congrArg (fun t => op t b) (e4356.trans e20412)
  have e7547 : (op (op a a) b) = (op (op b (op b b)) (op (op b (op b (op b b))) (op (op b (op b b)) (op (op (op a a) b) (op b (op b b)))))) := h (op (op a a) b) (op b (op b b)) b
  have e7546 : (op (op a a) b) = (op (op b (op b b)) (op (op a (op b (op b b))) (op (op b (op b b)) (op (op (op a a) b) (op b (op b b)))))) := h (op (op a a) b) (op b (op b b)) a
  have e13614 : (op (op a (op b (op b b))) (op (op b (op b b)) (op (op (op a a) b) (op b (op b b))))) = (op (op b (op b (op b b))) (op (op b (op b b)) (op (op (op a a) b) (op b (op b b))))) := hinjL (op b (op b b)) _ _ ((congrArg (fun t => op t (op (op a (op b (op b b))) (op (op b (op b b)) (op (op (op a a) b) (op b (op b b)))))) (Eq.refl (op b (op b b)))).trans ((e7546.symm.trans e7547).trans (congrArg (fun t => op t (op (op b (op b (op b b))) (op (op b (op b b)) (op (op (op a a) b) (op b (op b b)))))) (Eq.refl (op b (op b b))))))
  have e7567 : (op (op a a) b) = (op (op b (op b b)) (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op (op a a) b) (op b (op b b)))))) := h (op (op a a) b) (op b (op b b)) (op (op b b) b)
  have e13594 : (op (op a (op b (op b b))) (op (op b (op b b)) (op (op (op a a) b) (op b (op b b))))) = (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op (op a a) b) (op b (op b b))))) := hinjL (op b (op b b)) _ _ ((congrArg (fun t => op t (op (op a (op b (op b b))) (op (op b (op b b)) (op (op (op a a) b) (op b (op b b)))))) (Eq.refl (op b (op b b)))).trans ((e7546.symm.trans e7567).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op (op a a) b) (op b (op b b)))))) (Eq.refl (op b (op b b))))))
  have e20598 : (op (op (op a (op b b)) b) (op b (op b b))) = (op (op (op a a) b) (op b (op b b))) := congrArg (fun t => op t (op b (op b b))) e20592
  have e515 : b = (op b (op (op (op a (op b b)) b) (op b (op b b)))) := h b b (op a (op b b))
  have e20340 : (op (op a b) (op b (op b b))) = (op (op (op a (op b b)) b) (op b (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op b (op b b)))) (Eq.refl b)).trans ((e506.symm.trans e515).trans (congrArg (fun t => op t (op (op (op a (op b b)) b) (op b (op b b)))) (Eq.refl b))))
  have e20599 : (op (op b (op b b)) (op (op (op a a) b) (op b (op b b)))) = (op (op b (op b b)) (op (op a b) (op b (op b b)))) := congrArg (op (op b (op b b))) (e20598.symm.trans e20340.symm)
  have e20600 : (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op (op a a) b) (op b (op b b))))) = (op (op (op a b) (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b))))) := congr (congrArg op e20344.symm) e20599
  have e20601 : (op (op b (op b b)) (op (op b (op b (op b b))) (op (op b (op b b)) (op (op (op a a) b) (op b (op b b)))))) = (op (op b (op b b)) (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op a b) (op b (op b b)))))) := congrArg (op (op b (op b b))) ((((e13614.symm.trans e13594).trans e20600).trans e19168.symm).trans e19150)
  have e20602 : (op b (op (op a (op b b)) b)) = (op b (op a b)) := congrArg (op b) (((e20592.trans e7547).trans e20601).trans e1759.symm)
  have e20603 : (op (op (op (op b b) b) b) (op b (op (op a (op b b)) b))) = (op (op (op (op b b) b) b) (op b (op a b))) := congrArg (op (op (op (op b b) b) b)) e20602
  have e20604 : (op b (op (op b b) (op b (op (op a (op b b)) b)))) = (op b b) := congrArg (op b) ((((e16644.symm.trans e16624).trans e20603).trans e20410.symm).trans e18476.symm)
  have e20462 : (op (op (op b b) b) (op a (op b b))) = (op (op a b) (op a a)) := congr (congrArg op ((e10451.trans e20347).trans e1759.symm)) (e4356.trans e20412)
  have e20483 : (op (op (op a a) a) (op a (op b b))) = (op (op (op a a) a) (op a a)) := congrArg (op (op (op a a) a)) (e4356.trans e20412)
  have e20484 : (op (op a (op b b)) (op (op (op a a) a) (op a (op b b)))) = (op (op a a) (op (op (op a a) a) (op a a))) := congr (congrArg op (e4356.trans e20412)) e20483
  have e20485 : (op (op (op (op b b) b) (op a (op b b))) (op (op a (op b b)) (op (op (op a a) a) (op a (op b b))))) = (op (op (op a b) (op a a)) (op (op a a) (op (op (op a a) a) (op a a)))) := congr (congrArg op e20462) e20484
  have e6823 : (op (op a a) a) = (op (op a a) (op (op (op a b) (op a a)) (op (op a a) (op (op (op a a) a) (op a a))))) := h (op (op a a) a) (op a a) (op a b)
  have e14306 : a = (op (op (op a b) (op a a)) (op (op a a) (op (op (op a a) a) (op a a)))) := hinjL (op a a) _ _ ((congrArg (fun t => op t a) (Eq.refl (op a a))).trans (e6823.trans (congrArg (fun t => op t (op (op (op a b) (op a a)) (op (op a a) (op (op (op a a) a) (op a a))))) (Eq.refl (op a a)))))
  have e20605 : (op (op a (op b b)) (op (op (op (op b b) b) (op a (op b b))) (op (op a (op b b)) (op (op (op a a) a) (op a (op b b)))))) = (op a a) := congr (congrArg op (((e4379.trans e20604).trans e20411.symm).trans e43.symm)) (e20485.trans e14306.symm)
  have e20606 : (op (op b b) (op (op a (op b b)) (op b b))) = (op a a) := congr (congrArg op (e20411.symm.trans e43.symm)) ((((((((e20557.trans e6995).trans e20605).trans e20412.symm).trans e4356.symm).trans e4379).trans e20604).trans e20411.symm).trans e43.symm)
  have e20607 : (op (op b (op b b)) (op (op b b) (op (op a (op b b)) (op b b)))) = (op (op b (op b b)) a) := congrArg (op (op b (op b b))) ((((((e20606.trans e20412.symm).trans e4356.symm).trans e4379).trans e20604).trans e20411.symm).trans e43.symm)
  have e4466 : (op a (op b b)) = (op (op b b) (op (op a (op b b)) (op (op b b) (op (op a (op b b)) (op b b))))) := h (op a (op b b)) (op b b) a
  have e4467 : (op a (op b b)) = (op (op b b) (op (op b (op b b)) (op (op b b) (op (op a (op b b)) (op b b))))) := h (op a (op b b)) (op b b) b
  have e16560 : (op (op a (op b b)) (op (op b b) (op (op a (op b b)) (op b b)))) = (op (op b (op b b)) (op (op b b) (op (op a (op b b)) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op (op b b) (op (op a (op b b)) (op b b))))) (Eq.refl (op b b))).trans ((e4466.symm.trans e4467).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b b) (op (op a (op b b)) (op b b))))) (Eq.refl (op b b)))))
  have e4475 : (op a (op b b)) = (op (op b b) (op (op (op a (op b b)) (op b b)) (op (op b b) (op (op a (op b b)) (op b b))))) := h (op a (op b b)) (op b b) (op a (op b b))
  have e16552 : (op (op a (op b b)) (op (op b b) (op (op a (op b b)) (op b b)))) = (op (op (op a (op b b)) (op b b)) (op (op b b) (op (op a (op b b)) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op (op b b) (op (op a (op b b)) (op b b))))) (Eq.refl (op b b))).trans ((e4466.symm.trans e4475).trans (congrArg (fun t => op t (op (op (op a (op b b)) (op b b)) (op (op b b) (op (op a (op b b)) (op b b))))) (Eq.refl (op b b)))))
  have e20558 : (op (op b b) (op (op a (op b b)) (op b b))) = (op a (op (op a a) a)) := congr (congrArg op (e20411.symm.trans e43.symm)) e20557
  have e20559 : (op (op (op a (op b b)) (op b b)) (op (op b b) (op (op a (op b b)) (op b b)))) = (op (op (op a a) a) (op a (op (op a a) a))) := congr (congrArg op e20557) e20558
  have e970 : (op a a) = (op a (op (op (op a a) a) (op a (op (op a a) a)))) := h (op a a) a (op a a)
  have e19905 : a = (op (op (op a a) a) (op a (op (op a a) a))) := hinjL a _ _ ((congrArg (fun t => op t a) (Eq.refl a)).trans (e970.trans (congrArg (fun t => op t (op (op (op a a) a) (op a (op (op a a) a)))) (Eq.refl a))))
  have e20608 : (op a (op (op b (op b b)) a)) = (op a a) := congrArg (op a) ((((e20607.symm.trans e16560.symm).trans e16552).trans e20559).trans e19905.symm)
  have e20609 : (op (op (op (op b b) b) a) (op a (op (op b (op b b)) a))) = (op (op (op (op b b) b) a) (op a (op (op a a) a))) := congrArg (op (op (op (op b b) b) a)) ((e20608.trans e20606.symm).trans e20558)
  have e20610 : (op a (op (op b a) (op a (op (op b (op b b)) a)))) = (op a a) := congrArg (op a) (((e14814.symm.trans e14794).trans e20609).trans e19886.symm)
  have e20611 : (op (op (op a (op b b)) b) (op b (op b b))) = (op (op a b) a) := congr (congrArg op (((e20592.trans e7547).trans e20601).trans e1759.symm)) (((((((e6293.trans e20610).trans e20412.symm).trans e4356.symm).trans e4379).trans e20604).trans e20411.symm).trans e43.symm)
  have e20612 : (op (op b (op b b)) (op (op (op a a) b) (op b (op b b)))) = (op a (op (op a b) a)) := congr (congrArg op (((((((e6293.trans e20610).trans e20412.symm).trans e4356.symm).trans e4379).trans e20604).trans e20411.symm).trans e43.symm)) (e20598.symm.trans e20611)
  have e7745 : (op (op a b) a) = (op a (op (op b a) (op a (op (op (op a b) a) a)))) := h (op (op a b) a) a b
  have e7744 : (op (op a b) a) = (op a (op (op a a) (op a (op (op (op a b) a) a)))) := h (op (op a b) a) a a
  have e13425 : (op (op a a) (op a (op (op (op a b) a) a))) = (op (op b a) (op a (op (op (op a b) a) a))) := hinjL a _ _ ((congrArg (fun t => op t (op (op a a) (op a (op (op (op a b) a) a)))) (Eq.refl a)).trans ((e7744.symm.trans e7745).trans (congrArg (fun t => op t (op (op b a) (op a (op (op (op a b) a) a)))) (Eq.refl a))))
  have e7765 : (op (op a b) a) = (op a (op (op (op (op b b) b) a) (op a (op (op (op a b) a) a)))) := h (op (op a b) a) a (op (op b b) b)
  have e13405 : (op (op a a) (op a (op (op (op a b) a) a))) = (op (op (op (op b b) b) a) (op a (op (op (op a b) a) a))) := hinjL a _ _ ((congrArg (fun t => op t (op (op a a) (op a (op (op (op a b) a) a)))) (Eq.refl a)).trans ((e7744.symm.trans e7765).trans (congrArg (fun t => op t (op (op (op (op b b) b) a) (op a (op (op (op a b) a) a)))) (Eq.refl a))))
  have e20614 : (op b (op (op (op a a) b) (op b (op b b)))) = (op b (op (op a b) a)) := congrArg (op b) (e20598.symm.trans e20611)
  have e508 : b = (op b (op (op (op a a) b) (op b (op b b)))) := h b b (op a a)
  have e1455 : (op a b) = (op a (op (op (op a b) a) (op a (op (op a b) a)))) := h (op a b) a (op a b)
  have e19441 : b = (op (op (op a b) a) (op a (op (op a b) a))) := hinjL a _ _ ((congrArg (fun t => op t b) (Eq.refl a)).trans (e1455.trans (congrArg (fun t => op t (op (op (op a b) a) (op a (op (op a b) a)))) (Eq.refl a))))
  have e20617 : (op (op b (op (op a b) a)) (op (op (op a b) a) (op a (op (op a b) a)))) = (op b b) := congr (congrArg op (e20614.symm.trans e508.symm)) e19441.symm
  have e20618 : (op (op (op a b) a) (op (op b (op (op a b) a)) (op (op (op a b) a) (op a (op (op a b) a))))) = (op (op (op a b) a) a) := congrArg (op (op (op a b) a)) ((e20617.trans e20411.symm).trans e43.symm)
  have e353 : a = (op (op (op a b) a) (op (op b (op (op a b) a)) (op (op (op a b) a) (op a (op (op a b) a))))) := h a (op (op a b) a) b
  have e20619 : (op a (op (op (op a b) a) a)) = (op a a) := congrArg (op a) (e20618.symm.trans e353.symm)
  have e20620 : (op (op (op (op b b) b) a) (op a (op (op (op a b) a) a))) = (op (op (op (op b b) b) a) (op a (op (op a a) a))) := congrArg (op (op (op (op b b) b) a)) ((e20619.trans e20606.symm).trans e20558)
  have e20621 : (op a (op (op b a) (op a (op (op (op a b) a) a)))) = (op a a) := congrArg (op a) (((e13425.symm.trans e13405).trans e20620).trans e19886.symm)
  have e20622 : (op (op b (op b b)) (op (op (op a a) b) (op b (op b b)))) = (op a a) := congr (congrArg op (((((((e6293.trans e20610).trans e20412.symm).trans e4356.symm).trans e4379).trans e20604).trans e20411.symm).trans e43.symm)) (((((((((e20598.symm.trans e20611).trans e7745).trans e20621).trans e20412.symm).trans e4356.symm).trans e4379).trans e20604).trans e20411.symm).trans e43.symm)
  have e20623 : (op (op (op (op b b) b) a) (op a (op (op a b) a))) = (op (op (op (op b b) b) a) (op a (op (op a a) a))) := congrArg (op (op (op (op b b) b) a)) (((e20612.symm.trans e20622).trans e20606.symm).trans e20558)
  have e1473 : (op a b) = (op a (op (op (op (op b b) b) a) (op a (op (op a b) a)))) := h (op a b) a (op (op b b) b)
  have e19423 : b = (op (op (op (op b b) b) a) (op a (op (op a b) a))) := hinjL a _ _ ((congrArg (fun t => op t b) (Eq.refl a)).trans (e1473.trans (congrArg (fun t => op t (op (op (op (op b b) b) a) (op a (op (op a b) a)))) (Eq.refl a))))
  exact ((e19886.trans e20623.symm).trans e19423.symm)

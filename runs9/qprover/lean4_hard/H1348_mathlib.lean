import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op (op x0 x1) x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op (op x0 x1) x1) (op x2 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op (op x1 x0) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op (op x1 x0) x0) (op x2 x0))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op c910 (op c910 (op (op (op c900 c910) c910) (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op c910 (op (op h c910) (op c900 c910)))))) s2_4) : (op c910 (op c910 (op c910 (op (op (op c900 c910) c910) (op c900 c910))))) = (op c910 (op c910 (op c910 (op (op (op c901 c910) c910) (op c900 c910))))))).trans ((s2_3 c910 c901 c900) : (op c910 (op c910 (op c910 (op (op (op c901 c910) c910) (op c900 c910))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op (op x1 x0) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op (op x1 x0) x0) (op x2 x0))))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e40 : ∀ (x0 x2 x3 : M), (op x0 (op x0 (op (op (op (op x0 x3) x0) x0) (op x2 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op x0 (op (op (op h x0) x0) (op x2 x0)))), (e8 x0 h x2)⟩) (op x0 (op x0 (op (op (op (op x0 x3) x0) x0) (op x2 x0)))) x3 (e8 x0 (op x0 x3) x2)
  obtain ⟨d1, e41⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op x1 (op (op (op x0 x1) x1) (op x0 x1)))) := ⟨fun x0 x1 => (op x1 (op x1 (op (op (op x0 x1) x1) (op x0 x1)))), fun x0 x1 => rfl⟩
  have e43 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e41 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op x0 (op (op (op x1 x0) x0) (op x1 x0)))))).trans ((e8 x0 x1 x1) : (op x0 (op x0 (op x0 (op (op (op x1 x0) x0) (op x1 x0))))) = x1))
  have e45 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op (op x0 x1) x0) x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e40 x0 x2 x1) : (op x0 (op x0 (op (op (op (op x0 x1) x0) x0) (op x2 x0)))) = x1)
  obtain ⟨d4, e122⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x1 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e123 : ∀ (x0 x1 : M), (op x0 (op x0 (op x0 x1))) = (d4 x1 x0) := fun x0 x1 => ((e122 x1 x0).symm : (op x0 (op x0 (op x0 x1))) = (d4 x1 x0))
  have e162 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d4 (d1 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e43 x0 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op x0 (d1 x1 x0))))).trans ((e123 x0 (d1 x1 x0)) : (op x0 (op x0 (op x0 (d1 x1 x0)))) = (d4 (d1 x1 x0) x0)))
  have e170 : ∀ (x0 x1 : M), (op x0 (d4 x1 x0)) = (d4 (op x0 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e123 x0 x1).symm) : (op x0 (d4 x1 x0)) = (op x0 (op x0 (op x0 (op x0 x1))))).trans ((e123 x0 (op x0 x1)) : (op x0 (op x0 (op x0 (op x0 x1)))) = (d4 (op x0 x1) x0)))
  have e434 : ∀ (x0 x1 x2 : M), (d4 (d1 (op (op (op (op x0 x1) x0) x0) (op x2 x0)) x0) x0) = x1 := fun x0 x1 x2 => (((e162 x0 (op (op (op (op x0 x1) x0) x0) (op x2 x0))).symm : (d4 (d1 (op (op (op (op x0 x1) x0) x0) (op x2 x0)) x0) x0) = (op x0 (op x0 (op (op (op (op x0 x1) x0) x0) (op x2 x0))))).trans ((e45 x0 x1 x2) : (op x0 (op x0 (op (op (op (op x0 x1) x0) x0) (op x2 x0)))) = x1))
  have e441 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (d4 (d1 x3 x0) x0)) x0) x0) (op x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d4 (d1 h x0) x0)) (fun (h : M) => ⟨(op (op (op (op x0 h) x0) x0) (op x2 x0)), (e434 x0 h x2)⟩) (op (op (op (op x0 (d4 (d1 x3 x0) x0)) x0) x0) (op x2 x0)) x3 (e434 x0 (d4 (d1 x3 x0) x0) x2)
  have e446 : ∀ (x0 x1 x2 : M), (op (op (op (d4 x0 x1) x1) x1) (op x2 x1)) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op (d4 h x1) x1) x1) (op x2 x1))) (e43 x1 x0).symm) : (op (op (op (d4 x0 x1) x1) x1) (op x2 x1)) = (op (op (op (d4 (op x1 (d1 x0 x1)) x1) x1) x1) (op x2 x1))).trans ((congrArg (fun (h : M) => (op (op (op h x1) x1) (op x2 x1))) (e170 x1 (d1 x0 x1)).symm) : (op (op (op (d4 (op x1 (d1 x0 x1)) x1) x1) x1) (op x2 x1)) = (op (op (op (op x1 (d4 (d1 x0 x1) x1)) x1) x1) (op x2 x1)))).trans ((e441 x1 x2 x0) : (op (op (op (op x1 (d4 (d1 x0 x1) x1)) x1) x1) (op x2 x1)) = x0))
  obtain ⟨d7, e597⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (op (op (d4 x0 x1) x1) x1) := ⟨fun x0 x1 => (op (op (d4 x0 x1) x1) x1), fun x0 x1 => rfl⟩
  have e599 : ∀ (x0 x1 x2 : M), (op (d7 x0 x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x2 x1))) (e597 x0 x1)) : (op (d7 x0 x1) (op x2 x1)) = (op (op (op (d4 x0 x1) x1) x1) (op x2 x1))).trans ((e446 x0 x1 x2) : (op (op (op (d4 x0 x1) x1) x1) (op x2 x1)) = x0))
  have e637 : ∀ (x0 x1 x2 : M), (op (d7 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d7 x0 x1) h)) (e9 x2 x1).symm) : (op (d7 x0 x1) x2) = (op (d7 x0 x1) (op (i1 x2 x1) x1))).trans ((e599 x0 x1 (i1 x2 x1)) : (op (d7 x0 x1) (op (i1 x2 x1) x1)) = x0))
  have e703 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e43 (d7 x1 x0) x0).symm : x0 = (op (d7 x1 x0) (d1 x0 (d7 x1 x0)))).trans ((e637 x1 x0 (d1 x0 (d7 x1 x0))) : (op (d7 x1 x0) (d1 x0 (d7 x1 x0))) = x1))
  intro ua ub
  exact (e703 ua ua).symm.trans (e703 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op (op x0 x1) x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

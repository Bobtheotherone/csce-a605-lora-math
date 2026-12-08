import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) (op x1 x0)) (op (op (op x0 x0) x2) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) (op x1 x0)) (op (op (op x0 x0) x2) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) (op c910 c900)) = (op (op c901 c910) (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) (op x0 x1)) (op (op (op x1 x1) x2) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x0) (op x0 x1)) (op (op (op x1 x1) x2) x0))) = x1)
    have s2_4 : (op (op c900 c910) (op c910 c900)) = (op (op c901 c910) (op c910 c901)) := (hyp : (op (op c900 c910) (op c910 c900)) = (op (op c901 c910) (op c910 c901)))
    have s2_8 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) (op x0 x1)) (op h x0)))) (s2_3 (op x1 x1) x2 x0).symm) : (op x0 (op (op (op x1 x0) (op x0 x1)) (op x2 x0))) = (op x0 (op (op (op x1 x0) (op x0 x1)) (op (op (op x1 x1) (op (op (op x2 (op x1 x1)) (op (op x1 x1) x2)) (op (op (op x2 x2) x0) (op x1 x1)))) x0)))).trans ((s2_3 x0 x1 (op (op (op x2 (op x1 x1)) (op (op x1 x1) x2)) (op (op (op x2 x2) x0) (op x1 x1)))) : (op x0 (op (op (op x1 x0) (op x0 x1)) (op (op (op x1 x1) (op (op (op x2 (op x1 x1)) (op (op x1 x1) x2)) (op (op (op x2 x2) x0) (op x1 x1)))) x0))) = x1))
    have s2_9 : c900 = c901 := ((((s2_8 c910 c900 c900).symm : c900 = (op c910 (op (op (op c900 c910) (op c910 c900)) (op c900 c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c900 c910)))) s2_4) : (op c910 (op (op (op c900 c910) (op c910 c900)) (op c900 c910))) = (op c910 (op (op (op c901 c910) (op c910 c901)) (op c900 c910))))).trans ((s2_8 c910 c901 c900) : (op c910 (op (op (op c901 c910) (op c910 c901)) (op c900 c910))) = c901))
    exact (s2_9 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) (op x1 x0)) x1) x0 (e2 x1 (op (op x0 x1) (op x1 x0)))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) (op x0 x1)) (op (op (op x1 x1) x2) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x0) (op x0 x1)) (op (op (op x1 x1) x2) x0))) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) (op x1 x0)) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (op x1 (i1 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op h x1) (op x1 h)), (e6 h x1)⟩) (op (op (i1 x2 x1) x1) (op x1 (i1 x2 x1))) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x0)) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op x0 x1) (op x1 x0)) = (d1 x0 x1))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (i1 x0 x1) x1) (op x1 (i1 x0 x1)))).trans ((e7 x1 x0) : (op (op (i1 x0 x1) x1) (op x1 (i1 x0 x1))) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op (op (op x1 x1) x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op (op x1 x1) x2) x0)))) (e9 x1 x0).symm) : (op x0 (op (d1 x1 x0) (op (op (op x1 x1) x2) x0))) = (op x0 (op (op (op x1 x0) (op x0 x1)) (op (op (op x1 x1) x2) x0)))).trans ((e4 x0 x1 x2) : (op x0 (op (op (op x1 x0) (op x0 x1)) (op (op (op x1 x1) x2) x0))) = x1))
  have e18 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x0) (op (op (op (op x0 x3) (op x0 x3)) x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x0) (op (op (op h h) x2) x0)), (e17 x0 h x2)⟩) (op (d1 (op x0 x3) x0) (op (op (op (op x0 x3) (op x0 x3)) x2) x0)) x3 (e17 x0 (op x0 x3) x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1) (op (op (op x0 x0) x0) x1)) := ⟨fun x0 x1 => (op (d1 x0 x1) (op (op (op x0 x0) x0) x1)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e19 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x0) (op (op (op x1 x1) x1) x0)))).trans ((e17 x0 x1 x1) : (op x0 (op (d1 x1 x0) (op (op (op x1 x1) x1) x0))) = x1))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e19 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) x0) (op (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) x0))).trans ((e18 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) x0) (op (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) x0)) = x1))
  have e31 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (d1 x1 x0) (op h x0)))) (e17 (op x1 x1) x2 x0).symm) : (op x0 (op (d1 x1 x0) (op x2 x0))) = (op x0 (op (d1 x1 x0) (op (op (op x1 x1) (op (d1 x2 (op x1 x1)) (op (op (op x2 x2) x0) (op x1 x1)))) x0)))).trans ((e17 x0 x1 (op (d1 x2 (op x1 x1)) (op (op (op x2 x2) x0) (op x1 x1)))) : (op x0 (op (d1 x1 x0) (op (op (op x1 x1) (op (d1 x2 (op x1 x1)) (op (op (op x2 x2) x0) (op x1 x1)))) x0))) = x1))
  have e48 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x0) (op x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x0) (op x2 x0)), (e31 x0 h x2)⟩) (op (d1 (op x0 x3) x0) (op x2 x0)) x3 (e31 x0 (op x0 x3) x2)
  have e49 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0) (op x2 x0)) = x1 := fun x0 x1 x2 => ((e48 x0 x2 x1) : (op (d1 (op x0 x1) x0) (op x2 x0)) = x1)
  have e52 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (e11 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (d1 (i1 x1 x0) x0) (op x2 x0)))).trans ((e31 x0 (i1 x1 x0) x2) : (op x0 (op (d1 (i1 x1 x0) x0) (op x2 x0))) = (i1 x1 x0)))
  have e70 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 x2 (d1 (op x1 x2) x1)) := fun x0 x1 x2 => (((e22 (d1 (op x1 x2) x1) (op x0 x1)).symm : (op x0 x1) = (d2 (op (d1 (op x1 x2) x1) (op x0 x1)) (d1 (op x1 x2) x1))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x1 x2) x1))) (e49 x1 x2 x0)) : (d2 (op (d1 (op x1 x2) x1) (op x0 x1)) (d1 (op x1 x2) x1)) = (d2 x2 (d1 (op x1 x2) x1))))
  have e128 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((((e22 x0 (op x0 x1)).symm : (op x0 x1) = (d2 (op x0 (op x0 x1)) x0)).trans ((congrArg (fun (h : M) => (d2 (op x0 (op x0 x1)) h)) (e11 x0 x1).symm) : (d2 (op x0 (op x0 x1)) x0) = (d2 (op x0 (op x0 x1)) (d1 (i1 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d2 (op x0 (op x0 x1)) (d1 h x1))) (e52 x1 x0 x0).symm) : (d2 (op x0 (op x0 x1)) (d1 (i1 x0 x1) x1)) = (d2 (op x0 (op x0 x1)) (d1 (op x1 (op x0 (op x0 x1))) x1)))).trans ((e70 x2 x1 (op x0 (op x0 x1))).symm : (d2 (op x0 (op x0 x1)) (d1 (op x1 (op x0 (op x0 x1))) x1)) = (op x2 x1)))
  have e139 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2)) = x1 := fun x0 x1 x2 => (((e128 x2 (d2 x1 x2) x0).symm : (op x0 (d2 x1 x2)) = (op x2 (d2 x1 x2))).trans ((e21 x2 x1) : (op x2 (d2 x1 x2)) = x1))
  have e152 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 h)) (e70 x1 x2 x3)) : (op x0 (op x1 x2)) = (op x0 (d2 x3 (d1 (op x2 x3) x2)))).trans ((e139 x0 x3 (d1 (op x2 x3) x2)) : (op x0 (d2 x3 (d1 (op x2 x3) x2))) = x3))
  intro ua ub
  exact (e152 ua ua ua ua).symm.trans (e152 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) (op x1 x0)) (op (op (op x0 x0) x2) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

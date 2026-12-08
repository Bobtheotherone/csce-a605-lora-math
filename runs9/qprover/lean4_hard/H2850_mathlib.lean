import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x2 x1))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x2 x1))) x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x1 x0))) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 (op x1 x0))) x2)) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x2)) x0)) (s2_3 x0 x0 x1).symm) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = (op (op x0 (op (op x0 (op x0 (op (op x0 (op (op x0 (op x0 (op x0 x0))) x1)) x0))) x2)) x0)).trans ((s2_3 x0 (op x0 (op (op x0 (op x0 (op x0 x0))) x1)) x2) : (op (op x0 (op (op x0 (op x0 (op (op x0 (op (op x0 (op x0 (op x0 x0))) x1)) x0))) x2)) x0) = x2))
    have s2_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) x3)) (op x0 (op (op x0 (op x0 x1)) x2))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) h) x3)) (op x0 (op (op x0 (op x0 x1)) x2)))) (s2_6 x0 x1 x2).symm) : (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) x3)) (op x0 (op (op x0 (op x0 x1)) x2))) = (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op x0 (op (op x0 (op x0 x1)) x2)) x0)) x3)) (op x0 (op (op x0 (op x0 x1)) x2)))).trans ((s2_6 (op x0 (op (op x0 (op x0 x1)) x2)) x0 x3) : (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op x0 (op (op x0 (op x0 x1)) x2)) x0)) x3)) (op x0 (op (op x0 (op x0 x1)) x2))) = x3))
    have s2_8 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op x0 x2)) (op x0 (op (op x0 (op x0 x1)) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op h x2)) (op x0 (op (op x0 (op x0 x1)) x0)))) (s2_6 x0 x1 x0).symm) : (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op x0 x2)) (op x0 (op (op x0 (op x0 x1)) x0))) = (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op (op (op x0 (op (op x0 (op x0 x1)) x0)) x0) x2)) (op x0 (op (op x0 (op x0 x1)) x0)))).trans ((s2_7 x0 x1 x0 x2) : (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op (op (op x0 (op (op x0 (op x0 x1)) x0)) x0) x2)) (op x0 (op (op x0 (op x0 x1)) x0))) = x2))
    have s2_9 : c900 = c901 := ((((s2_8 c910 c900 c900).symm : c900 = (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c900)) (op c910 (op (op c910 (op c910 c900)) c910)))).trans ((congrArg (fun (h : M) => (op (op (op c910 (op (op c910 (op c910 c900)) c910)) h) (op c910 (op (op c910 (op c910 c900)) c910)))) s2_4) : (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c900)) (op c910 (op (op c910 (op c910 c900)) c910))) = (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c901)) (op c910 (op (op c910 (op c910 c900)) c910))))).trans ((s2_8 c910 c900 c901) : (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c901)) (op c910 (op (op c910 (op c910 c900)) c910))) = c901))
    exact (s2_9 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x1 x0))) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 (op x1 x0))) x2)) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e19 : ∀ (x0 x1 x3 : M), (op x0 (op (op x0 (op x0 (op x1 x0))) (op x3 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (op (op x0 (op x0 (op x1 x0))) h)), (e6 x0 x1 h)⟩) (op x0 (op (op x0 (op x0 (op x1 x0))) (op x3 x0))) x3 (e6 x0 x1 (op x3 x0))
  obtain ⟨d1, e20⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x1 (op x1 (op x0 x1))) x0)) := ⟨fun x0 x1 => (op x1 (op (op x1 (op x1 (op x0 x1))) x0)), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e20 x0 x1)) : (op (d1 x0 x1) x1) = (op (op x1 (op (op x1 (op x1 (op x0 x1))) x0)) x1)).trans ((e6 x1 x0 x0) : (op (op x1 (op (op x1 (op x1 (op x0 x1))) x0)) x1) = x0))
  have e23 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e20 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op x1 (op (op x1 (op x1 (op (op x0 x1) x1))) (op x0 x1)))).trans ((e19 x1 (op x0 x1) x0) : (op x1 (op (op x1 (op x1 (op (op x0 x1) x1))) (op x0 x1))) = x0))
  obtain ⟨d2, e26⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 (op x0 x1))) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 (op x0 x1))) x0), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op (op x0 (d2 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e26 x1 x0)) : (op (op x0 (d2 x1 x0)) x0) = (op (op x0 (op (op x0 (op x0 (op x1 x0))) x1)) x0)).trans ((e6 x0 x1 x1) : (op (op x0 (op (op x0 (op x0 (op x1 x0))) x1)) x0) = x1))
  have e38 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x2)) x0)) (e6 x0 x0 x1).symm) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = (op (op x0 (op (op x0 (op x0 (op (op x0 (op (op x0 (op x0 (op x0 x0))) x1)) x0))) x2)) x0)).trans ((e6 x0 (op x0 (op (op x0 (op x0 (op x0 x0))) x1)) x2) : (op (op x0 (op (op x0 (op x0 (op (op x0 (op (op x0 (op x0 (op x0 x0))) x1)) x0))) x2)) x0) = x2))
  have e52 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e23 (op x0 (d2 x1 x0)) x0).symm : (op x0 (d2 x1 x0)) = (d1 (op (op x0 (d2 x1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e28 x0 x1)) : (d1 (op (op x0 (d2 x1 x0)) x0) x0) = (d1 x1 x0)))
  have e188 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) x2)) x0)) (e7 x0 x1).symm) : (op (op x0 (op (op x0 x1) x2)) x0) = (op (op x0 (op (op x0 (op x0 (i1 x1 x0))) x2)) x0)).trans ((e38 x0 (i1 x1 x0) x2) : (op (op x0 (op (op x0 (op x0 (i1 x1 x0))) x2)) x0) = x2))
  have e234 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e188 x0 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op (op x0 (op (op x0 x0) x1)) x0)) x0)).trans ((e188 x0 (op (op x0 x0) x1) x0) : (op (op x0 (op (op x0 (op (op x0 x0) x1)) x0)) x0) = x0))
  have e301 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e22 x0 x1).symm : x0 = (op (d1 x0 x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e52 x1 x0).symm) : (op (d1 x0 x1) x1) = (op (op x1 (d2 x0 x1)) x1))).trans ((e234 x1 (d2 x0 x1)) : (op (op x1 (d2 x0 x1)) x1) = x1))
  intro ua ub
  exact (e301 ua ua).symm.trans (e301 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x2 x1))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

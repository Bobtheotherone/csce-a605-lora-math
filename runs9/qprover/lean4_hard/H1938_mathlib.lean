import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op (op x0 (op (op (op x2 x3) (op x1 x0)) x1)) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op (op x0 (op (op (op x2 x3) (op x1 x0)) x1)) x1)) := e0
  have j2 : ∀ (c910 c911 c912 c900 c901 : M), (op c900 (op (op (op c911 c912) (op c910 c900)) c910)) = (op c901 (op (op (op c911 c912) (op c910 c901)) c910)) → c900 = c901 := by
    intro c910 c911 c912 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op (op x1 (op (op (op x2 x3) (op x0 x1)) x0)) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 x0) (op (op x1 (op (op (op x2 x3) (op x0 x1)) x0)) x0)) = x1)
    have s2_4 : (op c900 (op (op (op c911 c912) (op c910 c900)) c910)) = (op c901 (op (op (op c911 c912) (op c910 c901)) c910)) := (hyp : (op c900 (op (op (op c911 c912) (op c910 c900)) c910)) = (op c901 (op (op (op c911 c912) (op c910 c901)) c910)))
    have s2_5 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op (op x2 (op x0 x1)) x0)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op x1 (op (op h (op x0 x1)) x0)) x0))) (s2_3 x0 x2 x0 x0).symm) : (op (op x0 x0) (op (op x1 (op (op x2 (op x0 x1)) x0)) x0)) = (op (op x0 x0) (op (op x1 (op (op (op (op x0 x0) (op (op x2 (op (op (op x0 x0) (op x0 x2)) x0)) x0)) (op x0 x1)) x0)) x0))).trans ((s2_3 x0 x1 (op x0 x0) (op (op x2 (op (op (op x0 x0) (op x0 x2)) x0)) x0)) : (op (op x0 x0) (op (op x1 (op (op (op (op x0 x0) (op (op x2 (op (op (op x0 x0) (op x0 x2)) x0)) x0)) (op x0 x1)) x0)) x0)) = x1))
    have s2_7 : c900 = c901 := ((((s2_5 c910 c900 (op c911 c912)).symm : c900 = (op (op c910 c910) (op (op c900 (op (op (op c911 c912) (op c910 c900)) c910)) c910))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op h c910))) s2_4) : (op (op c910 c910) (op (op c900 (op (op (op c911 c912) (op c910 c900)) c910)) c910)) = (op (op c910 c910) (op (op c901 (op (op (op c911 c912) (op c910 c901)) c910)) c910)))).trans ((s2_5 c910 c901 (op c911 c912)) : (op (op c910 c910) (op (op c901 (op (op (op c911 c912) (op c910 c901)) c910)) c910)) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M → M, ∀ (x1 x2 x3 x4 : M), (op (i1 x4 x1 x2 x3) (op (op (op x2 x3) (op x1 (i1 x4 x1 x2 x3))) x1)) = x4 :=
    ⟨fun x4 x1 x2 x3 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op (op x2 x3) (op x1 x0)) x1))) (fun a b h => j2 x1 x2 x3 a b h) x4), fun x1 x2 x3 x4 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op (op x2 x3) (op x1 x0)) x1))) (fun a b h => j2 x1 x2 x3 a b h) x4)⟩
  have e3 : ∀ (x0 x1 x2 x3 : M), (i1 (op x0 (op (op (op x2 x3) (op x1 x0)) x1)) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => j2 x1 x2 x3 (i1 (op x0 (op (op (op x2 x3) (op x1 x0)) x1)) x1 x2 x3) x0 (e2 x1 x2 x3 (op x0 (op (op (op x2 x3) (op x1 x0)) x1)))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op (op x1 (op (op (op x2 x3) (op x0 x1)) x0)) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 x0) (op (op x1 (op (op (op x2 x3) (op x0 x1)) x0)) x0)) = x1)
  have e6 : ∀ (x0 x1 x2 x3 : M), (i1 (op x0 (op (op (op x1 x2) (op x3 x0)) x3)) x3 x1 x2) = x0 := fun x0 x1 x2 x3 => ((e3 x0 x3 x1 x2) : (i1 (op x0 (op (op (op x1 x2) (op x3 x0)) x3)) x3 x1 x2) = x0)
  have e7 : ∀ (x1 x2 x3 x4 : M), (op (i1 x4 x3 x1 x2) (op (op (op x1 x2) (op x3 (i1 x4 x3 x1 x2))) x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (i1 h x3 x1 x2)) (fun (h : M) => ⟨(op h (op (op (op x1 x2) (op x3 h)) x3)), (e6 h x1 x2 x3)⟩) (op (i1 x4 x3 x1 x2) (op (op (op x1 x2) (op x3 (i1 x4 x3 x1 x2))) x3)) x4 (e6 (i1 x4 x3 x1 x2) x1 x2 x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M → M, ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (op x0 (op (op (op x1 x2) (op x3 x0)) x3)) := ⟨fun x0 x1 x2 x3 => (op x0 (op (op (op x1 x2) (op x3 x0)) x3)), fun x0 x1 x2 x3 => rfl⟩
  have e9 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op (op x1 x2) (op x3 x0)) x3)) = (d1 x0 x1 x2 x3) := fun x0 x1 x2 x3 => ((e8 x0 x1 x2 x3).symm : (op x0 (op (op (op x1 x2) (op x3 x0)) x3)) = (d1 x0 x1 x2 x3))
  have e11 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2 x3) x2 x3 x1) = x0 := fun x0 x1 x2 x3 => (((e8 (i1 x0 x1 x2 x3) x2 x3 x1) : (d1 (i1 x0 x1 x2 x3) x2 x3 x1) = (op (i1 x0 x1 x2 x3) (op (op (op x2 x3) (op x1 (i1 x0 x1 x2 x3))) x1))).trans ((e7 x2 x3 x1 x0) : (op (i1 x0 x1 x2 x3) (op (op (op x2 x3) (op x1 (i1 x0 x1 x2 x3))) x1)) = x0))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op (d1 x1 x2 x3 x0) x0)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h x0))) (e9 x1 x2 x3 x0).symm) : (op (op x0 x0) (op (d1 x1 x2 x3 x0) x0)) = (op (op x0 x0) (op (op x1 (op (op (op x2 x3) (op x0 x1)) x0)) x0))).trans ((e4 x0 x1 x2 x3) : (op (op x0 x0) (op (op x1 (op (op (op x2 x3) (op x0 x1)) x0)) x0)) = x1))
  have e18 : ∀ (x0 x2 x3 x4 : M), (op (d1 (op (op x0 x0) x4) x2 x3 x0) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (d1 h x2 x3 x0) x0), (e17 x0 h x2 x3)⟩) (op (d1 (op (op x0 x0) x4) x2 x3 x0) x0) x4 (e17 x0 (op (op x0 x0) x4) x2 x3)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d1 x0 x0 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => ((e19 x0 x1).symm : (op (d1 x0 x0 x0 x1) x1) = (d2 x0 x1))
  have e21 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e19 x1 x0)) : (op (op x0 x0) (d2 x1 x0)) = (op (op x0 x0) (op (d1 x1 x1 x1 x0) x0))).trans ((e17 x0 x1 x1 x1) : (op (op x0 x0) (op (d1 x1 x1 x1 x0) x0)) = x1))
  have e22 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e19 (op (op x0 x0) x1) x0) : (d2 (op (op x0 x0) x1) x0) = (op (d1 (op (op x0 x0) x1) (op (op x0 x0) x1) (op (op x0 x0) x1) x0) x0)).trans ((e18 x0 (op (op x0 x0) x1) (op (op x0 x0) x1) x1) : (op (d1 (op (op x0 x0) x1) (op (op x0 x0) x1) (op (op x0 x0) x1) x0) x0) = x1))
  have e24 : ∀ (x0 x2 x3 x4 : M), (d1 (op (op x0 x0) (op x4 x0)) x2 x3 x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op x0 x0) (op h x0))) (fun (h : M) => ⟨(d1 h x2 x3 x0), (e17 x0 h x2 x3)⟩) (d1 (op (op x0 x0) (op x4 x0)) x2 x3 x0) x4 (e17 x0 (op (op x0 x0) (op x4 x0)) x2 x3)
  have e25 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 x0) (op x1 x0)) x2 x3 x0) = x1 := fun x0 x1 x2 x3 => ((e24 x0 x2 x3 x1) : (d1 (op (op x0 x0) (op x1 x0)) x2 x3 x0) = x1)
  have e26 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2 x3) = (op (op x1 x1) (op x0 x1)) := fun x0 x1 x2 x3 => (((e17 x1 (i1 x0 x1 x2 x3) x2 x3).symm : (i1 x0 x1 x2 x3) = (op (op x1 x1) (op (d1 (i1 x0 x1 x2 x3) x2 x3 x1) x1))).trans ((congrArg (fun (h : M) => (op (op x1 x1) (op h x1))) (e11 x0 x1 x2 x3)) : (op (op x1 x1) (op (d1 (i1 x0 x1 x2 x3) x2 x3 x1) x1)) = (op (op x1 x1) (op x0 x1))))
  have e35 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 x1 x2 x3) x3) = (d2 x0 x3) := fun x0 x1 x2 x3 => (((e22 x3 (op (d1 x0 x1 x2 x3) x3)).symm : (op (d1 x0 x1 x2 x3) x3) = (d2 (op (op x3 x3) (op (d1 x0 x1 x2 x3) x3)) x3)).trans ((congrArg (fun (h : M) => (d2 h x3)) (e17 x3 x0 x1 x2)) : (d2 (op (op x3 x3) (op (d1 x0 x1 x2 x3) x3)) x3) = (d2 x0 x3)))
  have e48 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x0 x0 x1) = (d1 x0 x2 x3 x1) := fun x0 x1 x2 x3 => ((((e25 x1 (d1 x0 x0 x0 x1) x2 x3).symm : (d1 x0 x0 x0 x1) = (d1 (op (op x1 x1) (op (d1 x0 x0 x0 x1) x1)) x2 x3 x1)).trans ((congrArg (fun (h : M) => (d1 (op (op x1 x1) h) x2 x3 x1)) (e20 x0 x1)) : (d1 (op (op x1 x1) (op (d1 x0 x0 x0 x1) x1)) x2 x3 x1) = (d1 (op (op x1 x1) (d2 x0 x1)) x2 x3 x1))).trans ((congrArg (fun (h : M) => (d1 h x2 x3 x1)) (e21 x1 x0)) : (d1 (op (op x1 x1) (d2 x0 x1)) x2 x3 x1) = (d1 x0 x2 x3 x1)))
  have e62 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x0 x0 x1) = (op x0 (op (i1 x1 x0 x2 x3) x1)) := fun x0 x1 x2 x3 => (((e9 x0 x0 x0 x1).symm : (d1 x0 x0 x0 x1) = (op x0 (op (op (op x0 x0) (op x1 x0)) x1))).trans ((congrArg (fun (h : M) => (op x0 (op h x1))) (e26 x1 x0 x2 x3).symm) : (op x0 (op (op (op x0 x0) (op x1 x0)) x1)) = (op x0 (op (i1 x1 x0 x2 x3) x1))))
  have e439 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (i1 x1 x0 x2 x3) x1)) x1) = (d2 x0 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h x1)) (e62 x0 x1 x2 x3).symm) : (op (op x0 (op (i1 x1 x0 x2 x3) x1)) x1) = (op (d1 x0 x0 x0 x1) x1)).trans ((e35 x0 x0 x0 x1) : (op (d1 x0 x0 x0 x1) x1) = (d2 x0 x1)))
  have e562 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x0 x1) = (op x0 (op (d2 x2 (op x1 x0)) x1)) := fun x0 x1 x2 => ((((e48 x0 x1 x2 (op (i1 (op x1 x0) x2 x0 x0) (op x1 x0))) : (d1 x0 x0 x0 x1) = (d1 x0 x2 (op (i1 (op x1 x0) x2 x0 x0) (op x1 x0)) x1)).trans ((e9 x0 x2 (op (i1 (op x1 x0) x2 x0 x0) (op x1 x0)) x1).symm : (d1 x0 x2 (op (i1 (op x1 x0) x2 x0 x0) (op x1 x0)) x1) = (op x0 (op (op (op x2 (op (i1 (op x1 x0) x2 x0 x0) (op x1 x0))) (op x1 x0)) x1)))).trans ((congrArg (fun (h : M) => (op x0 (op h x1))) (e439 x2 (op x1 x0) x0 x0)) : (op x0 (op (op (op x2 (op (i1 (op x1 x0) x2 x0 x0) (op x1 x0))) (op x1 x0)) x1)) = (op x0 (op (d2 x2 (op x1 x0)) x1))))
  have e735 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d1 x0 x0 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x2))) (e22 (op x2 x0) x1).symm) : (op x0 (op x1 x2)) = (op x0 (op (d2 (op (op (op x2 x0) (op x2 x0)) x1) (op x2 x0)) x2))).trans ((e562 x0 x2 (op (op (op x2 x0) (op x2 x0)) x1)).symm : (op x0 (op (d2 (op (op (op x2 x0) (op x2 x0)) x1) (op x2 x0)) x2)) = (d1 x0 x0 x0 x2)))
  have e776 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 (op x0 x0) (op x0 x0) (op x0 x0) x0) x1 x2 x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2 x0)) (e735 (op x0 x0) x3 x0).symm) : (d1 (d1 (op x0 x0) (op x0 x0) (op x0 x0) x0) x1 x2 x0) = (d1 (op (op x0 x0) (op x3 x0)) x1 x2 x0)).trans ((e25 x0 x3 x1 x2) : (d1 (op (op x0 x0) (op x3 x0)) x1 x2 x0) = x3))
  intro ua ub
  exact (e776 ua ua ua ua).symm.trans (e776 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op (op x0 (op (op (op x2 x3) (op x1 x0)) x1)) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

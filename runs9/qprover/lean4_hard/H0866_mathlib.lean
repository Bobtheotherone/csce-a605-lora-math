import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x0)) x1) x0) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x0)) x1) x0) (op x1 x3)) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 (op c911 c900)) c910) c900) = (op (op (op c910 (op c911 c901)) c910) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x1 x2)) x0) x2) (op x0 x3)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 (op x1 x2)) x0) x2) (op x0 x3)) x0) = x2)
    have s2_4 : (op (op (op c910 (op c911 c900)) c910) c900) = (op (op (op c910 (op c911 c901)) c910) c901) := (hyp : (op (op (op c910 (op c911 c900)) c910) c900) = (op (op (op c910 (op c911 c901)) c910) c901))
    have s2_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) x0) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 h) x0) x2) (op x0 x3)) x0)) (s2_3 x2 x0 x1 x0).symm) : (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) x0) = (op (op (op (op (op x0 (op (op (op (op (op x2 (op x0 x1)) x2) x1) (op x2 x0)) x2)) x0) x2) (op x0 x3)) x0)).trans ((s2_3 x0 (op (op (op (op x2 (op x0 x1)) x2) x1) (op x2 x0)) x2 x3) : (op (op (op (op (op x0 (op (op (op (op (op x2 (op x0 x1)) x2) x1) (op x2 x0)) x2)) x0) x2) (op x0 x3)) x0) = x2))
    have s2_6 : c900 = c901 := ((((s2_5 c910 (op c911 c900) c900 c900).symm : c900 = (op (op (op (op (op c910 (op c911 c900)) c910) c900) (op c910 c900)) c910)).trans ((congrArg (fun (h : M) => (op (op h (op c910 c900)) c910)) s2_4) : (op (op (op (op (op c910 (op c911 c900)) c910) c900) (op c910 c900)) c910) = (op (op (op (op (op c910 (op c911 c901)) c910) c901) (op c910 c900)) c910))).trans ((s2_5 c910 (op c911 c901) c901 c900) : (op (op (op (op (op c910 (op c911 c901)) c910) c901) (op c910 c900)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 (op x2 (i1 x3 x1 x2))) x1) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 (op x2 x0)) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 (op x2 x0)) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 (op x2 x0)) x1) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 (op x2 x0)) x1) x0) x1 x2) x0 (e2 x1 x2 (op (op (op x1 (op x2 x0)) x1) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x1 x2)) x0) x2) (op x0 x3)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 (op x1 x2)) x0) x2) (op x0 x3)) x0) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 (op x1 x2)) x0) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op (op x0 (op x1 x2)) x0) x2) x0 x1) = x2)
  have e7 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x1 (i1 x3 x0 x1))) x0) (i1 x3 x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 (op x1 h)) x0) h), (e6 x0 x1 h)⟩) (op (op (op x0 (op x1 (i1 x3 x0 x1))) x0) (i1 x3 x0 x1)) x3 (e6 x0 x1 (i1 x3 x0 x1))
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 (op x2 x0)) x1) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 (op x2 x0)) x1) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x0) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e8 x2 x0 x1).symm : (op (op (op x0 (op x1 x2)) x0) x2) = (d1 x2 x0 x1))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op x1 (op x2 (i1 x0 x1 x2))) x1) (i1 x0 x1 x2))).trans ((e7 x1 x2 x0) : (op (op (op x1 (op x2 (i1 x0 x1 x2))) x1) (i1 x0 x1 x2)) = x0))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 x1 x2) (op x1 x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 x3)) x1)) (e9 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) (op x1 x3)) x1) = (op (op (op (op (op x1 (op x2 x0)) x1) x0) (op x1 x3)) x1)).trans ((e4 x1 x2 x0 x3) : (op (op (op (op (op x1 (op x2 x0)) x1) x0) (op x1 x3)) x1) = x0))
  have e17 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op x4 x1) x1 x2) (op x1 x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) (op x1 x3)), (e16 h x1 x2 x3)⟩) (op (d1 (op x4 x1) x1 x2) (op x1 x3)) x4 (e16 (op x4 x1) x1 x2 x3)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e18 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) (op x1 x0)) x1)).trans ((e16 x0 x1 x0 x0) : (op (op (d1 x0 x1 x0) (op x1 x0)) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e18 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) (op x1 (op x0 x1)))).trans ((e17 x1 (op x0 x1) (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) (op x1 (op x0 x1))) = x0))
  have e22 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 x1) x1 x2) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => ((e17 x1 x2 x3 x0) : (op (d1 (op x0 x1) x1 x2) (op x1 x3)) = x0)
  have e23 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op x4 (op x1 x3)) x1) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x1 x3)) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e16 h x1 x2 x3)⟩) (d1 (op (op x4 (op x1 x3)) x1) x1 x2) x4 (e16 (op (op x4 (op x1 x3)) x1) x1 x2 x3)
  have e24 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 (op x1 x2)) x1) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e23 x1 x3 x2 x0) : (d1 (op (op x0 (op x1 x2)) x1) x1 x3) = x0)
  have e25 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2) = (op (op x0 (op x1 x3)) x1) := fun x0 x1 x2 x3 => (((e16 (i1 x0 x1 x2) x1 x2 x3).symm : (i1 x0 x1 x2) = (op (op (d1 (i1 x0 x1 x2) x1 x2) (op x1 x3)) x1)).trans ((congrArg (fun (h : M) => (op (op h (op x1 x3)) x1)) (e11 x0 x1 x2)) : (op (op (d1 (i1 x0 x1 x2) x1 x2) (op x1 x3)) x1) = (op (op x0 (op x1 x3)) x1)))
  have e63 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x0 x1 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) (op x1 x0)) x1) x1 x2)).trans ((e24 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (op (d1 x0 x1 x3) (op x1 x0)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e72 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e24 x0 x1 x3 x0).symm) : (op x0 (op x1 x2)) = (op (d1 (op (op x0 (op x1 x3)) x1) x1 x0) (op x1 x2))).trans ((e22 (op x0 (op x1 x3)) x1 x0 x2) : (op (d1 (op (op x0 (op x1 x3)) x1) x1 x0) (op x1 x2)) = (op x0 (op x1 x3))))
  have e74 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e63 (i1 x0 x1 x2) x1 x2 x3).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d1 (i1 x0 x1 x2) x1 x2)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = x0))
  have e90 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (d2 x1 x2) x3)) = (op x0 x1) := fun x0 x1 x2 x3 => (((e72 x0 (d2 x1 x2) x2 x3).symm : (op x0 (op (d2 x1 x2) x3)) = (op x0 (op (d2 x1 x2) x2))).trans ((congrArg (fun (h : M) => (op x0 h)) (e20 x1 x2)) : (op x0 (op (d2 x1 x2) x2)) = (op x0 x1)))
  have e172 : ∀ (x0 x1 x2 : M), (op (i1 x0 x0 x1) x2) = (d1 x2 x0 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e25 x0 x0 x1 x2)) : (op (i1 x0 x0 x1) x2) = (op (op (op x0 (op x0 x2)) x0) x2)).trans ((e9 x0 x0 x2) : (op (op (op x0 (op x0 x2)) x0) x2) = (d1 x2 x0 x0)))
  have e203 : ∀ (x0 x1 x2 : M), (i1 x0 x0 x1) = (d2 (d1 x2 x0 x0) x2) := fun x0 x1 x2 => (((e21 (i1 x0 x0 x1) x2).symm : (i1 x0 x0 x1) = (d2 (op (i1 x0 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e172 x0 x1 x2)) : (d2 (op (i1 x0 x0 x1) x2) x2) = (d2 (d1 x2 x0 x0) x2)))
  have e223 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x0 x1) = (d2 x2 (i1 x2 x0 x3)) := fun x0 x1 x2 x3 => (((e203 x0 x1 (i1 x2 x0 x3)) : (i1 x0 x0 x1) = (d2 (d1 (i1 x2 x0 x3) x0 x0) (i1 x2 x0 x3))).trans ((congrArg (fun (h : M) => (d2 h (i1 x2 x0 x3))) (e74 x2 x0 x3 x0)) : (d2 (d1 (i1 x2 x0 x3) x0 x0) (i1 x2 x0 x3)) = (d2 x2 (i1 x2 x0 x3))))
  have e268 : ∀ (x0 x1 x2 x3 : M), (op x0 x1) = (op x0 (d1 x2 x3 x3)) := fun x0 x1 x2 x3 => ((((e90 x0 x1 (i1 x1 x3 x0) x2).symm : (op x0 x1) = (op x0 (op (d2 x1 (i1 x1 x3 x0)) x2))).trans ((congrArg (fun (h : M) => (op x0 (op h x2))) (e223 x3 x0 x1 x0).symm) : (op x0 (op (d2 x1 (i1 x1 x3 x0)) x2)) = (op x0 (op (i1 x3 x3 x0) x2)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e172 x3 x0 x2)) : (op x0 (op (i1 x3 x3 x0) x2)) = (op x0 (d1 x2 x3 x3))))
  have e302 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e24 x1 x0 x0 x0).symm) : (op x0 x1) = (op x0 (d1 (op (op x1 (op x0 x0)) x0) x0 x0))).trans ((e268 x0 x2 (op (op x1 (op x0 x0)) x0) x0).symm : (op x0 (d1 (op (op x1 (op x0 x0)) x0) x0 x0)) = (op x0 x2)))
  have e325 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e302 (d2 x0 x1) x1 x2).symm : (op (d2 x0 x1) x2) = (op (d2 x0 x1) x1)).trans ((e20 x0 x1) : (op (d2 x0 x1) x1) = x0))
  have e348 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = x2 := fun x0 x1 x2 => ((((e172 x1 x0 x0).symm : (d1 x0 x1 x1) = (op (i1 x1 x1 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e223 x1 x0 x2 x0)) : (op (i1 x1 x1 x0) x0) = (op (d2 x2 (i1 x2 x1 x0)) x0))).trans ((e325 x2 (i1 x2 x1 x0) x0) : (op (d2 x2 (i1 x2 x1 x0)) x0) = x2))
  intro ua ub
  exact (e348 ua ua ua).symm.trans (e348 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x0)) x1) x0) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

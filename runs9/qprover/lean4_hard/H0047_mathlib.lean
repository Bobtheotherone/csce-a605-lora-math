import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 x3)) (op (op x1 x0) x1)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 x3)) (op (op x1 x0) x1)) (op x1 x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) (op (op x0 x3) x0)) (op x0 x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 x2)) (op (op x0 x3) x0)) (op x0 x3)) x0) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op c910 (op c900 c900)) (op (op c910 c900) c910)) (op c910 c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c900 c900)) (op h c910)) (op c910 c900)) c910)) s2_4) : (op (op (op (op c910 (op c900 c900)) (op (op c910 c900) c910)) (op c910 c900)) c910) = (op (op (op (op c910 (op c900 c900)) (op (op c910 c901) c910)) (op c910 c900)) c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c900 c900)) (op (op c910 c901) c910)) h) c910)) s2_4) : (op (op (op (op c910 (op c900 c900)) (op (op c910 c901) c910)) (op c910 c900)) c910) = (op (op (op (op c910 (op c900 c900)) (op (op c910 c901) c910)) (op c910 c901)) c910))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op (op c910 (op c900 c900)) (op (op c910 c901) c910)) (op c910 c901)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) (op (op x0 x3) x0)) (op x0 x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 x2)) (op (op x0 x3) x0)) (op x0 x3)) x0) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op (op x0 x2) x0)) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op (op x0 x2) x0)) (op x0 x2)) x0)) (s4_6 x0 x1).symm) : (op (op (op (op x0 x1) (op (op x0 x2) x0)) (op x0 x2)) x0) = (op (op (op (op x0 (op x0 (i1 x1 x0))) (op (op x0 x2) x0)) (op x0 x2)) x0)).trans ((s4_5 x0 x0 (i1 x1 x0) x2) : (op (op (op (op x0 (op x0 (i1 x1 x0))) (op (op x0 x2) x0)) (op x0 x2)) x0) = x2))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) x1)) (op x1 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op (op x1 x2) x1)) (op x1 x2)) x1)) (s4_6 x1 x0).symm) : (op (op (op x0 (op (op x1 x2) x1)) (op x1 x2)) x1) = (op (op (op (op x1 (i1 x0 x1)) (op (op x1 x2) x1)) (op x1 x2)) x1)).trans ((s4_10 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op (op x1 x2) x1)) (op x1 x2)) x1) = x2))
    have s4_25 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (s4_15 x0 (op x0 x1) x0).symm) : (op x0 x0) = (op (op (op (op x0 (op (op (op x0 x1) x0) (op x0 x1))) (op (op x0 x1) x0)) (op x0 x1)) x0)).trans ((s4_15 (op x0 (op (op (op x0 x1) x0) (op x0 x1))) x0 x1) : (op (op (op (op x0 (op (op (op x0 x1) x0) (op x0 x1))) (op (op x0 x1) x0)) (op x0 x1)) x0) = x1))
    exact (((s4_25 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_25 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 x1) x0) x1) x0 (e4 x1 (op (op x0 x1) x0))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) (op (op x0 x3) x0)) (op x0 x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 x2)) (op (op x0 x3) x0)) (op x0 x3)) x0) = x3)
  have e9 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e11 : ∀ (x0 x1 : M), (op (op (i2 x0 x1) x1) (i2 x0 x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (op (i2 x0 x1) x1) (i2 x0 x1)) = x0)
  have e12 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x0) x1) = x0)
  have e71 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 (op x1 x2)) (op (op x0 (op x4 x0)) x0)) (op x0 (op x4 x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op x1 x2)) (op (op x0 h) x0)) (op x0 h)), (e8 x0 x1 x2 h)⟩) (op (op (op x0 (op x1 x2)) (op (op x0 (op x4 x0)) x0)) (op x0 (op x4 x0))) x4 (e8 x0 x1 x2 (op x4 x0))
  obtain ⟨d1, e72⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x0 x0)) (op (op x1 x0) x1)) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op x1 (op x0 x0)) (op (op x1 x0) x1)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e74 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e72 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 (op x0 x0)) (op (op x1 x0) x1)) (op x1 x0)) x1)).trans ((e8 x1 x0 x0 x0) : (op (op (op (op x1 (op x0 x0)) (op (op x1 x0) x1)) (op x1 x0)) x1) = x0))
  have e76 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op (op x0 (op x3 x0)) x0)) (op x0 (op x3 x0))) = x3 := fun x0 x1 x2 x3 => ((e71 x0 x1 x2 x3) : (op (op (op x0 (op x1 x2)) (op (op x0 (op x3 x0)) x0)) (op x0 (op x3 x0))) = x3)
  have e77 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op (op x0 x2) x0)) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op (op x0 x2) x0)) (op x0 x2)) x0)) (e9 x0 x1).symm) : (op (op (op (op x0 x1) (op (op x0 x2) x0)) (op x0 x2)) x0) = (op (op (op (op x0 (op x0 (i1 x1 x0))) (op (op x0 x2) x0)) (op x0 x2)) x0)).trans ((e8 x0 x0 (i1 x1 x0) x2) : (op (op (op (op x0 (op x0 (i1 x1 x0))) (op (op x0 x2) x0)) (op x0 x2)) x0) = x2))
  have e162 : ∀ (x0 x1 : M), (i2 x0 (op (op x1 (op x0 x1)) x1)) = (op x1 (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (op (op x1 (op x0 x1)) x1))) (e76 x1 x0 x1 x0).symm) : (i2 x0 (op (op x1 (op x0 x1)) x1)) = (i2 (op (op (op x1 (op x0 x1)) (op (op x1 (op x0 x1)) x1)) (op x1 (op x0 x1))) (op (op x1 (op x0 x1)) x1))).trans ((e12 (op x1 (op x0 x1)) (op (op x1 (op x0 x1)) x1)) : (i2 (op (op (op x1 (op x0 x1)) (op (op x1 (op x0 x1)) x1)) (op x1 (op x0 x1))) (op (op x1 (op x0 x1)) x1)) = (op x1 (op x0 x1))))
  have e187 : ∀ (x0 x1 : M), (i2 (d1 x0 x1) (op (op x1 x0) x1)) = (op x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (i2 (d1 x0 x1) (op (op x1 h) x1))) (e74 x0 x1).symm) : (i2 (d1 x0 x1) (op (op x1 x0) x1)) = (i2 (d1 x0 x1) (op (op x1 (op (d1 x0 x1) x1)) x1))).trans ((e162 (d1 x0 x1) x1) : (i2 (d1 x0 x1) (op (op x1 (op (d1 x0 x1) x1)) x1)) = (op x1 (op (d1 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e74 x0 x1)) : (op x1 (op (d1 x0 x1) x1)) = (op x1 x0)))
  have e196 : ∀ (x0 x1 : M), (i2 (d1 (i1 x0 x1) x1) (op x0 x1)) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i2 (d1 (i1 x0 x1) x1) (op h x1))) (e9 x1 x0).symm) : (i2 (d1 (i1 x0 x1) x1) (op x0 x1)) = (i2 (d1 (i1 x0 x1) x1) (op (op x1 (i1 x0 x1)) x1))).trans ((e187 (i1 x0 x1) x1) : (i2 (d1 (i1 x0 x1) x1) (op (op x1 (i1 x0 x1)) x1)) = (op x1 (i1 x0 x1)))).trans ((e9 x1 x0) : (op x1 (i1 x0 x1)) = x0))
  have e217 : ∀ (x0 x1 : M), (i2 (d1 (i1 x0 (i1 x1 x0)) (i1 x1 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (d1 (i1 x0 (i1 x1 x0)) (i1 x1 x0)) h)) (e9 x0 x1).symm) : (i2 (d1 (i1 x0 (i1 x1 x0)) (i1 x1 x0)) x1) = (i2 (d1 (i1 x0 (i1 x1 x0)) (i1 x1 x0)) (op x0 (i1 x1 x0)))).trans ((e196 x0 (i1 x1 x0)) : (i2 (d1 (i1 x0 (i1 x1 x0)) (i1 x1 x0)) (op x0 (i1 x1 x0))) = x0))
  obtain ⟨d2, e288⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (i1 x0 (i1 x1 x0)) (i1 x1 x0)) := ⟨fun x0 x1 => (d1 (i1 x0 (i1 x1 x0)) (i1 x1 x0)), fun x0 x1 => rfl⟩
  have e290 : ∀ (x0 x1 : M), (i2 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e288 x0 x1)) : (i2 (d2 x0 x1) x1) = (i2 (d1 (i1 x0 (i1 x1 x0)) (i1 x1 x0)) x1)).trans ((e217 x0 x1) : (i2 (d1 (i1 x0 (i1 x1 x0)) (i1 x1 x0)) x1) = x0))
  have e304 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d2 x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e290 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 x1) (i2 (d2 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op (op h x1) (i2 (d2 x0 x1) x1))) (e290 x0 x1).symm) : (op (op x0 x1) (i2 (d2 x0 x1) x1)) = (op (op (i2 (d2 x0 x1) x1) x1) (i2 (d2 x0 x1) x1)))).trans ((e11 (d2 x0 x1) x1) : (op (op (i2 (d2 x0 x1) x1) x1) (i2 (d2 x0 x1) x1)) = (d2 x0 x1)))
  have e3660 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (d2 x0 x2)) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) h) (op x0 x2)) x0)) (e304 x0 x2).symm) : (op (op (op (op x0 x1) (d2 x0 x2)) (op x0 x2)) x0) = (op (op (op (op x0 x1) (op (op x0 x2) x0)) (op x0 x2)) x0)).trans ((e77 x0 x1 x2) : (op (op (op (op x0 x1) (op (op x0 x2) x0)) (op x0 x2)) x0) = x2))
  have e3663 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d2 x1 x2)) (op x1 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (d2 x1 x2)) (op x1 x2)) x1)) (e9 x1 x0).symm) : (op (op (op x0 (d2 x1 x2)) (op x1 x2)) x1) = (op (op (op (op x1 (i1 x0 x1)) (d2 x1 x2)) (op x1 x2)) x1)).trans ((e3660 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (d2 x1 x2)) (op x1 x2)) x1) = x2))
  have e3872 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (e74 x0 (d2 x1 x2)).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (op (d1 x0 (d2 x1 x2)) (d2 x1 x2)) (op x1 x2)) x1)).trans ((e3663 (d1 x0 (d2 x1 x2)) x1 x2) : (op (op (op (d1 x0 (d2 x1 x2)) (d2 x1 x2)) (op x1 x2)) x1) = x2))
  have e3970 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e74 x0 (op x1 x2)).symm) : (op x0 x1) = (op (op (d1 x0 (op x1 x2)) (op x1 x2)) x1)).trans ((e3872 (d1 x0 (op x1 x2)) x1 x2) : (op (op (d1 x0 (op x1 x2)) (op x1 x2)) x1) = x2))
  intro ua ub
  exact (e3970 ua ua ua).symm.trans (e3970 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 x3)) (op (op x1 x0) x1)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

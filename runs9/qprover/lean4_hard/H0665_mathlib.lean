import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x0 (op (op x2 x3) x2)) x0)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x0 (op (op x2 x3) x2)) x0)) x2) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c900 (op (op c910 c911) c910)) c900) = (op (op c901 (op (op c910 c911) c910)) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) (op (op x2 (op (op x1 x3) x1)) x2)) x1) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 x1) x0) (op (op x2 (op (op x1 x3) x1)) x2)) x1) = x2)
    have s2_4 : (op (op c900 (op (op c910 c911) c910)) c900) = (op (op c901 (op (op c910 c911) c910)) c901) := (hyp : (op (op c900 (op (op c910 c911) c910)) c900) = (op (op c901 (op (op c910 c911) c910)) c901))
    have s2_7 : c900 = c901 := ((((s2_3 c900 c910 c900 c911).symm : c900 = (op (op (op (op c900 c910) c900) (op (op c900 (op (op c910 c911) c910)) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c900 c910) c900) h) c910)) s2_4) : (op (op (op (op c900 c910) c900) (op (op c900 (op (op c910 c911) c910)) c900)) c910) = (op (op (op (op c900 c910) c900) (op (op c901 (op (op c910 c911) c910)) c901)) c910))).trans ((s2_3 c900 c910 c901 c911) : (op (op (op (op c900 c910) c900) (op (op c901 (op (op c910 c911) c910)) c901)) c910) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i1 x3 x1 x2) (op (op x1 x2) x1)) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op (op x1 x2) x1)) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op (op x1 x2) x1)) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op (op x1 x2) x1)) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x0 (op (op x1 x2) x1)) x0) x1 x2) x0 (e2 x1 x2 (op (op x0 (op (op x1 x2) x1)) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) (op (op x2 (op (op x1 x3) x1)) x2)) x1) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 x1) x0) (op (op x2 (op (op x1 x3) x1)) x2)) x1) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op (op x1 x2) x1)) x0) x1 x2) = x0 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (i1 (op (op x0 (op (op x1 x2) x1)) x0) x1 x2) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (op (i1 x3 x1 x2) (op (op x1 x2) x1)) (i1 x3 x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x1 x2)) (fun (h : M) => ⟨(op (op h (op (op x1 x2) x1)) h), (e6 h x1 x2)⟩) (op (op (i1 x3 x1 x2) (op (op x1 x2) x1)) (i1 x3 x1 x2)) x3 (e6 (i1 x3 x1 x2) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 (op (op x1 x2) x1)) x0) := ⟨fun x0 x1 x2 => (op (op x0 (op (op x1 x2) x1)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x2) x1)) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 (op (op x1 x2) x1)) x0) = (d1 x0 x1 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op x0 (op (op x1 x2) x1)) x0) x1 x2)).trans ((e6 x0 x1 x2) : (i1 (op (op x0 (op (op x1 x2) x1)) x0) x1 x2) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (i1 x0 x1 x2) (op (op x1 x2) x1)) (i1 x0 x1 x2))).trans ((e7 x1 x2 x0) : (op (op (i1 x0 x1 x2) (op (op x1 x2) x1)) (i1 x0 x1 x2)) = x0))
  have e15 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (d1 x1 x2 x3)) x0) = (d1 x0 x1 (op (op x2 x3) x2)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e9 x1 x2 x3).symm) : (op (op x0 (d1 x1 x2 x3)) x0) = (op (op x0 (op (op x1 (op (op x2 x3) x2)) x1)) x0)).trans ((e9 x0 x1 (op (op x2 x3) x2)) : (op (op x0 (op (op x1 (op (op x2 x3) x2)) x1)) x0) = (d1 x0 x1 (op (op x2 x3) x2))))
  have e18 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x0) = (d1 x0 (i1 x1 x2 x3) (op (op x2 x3) x2)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e11 x1 x2 x3).symm) : (op (op x0 x1) x0) = (op (op x0 (d1 (i1 x1 x2 x3) x2 x3)) x0)).trans ((e15 x0 (i1 x1 x2 x3) x2 x3) : (op (op x0 (d1 (i1 x1 x2 x3) x2 x3)) x0) = (d1 x0 (i1 x1 x2 x3) (op (op x2 x3) x2))))
  have e70 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) (d1 x2 x1 x3)) x1) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x0) h) x1)) (e9 x2 x1 x3).symm) : (op (op (op (op x0 x1) x0) (d1 x2 x1 x3)) x1) = (op (op (op (op x0 x1) x0) (op (op x2 (op (op x1 x3) x1)) x2)) x1)).trans ((e4 x0 x1 x2 x3) : (op (op (op (op x0 x1) x0) (op (op x2 (op (op x1 x3) x1)) x2)) x1) = x2))
  have e71 : ∀ (x0 x1 x3 x4 : M), (op (op (op x0 x1) x0) (d1 (op x4 x1) x1 x3)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (op x0 x1) x0) (d1 h x1 x3)), (e70 x0 x1 h x3)⟩) (op (op (op x0 x1) x0) (d1 (op x4 x1) x1 x3)) x4 (e70 x0 x1 (op x4 x1) x3)
  obtain ⟨d2, e72⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 x1) x0) (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op (op (op x0 x1) x0) (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e75 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e72 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (op (op x0 x1) x1) (op x0 x1)) (d1 (op x0 x1) x1 (op x0 x1)))).trans ((e71 (op x0 x1) x1 (op x0 x1) x0) : (op (op (op (op x0 x1) x1) (op x0 x1)) (d1 (op x0 x1) x1 (op x0 x1))) = x0))
  have e77 : ∀ (x0 x1 x3 x4 : M), (d1 (op (op (op (op x0 x1) x0) x4) x1) x1 x3) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op (op (op x0 x1) x0) h) x1)) (fun (h : M) => ⟨(d1 h x1 x3), (e70 x0 x1 h x3)⟩) (d1 (op (op (op (op x0 x1) x0) x4) x1) x1 x3) x4 (e70 x0 x1 (op (op (op (op x0 x1) x0) x4) x1) x3)
  have e78 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op (op x0 x1) x0) x2) x1) x1 x3) = x2 := fun x0 x1 x2 x3 => ((e77 x0 x1 x3 x2) : (d1 (op (op (op (op x0 x1) x0) x2) x1) x1 x3) = x2)
  have e180 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e70 x0 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (op (op x0 x1) x0) (d1 x0 x1 x3)) x1) x1 x2)).trans ((e78 x0 x1 (d1 x0 x1 x3) x2) : (d1 (op (op (op (op x0 x1) x0) (d1 x0 x1 x3)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e191 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e180 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e193 : ∀ (x0 x1 x2 x3 x4 : M), (d1 x0 x1 x2) = (op (op x0 (d1 x1 x3 x4)) x0) := fun x0 x1 x2 x3 x4 => (((e180 x0 x1 (op (op x3 x4) x3) x2).symm : (d1 x0 x1 x2) = (d1 x0 x1 (op (op x3 x4) x3))).trans ((e15 x0 x1 x3 x4).symm : (d1 x0 x1 (op (op x3 x4) x3)) = (op (op x0 (d1 x1 x3 x4)) x0)))
  have e196 : ∀ (x0 x1 x2 x3 x4 : M), (op (op x0 x1) x0) = (d1 x0 (i1 x1 x2 x3) x4) := fun x0 x1 x2 x3 x4 => (((e18 x0 x1 x2 x3) : (op (op x0 x1) x0) = (d1 x0 (i1 x1 x2 x3) (op (op x2 x3) x2))).trans ((e180 x0 (i1 x1 x2 x3) (op (op x2 x3) x2) x4) : (d1 x0 (i1 x1 x2 x3) (op (op x2 x3) x2)) = (d1 x0 (i1 x1 x2 x3) x4)))
  have e210 : ∀ (x0 x1 x2 x3 x4 : M), (i1 (op (op x0 x1) x0) (i1 x1 x2 x3) x4) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (i1 h (i1 x1 x2 x3) x4)) (e18 x0 x1 x2 x3)) : (i1 (op (op x0 x1) x0) (i1 x1 x2 x3) x4) = (i1 (d1 x0 (i1 x1 x2 x3) (op (op x2 x3) x2)) (i1 x1 x2 x3) x4)).trans ((e191 x0 (i1 x1 x2 x3) (op (op x2 x3) x2) x4) : (i1 (d1 x0 (i1 x1 x2 x3) (op (op x2 x3) x2)) (i1 x1 x2 x3) x4) = x0))
  have e256 : ∀ (x0 x1 x2 x3 x4 : M), (op x0 (d1 x1 x2 x3)) = (d2 (d1 x0 x1 x4) x0) := fun x0 x1 x2 x3 x4 => (((e75 (op x0 (d1 x1 x2 x3)) x0).symm : (op x0 (d1 x1 x2 x3)) = (d2 (op (op x0 (d1 x1 x2 x3)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e193 x0 x1 x4 x2 x3).symm) : (d2 (op (op x0 (d1 x1 x2 x3)) x0) x0) = (d2 (d1 x0 x1 x4) x0)))
  have e367 : ∀ (x0 x1 x2 x3 x4 : M), (d2 (d1 x0 (i1 x1 x2 x3) x4) x0) = (op x0 x1) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d2 h x0)) (e196 x0 x1 x2 x3 x4).symm) : (d2 (d1 x0 (i1 x1 x2 x3) x4) x0) = (d2 (op (op x0 x1) x0) x0)).trans ((e75 (op x0 x1) x0) : (d2 (op (op x0 x1) x0) x0) = (op x0 x1)))
  have e454 : ∀ (x0 x1 x2 x3 x4 x5 : M), (op x0 (d1 (i1 x1 x2 x3) x4 x5)) = (op x0 x1) := fun x0 x1 x2 x3 x4 x5 => ((((e256 x0 (i1 x1 x2 x3) x4 x5 (op (op x2 x3) x2)) : (op x0 (d1 (i1 x1 x2 x3) x4 x5)) = (d2 (d1 x0 (i1 x1 x2 x3) (op (op x2 x3) x2)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e18 x0 x1 x2 x3).symm) : (d2 (d1 x0 (i1 x1 x2 x3) (op (op x2 x3) x2)) x0) = (d2 (op (op x0 x1) x0) x0))).trans ((e75 (op x0 x1) x0) : (d2 (op (op x0 x1) x0) x0) = (op x0 x1)))
  have e560 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (i1 x0 x1 x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => ((((e78 x0 x0 (d1 (i1 x0 x1 x2) x3 x4) x0).symm : (d1 (i1 x0 x1 x2) x3 x4) = (d1 (op (op (op (op x0 x0) x0) (d1 (i1 x0 x1 x2) x3 x4)) x0) x0 x0)).trans ((congrArg (fun (h : M) => (d1 (op h x0) x0 x0)) (e454 (op (op x0 x0) x0) x0 x1 x2 x3 x4)) : (d1 (op (op (op (op x0 x0) x0) (d1 (i1 x0 x1 x2) x3 x4)) x0) x0 x0) = (d1 (op (op (op (op x0 x0) x0) x0) x0) x0 x0))).trans ((e78 x0 x0 x0 x0) : (d1 (op (op (op (op x0 x0) x0) x0) x0) x0 x0) = x0))
  have e576 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (op (op x0 x3) x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e210 x0 x3 x0 x0 x0).symm) : (d1 x0 x1 x2) = (d1 (i1 (op (op x0 x3) x0) (i1 x3 x0 x0) x0) x1 x2)).trans ((e560 (op (op x0 x3) x0) (i1 x3 x0 x0) x0 x1 x2) : (d1 (i1 (op (op x0 x3) x0) (i1 x3 x0 x0) x0) x1 x2) = (op (op x0 x3) x0)))
  have e660 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e75 (op x0 x1) x0).symm : (op x0 x1) = (d2 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e576 x0 (i1 x2 x0 x0) x0 x1).symm) : (d2 (op (op x0 x1) x0) x0) = (d2 (d1 x0 (i1 x2 x0 x0) x0) x0))).trans ((e367 x0 x2 x0 x0 x0) : (d2 (d1 x0 (i1 x2 x0 x0) x0) x0) = (op x0 x2)))
  have e669 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) x2) x1) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h x1)) (e660 (op (op x0 x1) x0) (d1 x3 x1 x0) x2).symm) : (op (op (op (op x0 x1) x0) x2) x1) = (op (op (op (op x0 x1) x0) (d1 x3 x1 x0)) x1)).trans ((e70 x0 x1 x3 x0) : (op (op (op (op x0 x1) x0) (d1 x3 x1 x0)) x1) = x3))
  intro ua ub
  exact (e669 ua ua ua ua).symm.trans (e669 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x0 (op (op x2 x3) x2)) x0)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

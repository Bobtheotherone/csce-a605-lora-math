import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x0) x1) (op x1 x1)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x0) x1) (op x1 x1)) (op x1 x1)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c900) c911) c900) = (op (op (op c910 c901) c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x1) x0) (op x0 x0)) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) x1) x0) (op x0 x0)) (op x0 x0)) = x1)
    have s2_4 : (op (op (op c910 c900) c911) c900) = (op (op (op c910 c901) c911) c901) := (hyp : (op (op (op c910 c900) c911) c900) = (op (op (op c910 c901) c911) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op (op (op (op (op (op c910 c900) c911) c900) c910) (op c910 c910)) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op h c910) (op c910 c910)) (op c910 c910))) s2_4) : (op (op (op (op (op (op c910 c900) c911) c900) c910) (op c910 c910)) (op c910 c910)) = (op (op (op (op (op (op c910 c901) c911) c901) c910) (op c910 c910)) (op c910 c910)))).trans ((s2_3 c910 c901 c911) : (op (op (op (op (op (op c910 c901) c911) c901) c910) (op c910 c910)) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 (i1 x3 x1 x2)) x2) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x0) x2) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x0) x2) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 x0) x2) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 x0) x2) x0) x1 x2) x0 (e2 x1 x2 (op (op (op x1 x0) x2) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x1) x0) (op x0 x0)) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) x1) x0) (op x0 x0)) (op x0 x0)) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x1) x2) x1) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op (op x0 x1) x2) x1) x0 x2) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x0) x2) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x0) x2) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x1) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op (op x0 x1) x2) x1) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op x1 x0) x2) x0) x1 x2)).trans ((e6 x1 x0 x2) : (i1 (op (op (op x1 x0) x2) x0) x1 x2) = x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x2) = (d1 x2 (op x1 x0) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e9 x1 x0 x2).symm) : (op (d1 x0 x1 x2) x2) = (op (op (op (op x1 x0) x2) x0) x2)).trans ((e9 (op x1 x0) x2 x0) : (op (op (op (op x1 x0) x2) x0) x2) = (d1 x2 (op x1 x0) x0)))
  have e15 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 x1 x2) x3) x0) = (d1 x0 (op (op x1 x0) x2) x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h x3) x0)) (e9 x1 x0 x2).symm) : (op (op (d1 x0 x1 x2) x3) x0) = (op (op (op (op (op x1 x0) x2) x0) x3) x0)).trans ((e9 (op (op x1 x0) x2) x0 x3) : (op (op (op (op (op x1 x0) x2) x0) x3) x0) = (d1 x0 (op (op x1 x0) x2) x3)))
  have e16 : ∀ (x0 x1 x2 : M), (i1 (op (d1 x0 x1 x2) x2) (op x1 x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x1 x0) x0)) (e14 x0 x1 x2)) : (i1 (op (d1 x0 x1 x2) x2) (op x1 x0) x0) = (i1 (d1 x2 (op x1 x0) x0) (op x1 x0) x0)).trans ((e10 x2 (op x1 x0) x0) : (i1 (d1 x2 (op x1 x0) x0) (op x1 x0) x0) = x2))
  have e54 : ∀ (x0 x1 x2 : M), (op (op (op (d1 x0 x1 x2) x1) (op x1 x1)) (op x1 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) (op x1 x1)) (op x1 x1))) (e9 x1 x0 x2).symm) : (op (op (op (d1 x0 x1 x2) x1) (op x1 x1)) (op x1 x1)) = (op (op (op (op (op (op x1 x0) x2) x0) x1) (op x1 x1)) (op x1 x1))).trans ((e4 x1 x0 x2) : (op (op (op (op (op (op x1 x0) x2) x0) x1) (op x1 x1)) (op x1 x1)) = x0))
  obtain ⟨d2, e56⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x0 x1 x0) x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op (d1 x0 x1 x0) x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e57 : ∀ (x0 x1 : M), (op (op (d1 x0 x1 x0) x1) (op x1 x1)) = (d2 x0 x1) := fun x0 x1 => ((e56 x0 x1).symm : (op (op (d1 x0 x1 x0) x1) (op x1 x1)) = (d2 x0 x1))
  have e58 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e56 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (op (d1 x0 x1 x0) x1) (op x1 x1)) (op x1 x1))).trans ((e54 x0 x1 x0) : (op (op (op (d1 x0 x1 x0) x1) (op x1 x1)) (op x1 x1)) = x0))
  have e63 : ∀ (x1 x2 x3 : M), (d1 (op (op (op x3 x1) (op x1 x1)) (op x1 x1)) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op (op h x1) (op x1 x1)) (op x1 x1))) (fun (h : M) => ⟨(d1 h x1 x2), (e54 h x1 x2)⟩) (d1 (op (op (op x3 x1) (op x1 x1)) (op x1 x1)) x1 x2) x3 (e54 (op (op (op x3 x1) (op x1 x1)) (op x1 x1)) x1 x2)
  have e64 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x1) (op x1 x1)) (op x1 x1)) x1 x2) = x0 := fun x0 x1 x2 => ((e63 x1 x2 x0) : (d1 (op (op (op x0 x1) (op x1 x1)) (op x1 x1)) x1 x2) = x0)
  have e151 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e54 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (op (d1 x0 x1 x3) x1) (op x1 x1)) (op x1 x1)) x1 x2)).trans ((e64 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (op (d1 x0 x1 x3) x1) (op x1 x1)) (op x1 x1)) x1 x2) = (d1 x0 x1 x3)))
  have e152 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e64 (d1 x0 x1 x0) x1 x2).symm : (d1 x0 x1 x0) = (d1 (op (op (op (d1 x0 x1 x0) x1) (op x1 x1)) (op x1 x1)) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h (op x1 x1)) x1 x2)) (e57 x0 x1)) : (d1 (op (op (op (d1 x0 x1 x0) x1) (op x1 x1)) (op x1 x1)) x1 x2) = (d1 (op (d2 x0 x1) (op x1 x1)) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e58 x0 x1)) : (d1 (op (d2 x0 x1) (op x1 x1)) x1 x2) = (d1 x0 x1 x2)))
  have e160 : ∀ (x0 x1 x2 x3 : M), (i1 (op (d1 x0 x1 x2) x3) (op x1 x0) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 (op h x3) (op x1 x0) x0)) (e151 x0 x1 x3 x2).symm) : (i1 (op (d1 x0 x1 x2) x3) (op x1 x0) x0) = (i1 (op (d1 x0 x1 x3) x3) (op x1 x0) x0)).trans ((e16 x0 x1 x3) : (i1 (op (d1 x0 x1 x3) x3) (op x1 x0) x0) = x3))
  have e343 : ∀ (x0 x1 x2 x4 : M), (op (d1 x0 x1 x2) (i1 x4 (op x1 x0) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (i1 h (op x1 x0) x0)) (fun (h : M) => ⟨(op (d1 x0 x1 x2) h), (e160 x0 x1 x2 h)⟩) (op (d1 x0 x1 x2) (i1 x4 (op x1 x0) x0)) x4 (e160 x0 x1 x2 (i1 x4 (op x1 x0) x0))
  have e344 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 x1 x2) (i1 x3 (op x1 x0) x0)) = x3 := fun x0 x1 x2 x3 => ((e343 x0 x1 x2 x3) : (op (d1 x0 x1 x2) (i1 x3 (op x1 x0) x0)) = x3)
  have e364 : ∀ (x0 x1 x2 x3 : M), (op x0 x1) = (d1 x1 (op (op x2 x1) x3) x1) := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op h x1)) (e344 x1 x2 x3 x0).symm) : (op x0 x1) = (op (op (d1 x1 x2 x3) (i1 x0 (op x2 x1) x1)) x1)).trans ((e15 x1 x2 x3 (i1 x0 (op x2 x1) x1)) : (op (op (d1 x1 x2 x3) (i1 x0 (op x2 x1) x1)) x1) = (d1 x1 (op (op x2 x1) x3) (i1 x0 (op x2 x1) x1)))).trans ((e152 x1 (op (op x2 x1) x3) (i1 x0 (op x2 x1) x1)).symm : (d1 x1 (op (op x2 x1) x3) (i1 x0 (op x2 x1) x1)) = (d1 x1 (op (op x2 x1) x3) x1)))
  have e411 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 x0) (op (op x1 (op x0 x0)) x2) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => (((e364 (d2 x3 x0) (op x0 x0) x1 x2).symm : (d1 (op x0 x0) (op (op x1 (op x0 x0)) x2) (op x0 x0)) = (op (d2 x3 x0) (op x0 x0))).trans ((e58 x3 x0) : (op (d2 x3 x0) (op x0 x0)) = x3))
  intro ua ub
  exact (e411 ua ua ua ua).symm.trans (e411 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x0) x1) (op x1 x1)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 (op x1 x0)) x2) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 (op x1 x0)) x2) x0)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c900 (op c910 c900)) c911) c900) = (op (op (op c901 (op c910 c901)) c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op (op x1 (op x0 x1)) x2) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op (op x1 (op x0 x1)) x2) x1)) x0) x0) = x1)
    have s2_4 : (op (op (op c900 (op c910 c900)) c911) c900) = (op (op (op c901 (op c910 c901)) c911) c901) := (hyp : (op (op (op c900 (op c910 c900)) c911) c900) = (op (op (op c901 (op c910 c901)) c911) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op (op (op c910 (op (op (op c900 (op c910 c900)) c911) c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 h) c910) c910)) s2_4) : (op (op (op c910 (op (op (op c900 (op c910 c900)) c911) c900)) c910) c910) = (op (op (op c910 (op (op (op c901 (op c910 c901)) c911) c901)) c910) c910))).trans ((s2_3 c910 c901 c911) : (op (op (op c910 (op (op (op c901 (op c910 c901)) c911) c901)) c910) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op (i1 x3 x1 x2) (op x1 (i1 x3 x1 x2))) x2) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 (op x1 x0)) x2) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 (op x1 x0)) x2) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 (op x1 x0)) x2) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x0 (op x1 x0)) x2) x0) x1 x2) x0 (e2 x1 x2 (op (op (op x0 (op x1 x0)) x2) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op (op x1 (op x0 x1)) x2) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op (op x1 (op x0 x1)) x2) x1)) x0) x0) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 (op x1 x0)) x2) x0) x1 x2) = x0 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (i1 (op (op (op x0 (op x1 x0)) x2) x0) x1 x2) = x0)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x0 (op x1 x0)) x2) x0) := ⟨fun x0 x1 x2 => (op (op (op x0 (op x1 x0)) x2) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x0)) x2) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op (op x0 (op x1 x0)) x2) x0) = (d1 x0 x1 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op x0 (op x1 x0)) x2) x0) x1 x2)).trans ((e6 x0 x1 x2) : (i1 (op (op (op x0 (op x1 x0)) x2) x0) x1 x2) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d1 x1 x0 x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e9 x1 x0 x2).symm) : (op (op (op x0 (d1 x1 x0 x2)) x0) x0) = (op (op (op x0 (op (op (op x1 (op x0 x1)) x2) x1)) x0) x0)).trans ((e4 x0 x1 x2) : (op (op (op x0 (op (op (op x1 (op x0 x1)) x2) x1)) x0) x0) = x1))
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (d1 x0 x1 x0)) x1) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x1 x0)) x1), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e18 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (d1 x0 x1 x0)) x1) x1)).trans ((e16 x1 x0 x0) : (op (op (op x1 (d1 x0 x1 x0)) x1) x1) = x0))
  have e23 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op (op x3 x0) x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e16 x0 h x2)⟩) (op x0 (d1 (op (op x3 x0) x0) x0 x2)) x3 (e16 x0 (op (op x3 x0) x0) x2)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e24 (op (op x0 x1) x1) x1) : (d3 (op (op x0 x1) x1) x1) = (op x1 (d1 (op (op x0 x1) x1) x1 (op (op x0 x1) x1)))).trans ((e23 x1 (op (op x0 x1) x1) x0) : (op x1 (d1 (op (op x0 x1) x1) x1 (op (op x0 x1) x1))) = x0))
  have e29 : ∀ (x0 x2 x3 : M), (d1 (op (op (op x0 x3) x0) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(d1 h x0 x2), (e16 x0 h x2)⟩) (d1 (op (op (op x0 x3) x0) x0) x0 x2) x3 (e16 x0 (op (op (op x0 x3) x0) x0) x2)
  have e30 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x1) x0) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e29 x0 x2 x1) : (d1 (op (op (op x0 x1) x0) x0) x0 x2) = x1)
  have e46 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x0 x2)) = (d3 x1 x0) := fun x0 x1 x2 => (((e27 (op x0 (d1 x1 x0 x2)) x0).symm : (op x0 (d1 x1 x0 x2)) = (d3 (op (op (op x0 (d1 x1 x0 x2)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e16 x0 x1 x2)) : (d3 (op (op (op x0 (d1 x1 x0 x2)) x0) x0) x0) = (d3 x1 x0)))
  have e48 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e20 x0 x1).symm) : (d3 (op x0 x1) x1) = (d3 (op (op (d2 x0 x1) x1) x1) x1)).trans ((e27 (d2 x0 x1) x1) : (d3 (op (op (d2 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e79 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1 x0) x0 x2) = (op x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e9 x0 x1 x0).symm) : (d1 (d1 x0 x1 x0) x0 x2) = (d1 (op (op (op x0 (op x1 x0)) x0) x0) x0 x2)).trans ((e30 x0 (op x1 x0) x2) : (d1 (op (op (op x0 (op x1 x0)) x0) x0) x0 x2) = (op x1 x0)))
  have e81 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (op x1 (d1 x0 x1 x3)) x1) x1) x1 x2)).trans ((e30 x1 (d1 x0 x1 x3) x2) : (d1 (op (op (op x1 (d1 x0 x1 x3)) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e99 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e81 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e116 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 x0 x1 x2) x0 x3) = (op x1 x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x0 x3)) (e81 x0 x1 x0 x2).symm) : (d1 (d1 x0 x1 x2) x0 x3) = (d1 (d1 x0 x1 x0) x0 x3)).trans ((e79 x0 x1 x3) : (d1 (d1 x0 x1 x0) x0 x3) = (op x1 x0)))
  have e117 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) x1 x2) = (d1 x1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e79 x1 x0 x0).symm) : (i1 (op x0 x1) x1 x2) = (i1 (d1 (d1 x1 x0 x1) x1 x0) x1 x2)).trans ((e99 (d1 x1 x0 x1) x1 x0 x2) : (i1 (d1 (d1 x1 x0 x1) x1 x0) x1 x2) = (d1 x1 x0 x1)))
  have e127 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d1 x1 (d2 x0 x1) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e20 x0 x1).symm) : (i1 x0 x1 x2) = (i1 (op (d2 x0 x1) x1) x1 x2)).trans ((e117 (d2 x0 x1) x1 x2) : (i1 (op (d2 x0 x1) x1) x1 x2) = (d1 x1 (d2 x0 x1) x1)))
  have e131 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 (d1 x1 x0 x2) x0) x0) = x1 := fun x0 x1 x2 => (((e127 (d1 x1 x0 x2) x0 x0).symm : (d1 x0 (d2 (d1 x1 x0 x2) x0) x0) = (i1 (d1 x1 x0 x2) x0 x0)).trans ((e99 x1 x0 x2 x0) : (i1 (d1 x1 x0 x2) x0 x0) = x1))
  obtain ⟨d4, e144⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (d2 (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e146 : ∀ (x0 x1 : M), (d1 x0 (d4 x1 x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h x0)) (e144 x1 x0)) : (d1 x0 (d4 x1 x0) x0) = (d1 x0 (d2 (d1 x1 x0 x1) x0) x0)).trans ((e131 x0 x1 x1) : (d1 x0 (d2 (d1 x1 x0 x1) x0) x0) = x1))
  have e156 : ∀ (x0 x1 x2 : M), (d1 x0 (d4 x1 x0) x2) = x1 := fun x0 x1 x2 => (((e81 x0 (d4 x1 x0) x0 x2).symm : (d1 x0 (d4 x1 x0) x2) = (d1 x0 (d4 x1 x0) x0)).trans ((e146 x0 x1) : (d1 x0 (d4 x1 x0) x0) = x1))
  have e160 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (d4 x0 x1) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e146 x1 x0).symm) : (d1 x0 x1 x2) = (d1 (d1 x1 (d4 x0 x1) x1) x1 x2)).trans ((e116 x1 (d4 x0 x1) x1 x2) : (d1 (d1 x1 (d4 x0 x1) x1) x1 x2) = (op (d4 x0 x1) x1)))
  have e183 : ∀ (x0 x1 x2 : M), (op (op (d3 x0 x1) x2) x1) = x0 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op (op h x2) x1)) (e46 x1 x0 x0).symm) : (op (op (d3 x0 x1) x2) x1) = (op (op (op x1 (d1 x0 x1 x0)) x2) x1)).trans ((congrArg (fun (h : M) => (op (op (op x1 h) x2) x1)) (e160 x0 x1 x0)) : (op (op (op x1 (d1 x0 x1 x0)) x2) x1) = (op (op (op x1 (op (d4 x0 x1) x1)) x2) x1))).trans ((e9 x1 (d4 x0 x1) x2) : (op (op (op x1 (op (d4 x0 x1) x1)) x2) x1) = (d1 x1 (d4 x0 x1) x2))).trans ((e156 x1 x0 x2) : (d1 x1 (d4 x0 x1) x2) = x0))
  have e194 : ∀ (x1 x2 x3 : M), (op (d3 (op x3 x1) x1) x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d3 h x1) x2), (e183 h x1 x2)⟩) (op (d3 (op x3 x1) x1) x2) x3 (e183 (op x3 x1) x1 x2)
  have e195 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e48 x0 x1).symm) : (op (d2 x0 x1) x2) = (op (d3 (op x0 x1) x1) x2)).trans ((e194 x1 x2 x0) : (op (d3 (op x0 x1) x1) x2) = x0))
  have e212 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1) x2) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 (op (op h (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1) x2)) (e195 x0 x1 x3).symm) : (d1 (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1) x2) = (d1 (op (op (op (d2 x0 x1) x3) (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1) x2)).trans ((e30 (d2 x0 x1) x3 x2) : (d1 (op (op (op (d2 x0 x1) x3) (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1) x2) = x3))
  intro ua ub
  exact (e212 ua ua ua ua).symm.trans (e212 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 (op x1 x0)) x2) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

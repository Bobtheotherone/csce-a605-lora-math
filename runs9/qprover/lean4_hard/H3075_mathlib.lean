import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op (op x2 x0) x2) x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op (op x2 x0) x2) x1) x0)) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op (op c911 c900) c911) c910) c900) = (op (op (op (op c911 c901) c911) c910) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op (op x1 x2) x1) x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op (op (op x1 x2) x1) x0) x2)) x0) = x2)
    have s2_4 : (op (op (op (op c911 c900) c911) c910) c900) = (op (op (op (op c911 c901) c911) c910) c901) := (hyp : (op (op (op (op c911 c900) c911) c910) c900) = (op (op (op (op c911 c901) c911) c910) c901))
    have s2_7 : c900 = c901 := ((((s2_3 c910 c911 c900).symm : c900 = (op (op c910 (op (op (op (op c911 c900) c911) c910) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op c910 h) c910)) s2_4) : (op (op c910 (op (op (op (op c911 c900) c911) c910) c900)) c910) = (op (op c910 (op (op (op (op c911 c901) c911) c910) c901)) c910))).trans ((s2_3 c910 c911 c901) : (op (op c910 (op (op (op (op c911 c901) c911) c910) c901)) c910) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op (op x2 (i1 x3 x1 x2)) x2) x1) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op (op x2 x0) x2) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op (op x2 x0) x2) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op (op x2 x0) x2) x1) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op (op x2 x0) x2) x1) x0) x1 x2) x0 (e2 x1 x2 (op (op (op (op x2 x0) x2) x1) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op (op x1 x2) x1) x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op (op (op x1 x2) x1) x0) x2)) x0) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op (op x0 x1) x0) x2) x1) x2 x0) = x1 := fun x0 x1 x2 => ((e3 x1 x2 x0) : (i1 (op (op (op (op x0 x1) x0) x2) x1) x2 x0) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (i1 x3 x2 x0)) x0) x2) (i1 x3 x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 h x2 x0)) (fun (h : M) => ⟨(op (op (op (op x0 h) x0) x2) h), (e6 x0 h x2)⟩) (op (op (op (op x0 (i1 x3 x2 x0)) x0) x2) (i1 x3 x2 x0)) x3 (e6 x0 (i1 x3 x2 x0) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op (op x1 x0) x1) x2) x0) := ⟨fun x0 x1 x2 => (op (op (op (op x1 x0) x1) x2) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) x2) x1) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op (op (op x0 x1) x0) x2) x1) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2 x1)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x2 x1) = (i1 (op (op (op (op x1 x0) x1) x2) x0) x2 x1)).trans ((e6 x1 x0 x2) : (i1 (op (op (op (op x1 x0) x1) x2) x0) x2 x1) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x2 x1) : (d1 (i1 x0 x1 x2) x2 x1) = (op (op (op (op x2 (i1 x0 x1 x2)) x2) x1) (i1 x0 x1 x2))).trans ((e7 x2 x1 x0) : (op (op (op (op x2 (i1 x0 x1 x2)) x2) x1) (i1 x0 x1 x2)) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x2 x0)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e9 x2 x1 x0).symm) : (op (op x0 (d1 x1 x2 x0)) x0) = (op (op x0 (op (op (op (op x2 x1) x2) x0) x1)) x0)).trans ((e4 x0 x2 x1) : (op (op x0 (op (op (op (op x2 x1) x2) x0) x1)) x0) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x3 x0) x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d1 h x2 x0)), (e16 x0 h x2)⟩) (op x0 (d1 (op x3 x0) x2 x0)) x3 (e16 x0 (op x3 x0) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x0 x1)) := ⟨fun x0 x1 => (op x1 (d1 x0 x0 x1)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e18 x0 x1)) : (op (d2 x0 x1) x1) = (op (op x1 (d1 x0 x0 x1)) x1)).trans ((e16 x1 x0 x0) : (op (op x1 (d1 x0 x0 x1)) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e18 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op x1 (d1 (op x0 x1) (op x0 x1) x1))).trans ((e17 x1 (op x0 x1) x0) : (op x1 (d1 (op x0 x1) (op x0 x1) x1)) = x0))
  have e22 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x1 x0) x2 x0)) = x1 := fun x0 x1 x2 => ((e17 x0 x2 x1) : (op x0 (d1 (op x1 x0) x2 x0)) = x1)
  have e23 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x3) x0) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(d1 h x2 x0), (e16 x0 h x2)⟩) (d1 (op (op x0 x3) x0) x2 x0) x3 (e16 x0 (op (op x0 x3) x0) x2)
  have e24 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x0) x2 x0) = x1 := fun x0 x1 x2 => ((e23 x0 x2 x1) : (d1 (op (op x0 x1) x0) x2 x0) = x1)
  have e25 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op (op x1 x0) x1) := fun x0 x1 x2 => (((e16 x1 (i1 x0 x1 x2) x2).symm : (i1 x0 x1 x2) = (op (op x1 (d1 (i1 x0 x1 x2) x2 x1)) x1)).trans ((congrArg (fun (h : M) => (op (op x1 h) x1)) (e11 x0 x1 x2)) : (op (op x1 (d1 (i1 x0 x1 x2) x2 x1)) x1) = (op (op x1 x0) x1)))
  have e41 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x0 x1) x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x0 x1) x2 x1))) (e22 x1 x0 x2).symm) : (d2 x0 (d1 (op x0 x1) x2 x1)) = (d2 (op x1 (d1 (op x0 x1) x2 x1)) (d1 (op x0 x1) x2 x1))).trans ((e21 x1 (d1 (op x0 x1) x2 x1)) : (d2 (op x1 (d1 (op x0 x1) x2 x1)) (d1 (op x0 x1) x2 x1)) = x1))
  have e45 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x2 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op x2 (d1 x0 x3 x2)) x2) x1 x2)).trans ((e24 x2 (d1 x0 x3 x2) x1) : (d1 (op (op x2 (d1 x0 x3 x2)) x2) x1 x2) = (d1 x0 x3 x2)))
  have e50 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x2 x3)) (e45 x0 x3 x2 x1).symm) : (i1 (d1 x0 x1 x2) x2 x3) = (i1 (d1 x0 x3 x2) x2 x3)).trans ((e10 x0 x3 x2) : (i1 (d1 x0 x3 x2) x2 x3) = x0))
  have e60 : ∀ (x0 x1 x2 x3 : M), (op (op (i1 x0 x1 x2) x3) x0) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h x3) x0)) (e25 x0 x1 x2)) : (op (op (i1 x0 x1 x2) x3) x0) = (op (op (op (op x1 x0) x1) x3) x0)).trans ((e9 x1 x0 x3) : (op (op (op (op x1 x0) x1) x3) x0) = (d1 x0 x1 x3)))
  obtain ⟨d3, e72⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e74 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e72 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x0 x1) x1 x1))).trans ((e41 x0 x1 x1) : (d2 x0 (d1 (op x0 x1) x1 x1)) = x1))
  have e80 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e74 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d2 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e20 x1 (d3 x0 x1)) : (op (d2 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e136 : ∀ (x0 x1 x2 x3 : M), (op (i1 x0 x1 x2) x3) = (d2 (d1 x0 x1 x3) x0) := fun x0 x1 x2 x3 => (((e21 (op (i1 x0 x1 x2) x3) x0).symm : (op (i1 x0 x1 x2) x3) = (d2 (op (op (i1 x0 x1 x2) x3) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e60 x0 x1 x2 x3)) : (d2 (op (op (i1 x0 x1 x2) x3) x0) x0) = (d2 (d1 x0 x1 x3) x0)))
  have e139 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 (d3 (i1 x0 x1 x2) x3)) = (op x3 x0) := fun x0 x1 x2 x3 => (((e60 x0 x1 x2 (d3 (i1 x0 x1 x2) x3)).symm : (d1 x0 x1 (d3 (i1 x0 x1 x2) x3)) = (op (op (i1 x0 x1 x2) (d3 (i1 x0 x1 x2) x3)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e80 (i1 x0 x1 x2) x3)) : (op (op (i1 x0 x1 x2) (d3 (i1 x0 x1 x2) x3)) x0) = (op x3 x0)))
  have e152 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2) = (d2 (d2 (d1 x0 x1 x3) x0) x3) := fun x0 x1 x2 x3 => (((e21 (i1 x0 x1 x2) x3).symm : (i1 x0 x1 x2) = (d2 (op (i1 x0 x1 x2) x3) x3)).trans ((congrArg (fun (h : M) => (d2 h x3)) (e136 x0 x1 x2 x3)) : (d2 (op (i1 x0 x1 x2) x3) x3) = (d2 (d2 (d1 x0 x1 x3) x0) x3)))
  have e153 : ∀ (x0 x1 x2 x3 x4 : M), (op (i1 x0 x1 x2) x3) = (d2 (d1 x0 x4 x3) x0) := fun x0 x1 x2 x3 x4 => (((e136 x0 x1 x2 x3) : (op (i1 x0 x1 x2) x3) = (d2 (d1 x0 x1 x3) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e45 x0 x1 x3 x4)) : (d2 (d1 x0 x1 x3) x0) = (d2 (d1 x0 x4 x3) x0)))
  have e284 : ∀ (x0 x1 x2 x3 x4 : M), (i1 x0 x1 x2) = (i1 x0 x3 x4) := fun x0 x1 x2 x3 x4 => ((((e21 (i1 x0 x1 x2) x0).symm : (i1 x0 x1 x2) = (d2 (op (i1 x0 x1 x2) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e153 x0 x1 x2 x0 x3)) : (d2 (op (i1 x0 x1 x2) x0) x0) = (d2 (d2 (d1 x0 x3 x0) x0) x0))).trans ((e152 x0 x3 x4 x0).symm : (d2 (d2 (d1 x0 x3 x0) x0) x0) = (i1 x0 x3 x4)))
  have e285 : ∀ (x0 x1 x2 x3 x4 : M), (i1 (d1 x0 x1 x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => (((e284 (d1 x0 x1 x2) x2 x0 x3 x4).symm : (i1 (d1 x0 x1 x2) x3 x4) = (i1 (d1 x0 x1 x2) x2 x0)).trans ((e50 x0 x1 x2 x0) : (i1 (d1 x0 x1 x2) x2 x0) = x0))
  have e302 : ∀ (x0 x1 x2 x3 : M), (i1 (op x0 x1) x2 x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x2 x3)) (e139 x1 x0 x0 x0).symm) : (i1 (op x0 x1) x2 x3) = (i1 (d1 x1 x0 (d3 (i1 x1 x0 x0) x0)) x2 x3)).trans ((e285 x1 x0 (d3 (i1 x1 x0 x0) x0) x2 x3) : (i1 (d1 x1 x0 (d3 (i1 x1 x0 x0) x0)) x2 x3) = x1))
  have e308 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e20 x0 x3).symm) : (i1 x0 x1 x2) = (i1 (op (d2 x0 x3) x3) x1 x2)).trans ((e302 (d2 x0 x3) x3 x1 x2) : (i1 (op (d2 x0 x3) x3) x1 x2) = x3))
  intro ua ub
  exact (e308 ua ua ua ua).symm.trans (e308 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op (op x2 x0) x2) x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 (op x2 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 (op x2 x0)) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 (op x2 x1)) x0))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op c900 (op (op c900 c900) (op (op c900 (op c910 c900)) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op (op c900 c900) (op h c900)))) s2_4) : (op c900 (op (op c900 c900) (op (op c900 (op c910 c900)) c900))) = (op c900 (op (op c900 c900) (op (op c901 (op c910 c901)) c900))))).trans ((s2_3 c900 c901 c910) : (op c900 (op (op c900 c900) (op (op c901 (op c910 c901)) c900))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 (op x2 x1)) x0))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op (op (op x0 x3) (op x2 (op x0 x3))) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 x0) (op (op h (op x2 h)) x0)), (e4 x0 h x2)⟩) (op (op x0 x0) (op (op (op x0 x3) (op x2 (op x0 x3))) x0)) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x1) (op (op x0 (op x0 x0)) x1)) := ⟨fun x0 x1 => (op (op x1 x1) (op (op x0 (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e10 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x0) (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0))).trans ((e9 x0 (op x0 x1) x1) : (op (op x0 x0) (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0)) = x1))
  have e15 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op (op x0 x0) x3)) (op x2 (op x0 (op (op x0 x0) x3)))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (op x0 x0) h))) (fun (h : M) => ⟨(op (op h (op x2 h)) x0), (e4 x0 h x2)⟩) (op (op (op x0 (op (op x0 x0) x3)) (op x2 (op x0 (op (op x0 x0) x3)))) x0) x3 (e4 x0 (op x0 (op (op x0 x0) x3)) x2)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x0 x0)) x1) := ⟨fun x0 x1 => (op (op x0 (op x0 x0)) x1), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (d2 (op x0 (op (op x0 x0) x1)) x0) = x1 := fun x0 x1 => (((e16 (op x0 (op (op x0 x0) x1)) x0) : (d2 (op x0 (op (op x0 x0) x1)) x0) = (op (op (op x0 (op (op x0 x0) x1)) (op (op x0 (op (op x0 x0) x1)) (op x0 (op (op x0 x0) x1)))) x0)).trans ((e15 x0 (op x0 (op (op x0 x0) x1)) x1) : (op (op (op x0 (op (op x0 x0) x1)) (op (op x0 (op (op x0 x0) x1)) (op x0 (op (op x0 x0) x1)))) x0) = x1))
  have e32 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = (d1 x1 (i1 x1 x0)) := fun x0 x1 => (((e13 (i1 x1 x0) (op x0 (i1 x1 x0))).symm : (op x0 (i1 x1 x0)) = (d1 (op (i1 x1 x0) (op x0 (i1 x1 x0))) (i1 x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (i1 x1 x0))) (e5 x1 x0)) : (d1 (op (i1 x1 x0) (op x0 (i1 x1 x0))) (i1 x1 x0)) = (d1 x1 (i1 x1 x0))))
  have e40 : ∀ (x0 x2 : M), (op x0 (op (op x0 x0) (d2 x2 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op x0 (op (op x0 x0) h)), (e19 x0 h)⟩) (op x0 (op (op x0 x0) (d2 x2 x0))) x2 (e19 x0 (d2 x2 x0))
  obtain ⟨d3, e41⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (op (op x1 x1) x0)) := ⟨fun x0 x1 => (op x1 (op (op x1 x1) x0)), fun x0 x1 => rfl⟩
  have e43 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e41 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op x1 (op (op x1 x1) x0)) x1)).trans ((e19 x1 x0) : (d2 (op x1 (op (op x1 x1) x0)) x1) = x0))
  have e44 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e41 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op x1 (op (op x1 x1) (d2 x0 x1)))).trans ((e40 x1 x0) : (op x1 (op (op x1 x1) (d2 x0 x1))) = x0))
  have e45 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) x2) = (d2 x0 x2) := fun x0 x1 x2 => (((e19 x2 (op (op x0 (op x1 x0)) x2)).symm : (op (op x0 (op x1 x0)) x2) = (d2 (op x2 (op (op x2 x2) (op (op x0 (op x1 x0)) x2))) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e4 x2 x0 x1)) : (d2 (op x2 (op (op x2 x2) (op (op x0 (op x1 x0)) x2))) x2) = (d2 x0 x2)))
  have e83 : ∀ (x0 x1 x2 : M), (d2 (i1 x0 x1) x2) = (op x0 x2) := fun x0 x1 x2 => (((e45 (i1 x0 x1) x1 x2).symm : (d2 (i1 x0 x1) x2) = (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) x2)).trans ((congrArg (fun (h : M) => (op h x2)) (e5 x0 x1)) : (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) x2) = (op x0 x2)))
  have e98 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (d3 (op x0 x2) x2) := fun x0 x1 x2 => (((e44 (i1 x0 x1) x2).symm : (i1 x0 x1) = (d3 (d2 (i1 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e83 x0 x1 x2)) : (d3 (d2 (i1 x0 x1) x2) x2) = (d3 (op x0 x2) x2)))
  have e120 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 x0)) x2) = x0 := fun x0 x1 x2 => ((((e98 (op x0 (op x1 x0)) x2 x0) : (i1 (op x0 (op x1 x0)) x2) = (d3 (op (op x0 (op x1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e45 x0 x1 x0)) : (d3 (op (op x0 (op x1 x0)) x0) x0) = (d3 (d2 x0 x0) x0))).trans ((e44 x0 x0) : (d3 (d2 x0 x0) x0) = x0))
  have e162 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op x0 h)) (e120 x1 x2 x0).symm) : (op x0 x1) = (op x0 (i1 (op x1 (op x2 x1)) x0))).trans ((e32 x0 (op x1 (op x2 x1))) : (op x0 (i1 (op x1 (op x2 x1)) x0)) = (d1 (op x1 (op x2 x1)) (i1 (op x1 (op x2 x1)) x0)))).trans ((congrArg (fun (h : M) => (d1 (op x1 (op x2 x1)) h)) (e120 x1 x2 x0)) : (d1 (op x1 (op x2 x1)) (i1 (op x1 (op x2 x1)) x0)) = (d1 (op x1 (op x2 x1)) x1))).trans ((e13 x1 (op x2 x1)) : (d1 (op x1 (op x2 x1)) x1) = (op x2 x1)))
  have e206 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 x2 x1) := fun x0 x1 x2 => (((e162 (op x2 (op x0 x2)) x1 x0).symm : (op x0 x1) = (op (op x2 (op x0 x2)) x1)).trans ((e45 x2 x0 x1) : (op (op x2 (op x0 x2)) x1) = (d2 x2 x1)))
  have e229 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e206 x0 x1 (d3 x2 x1)) : (op x0 x1) = (d2 (d3 x2 x1) x1)).trans ((e43 x2 x1) : (d2 (d3 x2 x1) x1) = x2))
  intro ua ub
  exact (e229 ua ua ua).symm.trans (e229 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 (op x2 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x2) (op (op x1 (op x0 x0)) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x2) (op (op x1 (op x0 x0)) x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c910 (op c900 c900)) c900) = (op (op c910 (op c901 c901)) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op (op x0 (op x2 x2)) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) x1) (op (op x0 (op x2 x2)) x2)) x0) = x2)
    have s2_4 : (op (op c910 (op c900 c900)) c900) = (op (op c910 (op c901 c901)) c901) := (hyp : (op (op c910 (op c900 c900)) c900) = (op (op c910 (op c901 c901)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c910) c900) (op (op c910 (op c900 c900)) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c910) c900) h) c910)) s2_4) : (op (op (op (op c910 c910) c900) (op (op c910 (op c900 c900)) c900)) c910) = (op (op (op (op c910 c910) c900) (op (op c910 (op c901 c901)) c901)) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 c910) c900) (op (op c910 (op c901 c901)) c901)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (op (i1 x2 x1) (i1 x2 x1))) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x0 x0)) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x0 x0)) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x1 (op x0 x0)) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x1 (op x0 x0)) x0) x1) x0 (e2 x1 (op (op x1 (op x0 x0)) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op (op x0 (op x2 x2)) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) x1) (op (op x0 (op x2 x2)) x2)) x0) = x2)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x1 x1)) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 (op x1 x1)) x1) x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) x1) = (d1 x1 x0) := fun x0 x1 => ((e8 x1 x0).symm : (op (op x0 (op x1 x1)) x1) = (d1 x1 x0))
  have e10 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e8 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op (op x1 (op x0 x0)) x0) x1)).trans ((e6 x1 x0) : (i1 (op (op x1 (op x0 x0)) x0) x1) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (d1 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) x1) h) x0)) (e9 x0 x2).symm) : (op (op (op (op x0 x0) x1) (d1 x2 x0)) x0) = (op (op (op (op x0 x0) x1) (op (op x0 (op x2 x2)) x2)) x0)).trans ((e4 x0 x1 x2) : (op (op (op (op x0 x0) x1) (op (op x0 (op x2 x2)) x2)) x0) = x2))
  have e16 : ∀ (x0 x1 x3 : M), (op (op (op x0 x0) x1) (d1 (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 x0) x1) (d1 h x0)), (e15 x0 x1 h)⟩) (op (op (op x0 x0) x1) (d1 (op x3 x0) x0)) x3 (e15 x0 x1 (op x3 x0))
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x1) x0) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op (op x1 x1) x0) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (op x1 x1) x0) (d1 x0 x1)) x1)).trans ((e15 x1 x0 x0) : (op (op (op (op x1 x1) x0) (d1 x0 x1)) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (op x1 x1) (op x0 x1)) (d1 (op x0 x1) x1))).trans ((e16 x1 (op x0 x1) x0) : (op (op (op x1 x1) (op x0 x1)) (d1 (op x0 x1) x1)) = x0))
  have e22 : ∀ (x0 x1 x3 : M), (d1 (op (op (op (op x0 x0) x1) x3) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op (op x0 x0) x1) h) x0)) (fun (h : M) => ⟨(d1 h x0), (e15 x0 x1 h)⟩) (d1 (op (op (op (op x0 x0) x1) x3) x0) x0) x3 (e15 x0 x1 (op (op (op (op x0 x0) x1) x3) x0))
  have e23 : ∀ (x0 x1 x2 : M), (d1 (op (op (op (op x0 x0) x1) x2) x0) x0) = x2 := fun x0 x1 x2 => ((e22 x0 x1 x2) : (d1 (op (op (op (op x0 x0) x1) x2) x0) x0) = x2)
  have e29 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 (op x0 x0))) = (op x1 x0) := fun x0 x1 => (((e9 (d2 x1 (op x0 x0)) x0).symm : (d1 x0 (d2 x1 (op x0 x0))) = (op (op (d2 x1 (op x0 x0)) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e19 x1 (op x0 x0))) : (op (op (d2 x1 (op x0 x0)) (op x0 x0)) x0) = (op x1 x0)))
  have e31 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 (d1 x1 x0) x1) := fun x0 x1 => (((e20 (op x0 (op x1 x1)) x1).symm : (op x0 (op x1 x1)) = (d2 (op (op x0 (op x1 x1)) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e9 x0 x1)) : (d2 (op (op x0 (op x1 x1)) x1) x1) = (d2 (d1 x1 x0) x1)))
  have e53 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op h (op x1 x1)) (op x1 x1))) (e15 x1 (op x1 x1) x0).symm) : (d1 (op x0 (op x1 x1)) (op x1 x1)) = (d1 (op (op (op (op (op x1 x1) (op x1 x1)) (d1 x0 x1)) x1) (op x1 x1)) (op x1 x1))).trans ((e23 (op x1 x1) (d1 x0 x1) x1) : (d1 (op (op (op (op (op x1 x1) (op x1 x1)) (d1 x0 x1)) x1) (op x1 x1)) (op x1 x1)) = x1))
  have e94 : ∀ (x0 x1 : M), (d1 (d2 (d1 x0 x1) x0) (op x0 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e31 x1 x0).symm) : (d1 (d2 (d1 x0 x1) x0) (op x0 x0)) = (d1 (op x1 (op x0 x0)) (op x0 x0))).trans ((e53 x1 x0) : (d1 (op x1 (op x0 x0)) (op x0 x0)) = x0))
  have e101 : ∀ (x0 x1 : M), (d1 x0 (op x1 x1)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e20 x0 x1).symm) : (d1 x0 (op x1 x1)) = (d1 (d2 (op x0 x1) x1) (op x1 x1))).trans ((congrArg (fun (h : M) => (d1 (d2 h x1) (op x1 x1))) (e29 x1 x0).symm) : (d1 (d2 (op x0 x1) x1) (op x1 x1)) = (d1 (d2 (d1 x1 (d2 x0 (op x1 x1))) x1) (op x1 x1)))).trans ((e94 x1 (d2 x0 (op x1 x1))) : (d1 (d2 (d1 x1 (d2 x0 (op x1 x1))) x1) (op x1 x1)) = x1))
  have e109 : ∀ (x0 x1 : M), (i1 x0 (op x0 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op x0 x0))) (e101 x1 x0).symm) : (i1 x0 (op x0 x0)) = (i1 (d1 x1 (op x0 x0)) (op x0 x0))).trans ((e10 x1 (op x0 x0)) : (i1 (d1 x1 (op x0 x0)) (op x0 x0)) = x1))
  intro ua ub
  exact (e109 ua ua).symm.trans (e109 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x2) (op (op x1 (op x0 x0)) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

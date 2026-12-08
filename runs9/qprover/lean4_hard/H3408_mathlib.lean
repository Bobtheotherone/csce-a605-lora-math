import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x2)) (op (op x0 (op x1 x0)) x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x2)) (op (op x0 (op x1 x0)) x0))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 (op c910 c900)) c900) = (op (op c901 (op c910 c901)) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 (op x0 x2)) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 (op x0 x2)) x2))) x0) = x2)
    have s2_4 : (op (op c900 (op c910 c900)) c900) = (op (op c901 (op c910 c901)) c901) := (hyp : (op (op c900 (op c910 c900)) c900) = (op (op c901 (op c910 c901)) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op (op c910 (op c910 c900)) (op (op c900 (op c910 c900)) c900))) c910)).trans ((congrArg (fun (h : M) => (op (op c910 (op (op c910 (op c910 c900)) h)) c910)) s2_4) : (op (op c910 (op (op c910 (op c910 c900)) (op (op c900 (op c910 c900)) c900))) c910) = (op (op c910 (op (op c910 (op c910 c900)) (op (op c901 (op c910 c901)) c901))) c910))).trans ((s2_3 c910 c900 c901) : (op (op c910 (op (op c910 (op c910 c900)) (op (op c901 (op c910 c901)) c901))) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op x1 (i1 x2 x1))) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x1 x0)) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x1 x0)) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x1 x0)) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 (op x1 x0)) x0) x1) x0 (e2 x1 (op (op x0 (op x1 x0)) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 (op x0 x2)) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 (op x0 x2)) x2))) x0) = x2)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x1 x0)) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 (op x1 x0)) x0) x1) = x0)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x0)) x0) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) x0) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op x0 (op x1 x0)) x0) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e8 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op (op x0 (op x1 x0)) x0) x1)).trans ((e6 x0 x1) : (i1 (op (op x0 (op x1 x0)) x0) x1) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) (d1 x2 x0))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 x1)) h)) x0)) (e9 x2 x0).symm) : (op (op x0 (op (op x0 (op x0 x1)) (d1 x2 x0))) x0) = (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 (op x0 x2)) x2))) x0)).trans ((e4 x0 x1 x2) : (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 (op x0 x2)) x2))) x0) = x2))
  have e17 : ∀ (x0 x1 x3 : M), (op x0 (op (op x0 (op x0 x1)) (d1 (op x3 x0) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (op (op x0 (op x0 x1)) (d1 h x0))), (e16 x0 x1 h)⟩) (op x0 (op (op x0 (op x0 x1)) (d1 (op x3 x0) x0))) x3 (e16 x0 x1 (op x3 x0))
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (op x1 (op x1 x0)) (d1 x0 x1))) := ⟨fun x0 x1 => (op x1 (op (op x1 (op x1 x0)) (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e18 x0 x1)) : (op (d2 x0 x1) x1) = (op (op x1 (op (op x1 (op x1 x0)) (d1 x0 x1))) x1)).trans ((e16 x1 x0 x0) : (op (op x1 (op (op x1 (op x1 x0)) (d1 x0 x1))) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e18 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op x1 (op (op x1 (op x1 (op x0 x1))) (d1 (op x0 x1) x1)))).trans ((e17 x1 (op x0 x1) x0) : (op x1 (op (op x1 (op x1 (op x0 x1))) (d1 (op x0 x1) x1))) = x0))
  have e22 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0))) = x2 := fun x0 x1 x2 => ((e17 x0 x1 x2) : (op x0 (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0))) = x2)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (op x1 x0)) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (op (op x0 (d3 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e24 x1 x0)) : (op (op x0 (d3 x1 x0)) x0) = (op (op x0 (op (op x0 (op x0 x1)) (d1 x1 x0))) x0)).trans ((e16 x0 x1 x1) : (op (op x0 (op (op x0 (op x0 x1)) (d1 x1 x0))) x0) = x1))
  have e29 : ∀ (x0 x1 x3 : M), (d1 (op (op x0 (op (op x0 (op x0 x1)) x3)) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op x0 (op (op x0 (op x0 x1)) h)) x0)) (fun (h : M) => ⟨(d1 h x0), (e16 x0 x1 h)⟩) (d1 (op (op x0 (op (op x0 (op x0 x1)) x3)) x0) x0) x3 (e16 x0 x1 (op (op x0 (op (op x0 (op x0 x1)) x3)) x0))
  have e30 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e29 x0 x1 x2) : (d1 (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) x0) = x2)
  have e36 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d1 x0 (d2 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e20 x1 x0).symm) : (op (op x0 x1) x0) = (op (op x0 (op (d2 x1 x0) x0)) x0)).trans ((e9 x0 (d2 x1 x0)) : (op (op x0 (op (d2 x1 x0) x0)) x0) = (d1 x0 (d2 x1 x0))))
  have e47 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((e21 (op x0 (d3 x1 x0)) x0).symm : (op x0 (d3 x1 x0)) = (d2 (op (op x0 (d3 x1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e26 x0 x1)) : (d2 (op (op x0 (d3 x1 x0)) x0) x0) = (d2 x1 x0)))
  have e129 : ∀ (x0 x1 : M), (d1 (d1 x0 (op x0 (op x0 x1))) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e9 x0 (op x0 (op x0 x1))).symm) : (d1 (d1 x0 (op x0 (op x0 x1))) x0) = (d1 (op (op x0 (op (op x0 (op x0 x1)) x0)) x0) x0)).trans ((e30 x0 x1 x0) : (d1 (op (op x0 (op (op x0 (op x0 x1)) x0)) x0) x0) = x0))
  have e148 : ∀ (x0 x1 : M), (d1 x0 (d2 (d3 x1 x0) x0)) = x1 := fun x0 x1 => ((((e36 x0 (d3 x1 x0)).symm : (d1 x0 (d2 (d3 x1 x0) x0)) = (op (op x0 (d3 x1 x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e47 x0 x1)) : (op (op x0 (d3 x1 x0)) x0) = (op (d2 x1 x0) x0))).trans ((e20 x1 x0) : (op (d2 x1 x0) x0) = x1))
  have e190 : ∀ (x0 x1 : M), (d1 (d1 x0 (op x0 x1)) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (d1 x0 (op x0 h)) x0)) (e22 x0 x0 x1).symm) : (d1 (d1 x0 (op x0 x1)) x0) = (d1 (d1 x0 (op x0 (op x0 (op (op x0 (op x0 x0)) (d1 (op x1 x0) x0))))) x0)).trans ((e129 x0 (op (op x0 (op x0 x0)) (d1 (op x1 x0) x0))) : (d1 (d1 x0 (op x0 (op x0 (op (op x0 (op x0 x0)) (d1 (op x1 x0) x0))))) x0) = x0))
  have e202 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (d1 x0 h) x0)) (e22 x0 x0 x1).symm) : (d1 (d1 x0 x1) x0) = (d1 (d1 x0 (op x0 (op (op x0 (op x0 x0)) (d1 (op x1 x0) x0)))) x0)).trans ((e190 x0 (op (op x0 (op x0 x0)) (d1 (op x1 x0) x0))) : (d1 (d1 x0 (op x0 (op (op x0 (op x0 x0)) (d1 (op x1 x0) x0)))) x0) = x0))
  have e211 : ∀ (x0 x1 : M), (d1 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e148 x1 x0).symm) : (d1 x0 x1) = (d1 (d1 x1 (d2 (d3 x0 x1) x1)) x1)).trans ((e202 x1 (d2 (d3 x0 x1) x1)) : (d1 (d1 x1 (d2 (d3 x0 x1) x1)) x1) = x1))
  have e214 : ∀ (x0 x1 : M), (i1 x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0)) (e211 x1 x0).symm) : (i1 x0 x0) = (i1 (d1 x1 x0) x0)).trans ((e10 x1 x0) : (i1 (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e214 ua ua).symm.trans (e214 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x2)) (op (op x0 (op x1 x0)) x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

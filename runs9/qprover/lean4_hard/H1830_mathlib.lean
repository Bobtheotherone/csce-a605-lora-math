import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 x3)) x1) (op (op x0 x1) (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 x3)) x1) (op (op x0 x1) (op x1 x0))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) (op c910 c900)) = (op (op c901 c910) (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) x0) (op (op x3 x0) (op x0 x3))) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 x2)) x0) (op (op x3 x0) (op x0 x3))) x0) = x3)
    have s2_4 : (op (op c900 c910) (op c910 c900)) = (op (op c901 c910) (op c910 c901)) := (hyp : (op (op c900 c910) (op c910 c900)) = (op (op c901 c910) (op c910 c901)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op c910 (op c900 c900)) c910) (op (op c900 c910) (op c910 c900))) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c900 c900)) c910) h) c910)) s2_4) : (op (op (op (op c910 (op c900 c900)) c910) (op (op c900 c910) (op c910 c900))) c910) = (op (op (op (op c910 (op c900 c900)) c910) (op (op c901 c910) (op c910 c901))) c910))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op (op c910 (op c900 c900)) c910) (op (op c901 c910) (op c910 c901))) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) (op x1 x0)) x1) x0 (e2 x1 (op (op x0 x1) (op x1 x0)))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) x0) (op (op x3 x0) (op x0 x3))) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 x2)) x0) (op (op x3 x0) (op x0 x3))) x0) = x3)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) (op x1 x0)) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (op x1 (i1 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op h x1) (op x1 h)), (e6 h x1)⟩) (op (op (i1 x2 x1) x1) (op x1 (i1 x2 x1))) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x0)) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op x0 x1) (op x1 x0)) = (d1 x0 x1))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (i1 x0 x1) x1) (op x1 (i1 x0 x1)))).trans ((e7 x1 x0) : (op (op (i1 x0 x1) x1) (op x1 (i1 x0 x1))) = x0))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) x0) (d1 x3 x0)) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x1 x2)) x0) h) x0)) (e9 x3 x0).symm) : (op (op (op (op x0 (op x1 x2)) x0) (d1 x3 x0)) x0) = (op (op (op (op x0 (op x1 x2)) x0) (op (op x3 x0) (op x0 x3))) x0)).trans ((e4 x0 x1 x2 x3) : (op (op (op (op x0 (op x1 x2)) x0) (op (op x3 x0) (op x0 x3))) x0) = x3))
  have e18 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 (op x1 x2)) x0) (d1 (op x4 x0) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op x1 x2)) x0) (d1 h x0)), (e17 x0 x1 x2 h)⟩) (op (op (op x0 (op x1 x2)) x0) (d1 (op x4 x0) x0)) x4 (e17 x0 x1 x2 (op x4 x0))
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 (op x0 x0)) x1) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op (op x1 (op x0 x0)) x1) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (op x1 (op x0 x0)) x1) (d1 x0 x1)) x1)).trans ((e17 x1 x0 x0 x0) : (op (op (op (op x1 (op x0 x0)) x1) (d1 x0 x1)) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (op x1 (op (op x0 x1) (op x0 x1))) x1) (d1 (op x0 x1) x1))).trans ((e18 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op x1 (op (op x0 x1) (op x0 x1))) x1) (d1 (op x0 x1) x1)) = x0))
  have e23 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) x0) (d1 (op x3 x0) x0)) = x3 := fun x0 x1 x2 x3 => ((e18 x0 x1 x2 x3) : (op (op (op x0 (op x1 x2)) x0) (d1 (op x3 x0) x0)) = x3)
  have e32 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (d1 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) x0) (d1 x2 x0)) x0)) (e17 x0 x0 x0 x1).symm) : (op (op (op (op x0 x1) x0) (d1 x2 x0)) x0) = (op (op (op (op x0 (op (op (op (op x0 (op x0 x0)) x0) (d1 x1 x0)) x0)) x0) (d1 x2 x0)) x0)).trans ((e17 x0 (op (op (op x0 (op x0 x0)) x0) (d1 x1 x0)) x0 x2) : (op (op (op (op x0 (op (op (op (op x0 (op x0 x0)) x0) (d1 x1 x0)) x0)) x0) (d1 x2 x0)) x0) = x2))
  have e35 : ∀ (x0 x1 : M), (op (op x0 (d2 x1 x0)) x1) = (d1 x0 (d2 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (d2 x1 x0)) h)) (e21 x1 x0).symm) : (op (op x0 (d2 x1 x0)) x1) = (op (op x0 (d2 x1 x0)) (op (d2 x1 x0) x0))).trans ((e9 x0 (d2 x1 x0)) : (op (op x0 (d2 x1 x0)) (op (d2 x1 x0) x0)) = (d1 x0 (d2 x1 x0))))
  have e58 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (d1 (op x2 x0) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) (d1 (op x2 x0) x0))) (e17 x0 x0 x0 x1).symm) : (op (op (op x0 x1) x0) (d1 (op x2 x0) x0)) = (op (op (op x0 (op (op (op (op x0 (op x0 x0)) x0) (d1 x1 x0)) x0)) x0) (d1 (op x2 x0) x0))).trans ((e23 x0 (op (op (op x0 (op x0 x0)) x0) (d1 x1 x0)) x0 x2) : (op (op (op x0 (op (op (op (op x0 (op x0 x0)) x0) (d1 x1 x0)) x0)) x0) (d1 (op x2 x0) x0)) = x2))
  have e86 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) x2) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x0) h) x0)) (e11 x2 x0).symm) : (op (op (op (op x0 x1) x0) x2) x0) = (op (op (op (op x0 x1) x0) (d1 (i1 x2 x0) x0)) x0)).trans ((e32 x0 x1 (i1 x2 x0)) : (op (op (op (op x0 x1) x0) (d1 (i1 x2 x0) x0)) x0) = (i1 x2 x0)))
  have e116 : ∀ (x0 x1 : M), (op (op (d1 x0 (d2 x0 x0)) (d1 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (d1 x1 x0)) x0)) (e35 x0 x0).symm) : (op (op (d1 x0 (d2 x0 x0)) (d1 x1 x0)) x0) = (op (op (op (op x0 (d2 x0 x0)) x0) (d1 x1 x0)) x0)).trans ((e32 x0 (d2 x0 x0) x1) : (op (op (op (op x0 (d2 x0 x0)) x0) (d1 x1 x0)) x0) = x1))
  have e125 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (d2 x2 (d1 (op x2 x0) x0)) := fun x0 x1 x2 => (((e22 (op (op x0 x1) x0) (d1 (op x2 x0) x0)).symm : (op (op x0 x1) x0) = (d2 (op (op (op x0 x1) x0) (d1 (op x2 x0) x0)) (d1 (op x2 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x2 x0) x0))) (e58 x0 x1 x2)) : (d2 (op (op (op x0 x1) x0) (d1 (op x2 x0) x0)) (d1 (op x2 x0) x0)) = (d2 x2 (d1 (op x2 x0) x0))))
  have e213 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (op (op x0 x2) x0) := fun x0 x1 x2 => (((((e22 (op (op x0 x1) x0) x0).symm : (op (op x0 x1) x0) = (d2 (op (op (op x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 (op (op (op x0 x1) x0) x0) h)) (e11 x0 x0).symm) : (d2 (op (op (op x0 x1) x0) x0) x0) = (d2 (op (op (op x0 x1) x0) x0) (d1 (i1 x0 x0) x0)))).trans ((congrArg (fun (h : M) => (d2 (op (op (op x0 x1) x0) x0) (d1 h x0))) (e86 x0 x1 x0).symm) : (d2 (op (op (op x0 x1) x0) x0) (d1 (i1 x0 x0) x0)) = (d2 (op (op (op x0 x1) x0) x0) (d1 (op (op (op (op x0 x1) x0) x0) x0) x0)))).trans ((e125 x0 x2 (op (op (op x0 x1) x0) x0)).symm : (d2 (op (op (op x0 x1) x0) x0) (d1 (op (op (op (op x0 x1) x0) x0) x0) x0)) = (op (op x0 x2) x0)))
  have e230 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e22 (op x0 x1) x0).symm : (op x0 x1) = (d2 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e213 x0 x2 x1).symm) : (d2 (op (op x0 x1) x0) x0) = (d2 (op (op x0 x2) x0) x0))).trans ((e22 (op x0 x2) x0) : (d2 (op (op x0 x2) x0) x0) = (op x0 x2)))
  have e262 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 (d2 x0 x0)) x1) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x0)) (e230 (d1 x0 (d2 x0 x0)) (d1 x2 x0) x1).symm) : (op (op (d1 x0 (d2 x0 x0)) x1) x0) = (op (op (d1 x0 (d2 x0 x0)) (d1 x2 x0)) x0)).trans ((e116 x0 x2) : (op (op (d1 x0 (d2 x0 x0)) (d1 x2 x0)) x0) = x2))
  intro ua ub
  exact (e262 ua ua ua).symm.trans (e262 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 x3)) x1) (op (op x0 x1) (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

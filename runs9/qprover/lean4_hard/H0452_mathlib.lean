import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op x0 (op (op x1 x0) x1))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op x0 (op (op x1 x0) x1))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op (op c910 c900) c910)) = (op c901 (op (op c910 c901) c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) (op x2 (op (op x0 x2) x0))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) x0) (op x2 (op (op x0 x2) x0))) x0) = x2)
    have s2_4 : (op c900 (op (op c910 c900) c910)) = (op c901 (op (op c910 c901) c910)) := (hyp : (op c900 (op (op c910 c900) c910)) = (op c901 (op (op c910 c901) c910)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 (op c910 c900)) c910) (op c900 (op (op c910 c900) c910))) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c910 c900)) c910) h) c910)) s2_4) : (op (op (op (op c910 (op c910 c900)) c910) (op c900 (op (op c910 c900) c910))) c910) = (op (op (op (op c910 (op c910 c900)) c910) (op c901 (op (op c910 c901) c910))) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 (op c910 c900)) c910) (op c901 (op (op c910 c901) c910))) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op x1 (i1 x2 x1)) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x1 x0) x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x1 x0) x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op (op x1 x0) x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op (op x1 x0) x1)) x1) x0 (e2 x1 (op x0 (op (op x1 x0) x1)))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) (op x2 (op (op x0 x2) x0))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) x0) (op x2 (op (op x0 x2) x0))) x0) = x2)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op (op x1 x0) x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op (op x1 x0) x1)) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op x1 (i1 x2 x1)) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op h (op (op x1 h) x1)), (e6 h x1)⟩) (op (i1 x2 x1) (op (op x1 (i1 x2 x1)) x1)) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x1 x0) x1)) := ⟨fun x0 x1 => (op x0 (op (op x1 x0) x1)), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x1)) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op (op x1 x0) x1)) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e8 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op x0 (op (op x1 x0) x1)) x1)).trans ((e6 x0 x1) : (i1 (op x0 (op (op x1 x0) x1)) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (i1 x0 x1) (op (op x1 (i1 x0 x1)) x1))).trans ((e7 x1 x0) : (op (i1 x0 x1) (op (op x1 (i1 x0 x1)) x1)) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) (d1 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x0 x1)) x0) h) x0)) (e9 x2 x0).symm) : (op (op (op (op x0 (op x0 x1)) x0) (d1 x2 x0)) x0) = (op (op (op (op x0 (op x0 x1)) x0) (op x2 (op (op x0 x2) x0))) x0)).trans ((e4 x0 x1 x2) : (op (op (op (op x0 (op x0 x1)) x0) (op x2 (op (op x0 x2) x0))) x0) = x2))
  have e16 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x0 x1)) x0) (d1 (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op x0 x1)) x0) (d1 h x0)), (e15 x0 x1 h)⟩) (op (op (op x0 (op x0 x1)) x0) (d1 (op x3 x0) x0)) x3 (e15 x0 x1 (op x3 x0))
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 (op x1 x0)) x1) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op (op x1 (op x1 x0)) x1) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op (op x0 (op x0 x1)) x0) (d1 x1 x0)) = (d2 x1 x0) := fun x0 x1 => ((e17 x1 x0).symm : (op (op (op x0 (op x0 x1)) x0) (d1 x1 x0)) = (d2 x1 x0))
  have e19 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (op x1 (op x1 x0)) x1) (d1 x0 x1)) x1)).trans ((e15 x1 x0 x0) : (op (op (op (op x1 (op x1 x0)) x1) (d1 x0 x1)) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (op x1 (op x1 (op x0 x1))) x1) (d1 (op x0 x1) x1))).trans ((e16 x1 (op x0 x1) x0) : (op (op (op x1 (op x1 (op x0 x1))) x1) (d1 (op x0 x1) x1)) = x0))
  have e21 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x0) (d1 (op x2 x0) x0)) = x2 := fun x0 x1 x2 => ((e16 x0 x1 x2) : (op (op (op x0 (op x0 x1)) x0) (d1 (op x2 x0) x0)) = x2)
  have e24 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) x2) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x0 x1)) x0) h) x0)) (e11 x2 x0).symm) : (op (op (op (op x0 (op x0 x1)) x0) x2) x0) = (op (op (op (op x0 (op x0 x1)) x0) (d1 (i1 x2 x0) x0)) x0)).trans ((e15 x0 x1 (i1 x2 x0)) : (op (op (op (op x0 (op x0 x1)) x0) (d1 (i1 x2 x0) x0)) x0) = (i1 x2 x0)))
  have e32 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x0) (d1 x2 x0)) = (d2 x2 x0) := fun x0 x1 x2 => (((e20 (op (op (op x0 (op x0 x1)) x0) (d1 x2 x0)) x0).symm : (op (op (op x0 (op x0 x1)) x0) (d1 x2 x0)) = (d2 (op (op (op (op x0 (op x0 x1)) x0) (d1 x2 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e15 x0 x1 x2)) : (d2 (op (op (op (op x0 (op x0 x1)) x0) (d1 x2 x0)) x0) x0) = (d2 x2 x0)))
  have e38 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x0) = (d2 (d2 x1 x0) (d1 x1 x0)) := fun x0 x1 => (((e20 (op (op x0 (op x0 x1)) x0) (d1 x1 x0)).symm : (op (op x0 (op x0 x1)) x0) = (d2 (op (op (op x0 (op x0 x1)) x0) (d1 x1 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (d2 h (d1 x1 x0))) (e18 x0 x1)) : (d2 (op (op (op x0 (op x0 x1)) x0) (d1 x1 x0)) (d1 x1 x0)) = (d2 (d2 x1 x0) (d1 x1 x0))))
  have e47 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x0) = (d2 x2 (d1 (op x2 x0) x0)) := fun x0 x1 x2 => (((e20 (op (op x0 (op x0 x1)) x0) (d1 (op x2 x0) x0)).symm : (op (op x0 (op x0 x1)) x0) = (d2 (op (op (op x0 (op x0 x1)) x0) (d1 (op x2 x0) x0)) (d1 (op x2 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x2 x0) x0))) (e21 x0 x1 x2)) : (d2 (op (op (op x0 (op x0 x1)) x0) (d1 (op x2 x0) x0)) (d1 (op x2 x0) x0)) = (d2 x2 (d1 (op x2 x0) x0))))
  have e85 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x0) x2) = (d2 (i1 x2 x0) x0) := fun x0 x1 x2 => (((e20 (op (op (op x0 (op x0 x1)) x0) x2) x0).symm : (op (op (op x0 (op x0 x1)) x0) x2) = (d2 (op (op (op (op x0 (op x0 x1)) x0) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e24 x0 x1 x2)) : (d2 (op (op (op (op x0 (op x0 x1)) x0) x2) x0) x0) = (d2 (i1 x2 x0) x0)))
  have e102 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x0) = (d2 (d2 x2 x0) (d1 x2 x0)) := fun x0 x1 x2 => (((e20 (op (op x0 (op x0 x1)) x0) (d1 x2 x0)).symm : (op (op x0 (op x0 x1)) x0) = (d2 (op (op (op x0 (op x0 x1)) x0) (d1 x2 x0)) (d1 x2 x0))).trans ((congrArg (fun (h : M) => (d2 h (d1 x2 x0))) (e32 x0 x1 x2)) : (d2 (op (op (op x0 (op x0 x1)) x0) (d1 x2 x0)) (d1 x2 x0)) = (d2 (d2 x2 x0) (d1 x2 x0))))
  have e113 : ∀ (x0 x1 : M), (d2 (d2 (d2 x0 x1) (d1 x0 x1)) x1) = (op x1 (op x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e38 x1 x0).symm) : (d2 (d2 (d2 x0 x1) (d1 x0 x1)) x1) = (d2 (op (op x1 (op x1 x0)) x1) x1)).trans ((e20 (op x1 (op x1 x0)) x1) : (d2 (op (op x1 (op x1 x0)) x1) x1) = (op x1 (op x1 x0))))
  have e241 : ∀ (x0 x1 x2 : M), (op (d2 x0 (d1 (op x0 x1) x1)) x2) = (d2 (i1 x2 x1) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e47 x1 x0 x0).symm) : (op (d2 x0 (d1 (op x0 x1) x1)) x2) = (op (op (op x1 (op x1 x0)) x1) x2)).trans ((e85 x1 x0 x2) : (op (op (op x1 (op x1 x0)) x1) x2) = (d2 (i1 x2 x1) x1)))
  have e306 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => ((((e20 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e102 x0 x1 x2)) : (d2 (op (op x0 (op x0 x1)) x0) x0) = (d2 (d2 (d2 x2 x0) (d1 x2 x0)) x0))).trans ((e113 x2 x0) : (d2 (d2 (d2 x2 x0) (d1 x2 x0)) x0) = (op x0 (op x0 x2))))
  have e311 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (op (d2 x0 x1) x2)) = (op (d2 x0 x1) x0) := fun x0 x1 x2 => (((e306 (d2 x0 x1) x1 x2).symm : (op (d2 x0 x1) (op (d2 x0 x1) x2)) = (op (d2 x0 x1) (op (d2 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e19 x0 x1)) : (op (d2 x0 x1) (op (d2 x0 x1) x1)) = (op (d2 x0 x1) x0)))
  have e1308 : ∀ (x0 x1 x2 : M), (d2 (i1 x0 x1) x1) = (d2 (i1 (d2 (i1 x2 x1) x1) x1) x1) := fun x0 x1 x2 => ((((((e241 x0 x1 x0).symm : (d2 (i1 x0 x1) x1) = (op (d2 x0 (d1 (op x0 x1) x1)) x0)).trans ((e311 x0 (d1 (op x0 x1) x1) x2).symm : (op (d2 x0 (d1 (op x0 x1) x1)) x0) = (op (d2 x0 (d1 (op x0 x1) x1)) (op (d2 x0 (d1 (op x0 x1) x1)) x2)))).trans ((congrArg (fun (h : M) => (op h (op (d2 x0 (d1 (op x0 x1) x1)) x2))) (e47 x1 x0 x0).symm) : (op (d2 x0 (d1 (op x0 x1) x1)) (op (d2 x0 (d1 (op x0 x1) x1)) x2)) = (op (op (op x1 (op x1 x0)) x1) (op (d2 x0 (d1 (op x0 x1) x1)) x2)))).trans ((congrArg (fun (h : M) => (op (op (op x1 (op x1 x0)) x1) h)) (e241 x0 x1 x2)) : (op (op (op x1 (op x1 x0)) x1) (op (d2 x0 (d1 (op x0 x1) x1)) x2)) = (op (op (op x1 (op x1 x0)) x1) (d2 (i1 x2 x1) x1)))).trans ((e85 x1 x0 (d2 (i1 x2 x1) x1)) : (op (op (op x1 (op x1 x0)) x1) (d2 (i1 x2 x1) x1)) = (d2 (i1 (d2 (i1 x2 x1) x1) x1) x1)))
  have e2019 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (i1 (d2 (i1 x2 x1) x1) x1) := fun x0 x1 x2 => ((((e19 (i1 x0 x1) x1).symm : (i1 x0 x1) = (op (d2 (i1 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e1308 x0 x1 x2)) : (op (d2 (i1 x0 x1) x1) x1) = (op (d2 (i1 (d2 (i1 x2 x1) x1) x1) x1) x1))).trans ((e19 (i1 (d2 (i1 x2 x1) x1) x1) x1) : (op (d2 (i1 (d2 (i1 x2 x1) x1) x1) x1) x1) = (i1 (d2 (i1 x2 x1) x1) x1)))
  have e2063 : ∀ (x0 x1 x2 : M), (i1 (d2 (i1 x0 x1) x1) x1) = x2 := fun x0 x1 x2 => (((e2019 (d1 x2 x1) x1 x0).symm : (i1 (d2 (i1 x0 x1) x1) x1) = (i1 (d1 x2 x1) x1)).trans ((e10 x2 x1) : (i1 (d1 x2 x1) x1) = x2))
  intro ua ub
  exact (e2063 ua ua ua).symm.trans (e2063 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op x0 (op (op x1 x0) x1))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

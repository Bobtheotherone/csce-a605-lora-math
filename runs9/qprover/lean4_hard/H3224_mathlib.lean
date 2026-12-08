import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x1) x1) (op x1 x0)) x0) (op x1 x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x1) x1) (op x1 x0)) x0) (op x1 x2)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op (op (op (op c910 c900) c910) c910) (op c910 c900)) c900) = (op (op (op (op (op c910 c901) c910) c910) (op c910 c901)) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x0) x0) (op x0 x1)) x1) (op x0 x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x0) x0) (op x0 x1)) x1) (op x0 x2)) = x1)
    have s2_4 : (op (op (op (op (op c910 c900) c910) c910) (op c910 c900)) c900) = (op (op (op (op (op c910 c901) c910) c910) (op c910 c901)) c901) := (hyp : (op (op (op (op (op c910 c900) c910) c910) (op c910 c900)) c900) = (op (op (op (op (op c910 c901) c910) c910) (op c910 c901)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op (op c910 c900) c910) c910) (op c910 c900)) c900) (op c910 c900))).trans ((congrArg (fun (h : M) => (op h (op c910 c900))) s2_4) : (op (op (op (op (op (op c910 c900) c910) c910) (op c910 c900)) c900) (op c910 c900)) = (op (op (op (op (op (op c910 c901) c910) c910) (op c910 c901)) c901) (op c910 c900)))).trans ((s2_3 c910 c901 c900) : (op (op (op (op (op (op c910 c901) c910) c910) (op c910 c901)) c901) (op c910 c900)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (op (op (op x1 (i1 x2 x1)) x1) x1) (op x1 (i1 x2 x1))) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op (op (op x1 x0) x1) x1) (op x1 x0)) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op (op (op x1 x0) x1) x1) (op x1 x0)) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op (op (op (op x1 x0) x1) x1) (op x1 x0)) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op (op (op (op x1 x0) x1) x1) (op x1 x0)) x0) x1) x0 (e2 x1 (op (op (op (op (op x1 x0) x1) x1) (op x1 x0)) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x0) x0) (op x0 x1)) x1) (op x0 x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x0) x0) (op x0 x1)) x1) (op x0 x2)) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op (op (op (op x0 x1) x0) x0) (op x0 x1)) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op (op (op (op x0 x1) x0) x0) (op x0 x1)) x1) x0) = x1)
  have e7 : ∀ (x0 x2 : M), (op (op (op (op (op x0 (i1 x2 x0)) x0) x0) (op x0 (i1 x2 x0))) (i1 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 h x0)) (fun (h : M) => ⟨(op (op (op (op (op x0 h) x0) x0) (op x0 h)) h), (e6 x0 h)⟩) (op (op (op (op (op x0 (i1 x2 x0)) x0) x0) (op x0 (i1 x2 x0))) (i1 x2 x0)) x2 (e6 x0 (i1 x2 x0))
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op (op x1 x0) x1) x1) (op x1 x0)) x0) := ⟨fun x0 x1 => (op (op (op (op (op x1 x0) x1) x1) (op x1 x0)) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op (op (op (op x0 x1) x0) x0) (op x0 x1)) x1) = (d1 x1 x0) := fun x0 x1 => ((e8 x1 x0).symm : (op (op (op (op (op x0 x1) x0) x0) (op x0 x1)) x1) = (d1 x1 x0))
  have e10 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e8 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op (op (op (op (op x1 x0) x1) x1) (op x1 x0)) x0) x1)).trans ((e6 x1 x0) : (i1 (op (op (op (op (op x1 x0) x1) x1) (op x1 x0)) x0) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (op (op (op x1 (i1 x0 x1)) x1) x1) (op x1 (i1 x0 x1))) (i1 x0 x1))).trans ((e7 x1 x0) : (op (op (op (op (op x1 (i1 x0 x1)) x1) x1) (op x1 (i1 x0 x1))) (i1 x0 x1)) = x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e9 x1 x0).symm) : (op (d1 x0 x1) (op x1 x2)) = (op (op (op (op (op (op x1 x0) x1) x1) (op x1 x0)) x0) (op x1 x2))).trans ((e4 x1 x0 x2) : (op (op (op (op (op (op x1 x0) x1) x1) (op x1 x0)) x0) (op x1 x2)) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e11 x0 x1).symm) : (op x0 (op x1 x2)) = (op (d1 (i1 x0 x1) x1) (op x1 x2))).trans ((e14 (i1 x0 x1) x1 x2) : (op (d1 (i1 x0 x1) x1) (op x1 x2)) = (i1 x0 x1)))
  have e20 : ∀ (x0 x1 x2 : M), (op (d1 x0 (d1 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 (d1 x1 x2)) h)) (e14 x1 x2 x0).symm) : (op (d1 x0 (d1 x1 x2)) x1) = (op (d1 x0 (d1 x1 x2)) (op (d1 x1 x2) (op x2 x0)))).trans ((e14 x0 (d1 x1 x2) (op x2 x0)) : (op (d1 x0 (d1 x1 x2)) (op (d1 x1 x2) (op x2 x0))) = x0))
  have e28 : ∀ (x0 x1 x2 : M), (i1 x0 (d1 x1 x2)) = (op x0 x1) := fun x0 x1 x2 => (((e20 (i1 x0 (d1 x1 x2)) x1 x2).symm : (i1 x0 (d1 x1 x2)) = (op (d1 (i1 x0 (d1 x1 x2)) (d1 x1 x2)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e11 x0 (d1 x1 x2))) : (op (d1 (i1 x0 (d1 x1 x2)) (d1 x1 x2)) x1) = (op x0 x1)))
  have e62 : ∀ (x0 x1 : M), (op (i1 (op (op (op x0 x1) x0) x0) x0) x1) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 (op (op (op x0 x1) x0) x0) x0 x1).symm) : (op (i1 (op (op (op x0 x1) x0) x0) x0) x1) = (op (op (op (op (op x0 x1) x0) x0) (op x0 x1)) x1)).trans ((e9 x0 x1) : (op (op (op (op (op x0 x1) x0) x0) (op x0 x1)) x1) = (d1 x1 x0)))
  have e63 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = (i1 (i1 (op (op (i1 x2 x0) x2) x2) x2) x0) := fun x0 x1 x2 => ((((e62 x2 (op x0 x1)).symm : (d1 (op x0 x1) x2) = (op (i1 (op (op (op x2 (op x0 x1)) x2) x2) x2) (op x0 x1))).trans ((e17 (i1 (op (op (op x2 (op x0 x1)) x2) x2) x2) x0 x1) : (op (i1 (op (op (op x2 (op x0 x1)) x2) x2) x2) (op x0 x1)) = (i1 (i1 (op (op (op x2 (op x0 x1)) x2) x2) x2) x0))).trans ((congrArg (fun (h : M) => (i1 (i1 (op (op h x2) x2) x2) x0)) (e17 x2 x0 x1)) : (i1 (i1 (op (op (op x2 (op x0 x1)) x2) x2) x2) x0) = (i1 (i1 (op (op (i1 x2 x0) x2) x2) x2) x0)))
  have e90 : ∀ (x0 x1 x2 x3 : M), (d1 (op (d1 x0 x1) x2) x3) = (d1 x0 x3) := fun x0 x1 x2 x3 => (((((e63 (d1 x0 x1) x2 x3) : (d1 (op (d1 x0 x1) x2) x3) = (i1 (i1 (op (op (i1 x3 (d1 x0 x1)) x3) x3) x3) (d1 x0 x1))).trans ((e28 (i1 (op (op (i1 x3 (d1 x0 x1)) x3) x3) x3) x0 x1) : (i1 (i1 (op (op (i1 x3 (d1 x0 x1)) x3) x3) x3) (d1 x0 x1)) = (op (i1 (op (op (i1 x3 (d1 x0 x1)) x3) x3) x3) x0))).trans ((congrArg (fun (h : M) => (op (i1 (op (op h x3) x3) x3) x0)) (e28 x3 x0 x1)) : (op (i1 (op (op (i1 x3 (d1 x0 x1)) x3) x3) x3) x0) = (op (i1 (op (op (op x3 x0) x3) x3) x3) x0))).trans ((e62 x3 x0) : (op (i1 (op (op (op x3 x0) x3) x3) x3) x0) = (d1 x0 x3)))
  have e120 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => ((((e10 (op (d1 x0 x1) x2) x0).symm : (op (d1 x0 x1) x2) = (i1 (d1 (op (d1 x0 x1) x2) x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e90 x0 x1 x2 x0)) : (i1 (d1 (op (d1 x0 x1) x2) x0) x0) = (i1 (d1 x0 x0) x0))).trans ((e10 x0 x0) : (i1 (d1 x0 x0) x0) = x0))
  have e126 : ∀ (x1 x2 x3 : M), (d1 (op x3 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(d1 h x1), (e120 h x1 x2)⟩) (d1 (op x3 x2) x1) x3 (e120 (op x3 x2) x1 x2)
  have e127 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => ((e126 x2 x1 x0) : (d1 (op x0 x1) x2) = x0)
  have e129 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e17 (d1 x0 x1) x2 x0).symm : (i1 (d1 x0 x1) x2) = (op (d1 x0 x1) (op x2 x0))).trans ((e120 x0 x1 (op x2 x0)) : (op (d1 x0 x1) (op x2 x0)) = x0))
  have e135 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x2) = (i1 (op (op (op x1 x0) x1) x1) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e62 x1 x0).symm) : (d1 (d1 x0 x1) x2) = (d1 (op (i1 (op (op (op x1 x0) x1) x1) x1) x0) x2)).trans ((e127 (i1 (op (op (op x1 x0) x1) x1) x1) x0 x2) : (d1 (op (i1 (op (op (op x1 x0) x1) x1) x1) x0) x2) = (i1 (op (op (op x1 x0) x1) x1) x1)))
  have e169 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (i1 (op (op (i1 x2 x0) x2) x2) x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d1 h x1)) (e127 x0 x0 x2).symm) : (d1 x0 x1) = (d1 (d1 (op x0 x0) x2) x1)).trans ((e135 (op x0 x0) x2 x1) : (d1 (d1 (op x0 x0) x2) x1) = (i1 (op (op (op x2 (op x0 x0)) x2) x2) x2))).trans ((congrArg (fun (h : M) => (i1 (op (op h x2) x2) x2)) (e17 x2 x0 x0)) : (i1 (op (op (op x2 (op x0 x0)) x2) x2) x2) = (i1 (op (op (i1 x2 x0) x2) x2) x2)))
  have e242 : ∀ (x0 x1 x2 : M), (op (i1 (op (op (i1 x0 x1) x0) x0) x0) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e169 x1 x0 x0).symm) : (op (i1 (op (op (i1 x0 x1) x0) x0) x0) x2) = (op (d1 x1 x0) x2)).trans ((e120 x1 x0 x2) : (op (d1 x1 x0) x2) = x1))
  have e282 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (d1 x0 x1)) (d1 x0 x1)) x0) x2) = x3 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op (op (op h (d1 x0 x1)) (d1 x0 x1)) x0) x2)) (e129 x0 x1 x3).symm) : (op (op (op (op x0 (d1 x0 x1)) (d1 x0 x1)) x0) x2) = (op (op (op (op (i1 (d1 x0 x1) x3) (d1 x0 x1)) (d1 x0 x1)) x0) x2)).trans ((congrArg (fun (h : M) => (op h x2)) (e28 (op (op (i1 (d1 x0 x1) x3) (d1 x0 x1)) (d1 x0 x1)) x0 x1).symm) : (op (op (op (op (i1 (d1 x0 x1) x3) (d1 x0 x1)) (d1 x0 x1)) x0) x2) = (op (i1 (op (op (i1 (d1 x0 x1) x3) (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1)) x2))).trans ((e242 (d1 x0 x1) x3 x2) : (op (i1 (op (op (i1 (d1 x0 x1) x3) (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1)) x2) = x3))
  intro ua ub
  exact (e282 ua ua ua ua).symm.trans (e282 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x1) x1) (op x1 x0)) x0) (op x1 x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

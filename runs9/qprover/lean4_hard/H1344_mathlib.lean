import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op (op x0 x1) x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op (op x0 x1) x0) x1)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op (op x2 x0) x2) x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op (op x2 x0) x2) x0)) x0) = x2)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 c900) (op (op (op c900 c910) c900) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 c900) (op h c910)) c910)) s2_4) : (op (op (op c910 c900) (op (op (op c900 c910) c900) c910)) c910) = (op (op (op c910 c900) (op (op (op c901 c910) c901) c910)) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op c910 c900) (op (op (op c901 c910) c901) c910)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c910) = (op (op c901 c910) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op (op x2 x0) x2) x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op (op x2 x0) x2) x0)) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
    have s4_8 : (op (op c900 c910) c910) = (op (op c901 c910) c910) := (hyp : (op (op c900 c910) c910) = (op (op c901 c910) c910))
    have s4_13 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x2 x0)) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op h x0)) x0)) (s4_6 x2 x0).symm) : (op (op (op x0 x1) (op x2 x0)) x0) = (op (op (op x0 x1) (op (op (op (i1 x2 x0) x0) (i1 x2 x0)) x0)) x0)).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op (op (op x0 x1) (op (op (op (i1 x2 x0) x0) (i1 x2 x0)) x0)) x0) = (i1 x2 x0)))
    have s4_22 : (i1 (op c900 c910) c910) = (i1 (op c901 c910) c910) := ((((s4_13 c910 c900 (op c900 c910)).symm : (i1 (op c900 c910) c910) = (op (op (op c910 c900) (op (op c900 c910) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 c900) h) c910)) s4_8) : (op (op (op c910 c900) (op (op c900 c910) c910)) c910) = (op (op (op c910 c900) (op (op c901 c910) c910)) c910))).trans ((s4_13 c910 c900 (op c901 c910)) : (op (op (op c910 c900) (op (op c901 c910) c910)) c910) = (i1 (op c901 c910) c910)))
    have s4_25 : (op c900 c910) = (op c901 c910) := (((((s4_6 (op c900 c910) c910).symm : (op c900 c910) = (op (op (i1 (op c900 c910) c910) c910) (i1 (op c900 c910) c910))).trans ((congrArg (fun (h : M) => (op (op h c910) (i1 (op c900 c910) c910))) s4_22) : (op (op (i1 (op c900 c910) c910) c910) (i1 (op c900 c910) c910)) = (op (op (i1 (op c901 c910) c910) c910) (i1 (op c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 (op c901 c910) c910) c910) h)) s4_22) : (op (op (i1 (op c901 c910) c910) c910) (i1 (op c900 c910) c910)) = (op (op (i1 (op c901 c910) c910) c910) (i1 (op c901 c910) c910)))).trans ((s4_6 (op c901 c910) c910) : (op (op (i1 (op c901 c910) c910) c910) (i1 (op c901 c910) c910)) = (op c901 c910)))
    have s4_28 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_13 c910 c900 c900).symm : (i1 c900 c910) = (op (op (op c910 c900) (op c900 c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 c900) h) c910)) s4_25) : (op (op (op c910 c900) (op c900 c910)) c910) = (op (op (op c910 c900) (op c901 c910)) c910))).trans ((s4_13 c910 c900 c901) : (op (op (op c910 c900) (op c901 c910)) c910) = (i1 c901 c910)))
    have s4_29 : c900 = c901 := (((((s4_6 c900 c910).symm : c900 = (op (op (i1 c900 c910) c910) (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op (op h c910) (i1 c900 c910))) s4_28) : (op (op (i1 c900 c910) c910) (i1 c900 c910)) = (op (op (i1 c901 c910) c910) (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) c910) h)) s4_28) : (op (op (i1 c901 c910) c910) (i1 c900 c910)) = (op (op (i1 c901 c910) c910) (i1 c901 c910)))).trans ((s4_6 c901 c910) : (op (op (i1 c901 c910) c910) (i1 c901 c910)) = c901))
    exact (s4_29 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 x1) x1) x1) x0 (e4 x1 (op (op x0 x1) x1))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op (op x2 x0) x2) x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op (op x2 x0) x2) x0)) x0) = x2)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x1) x1) = x0)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x0) (op (op (op x0 x1) x0) x1)) := ⟨fun x0 x1 => (op (op x1 x0) (op (op (op x0 x1) x0) x1)), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e24 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 x0) (op (op (op x0 x1) x0) x1)) x1)).trans ((e6 x1 x0 x0) : (op (op (op x1 x0) (op (op (op x0 x1) x0) x1)) x1) = x0))
  have e29 : ∀ (x0 x1 x3 : M), (op (op (op (op (op (op x0 x1) x3) x0) x0) (op (op (op x0 x1) x3) x0)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x1) h) x0)) (fun (h : M) => ⟨(op (op (op h x0) h) x0), (e6 x0 x1 h)⟩) (op (op (op (op (op (op x0 x1) x3) x0) x0) (op (op (op x0 x1) x3) x0)) x0) x3 (e6 x0 x1 (op (op (op x0 x1) x3) x0))
  obtain ⟨d2, e30⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 x1) x0) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) x0) x1), fun x0 x1 => rfl⟩
  have e32 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (d2 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x0)) (e30 x2 x0)) : (op (op (op x0 x1) (d2 x2 x0)) x0) = (op (op (op x0 x1) (op (op (op x2 x0) x2) x0)) x0)).trans ((e6 x0 x1 x2) : (op (op (op x0 x1) (op (op (op x2 x0) x2) x0)) x0) = x2))
  have e33 : ∀ (x0 x1 x2 : M), (d2 (op (op (op x0 x1) x2) x0) x0) = x2 := fun x0 x1 x2 => (((e30 (op (op (op x0 x1) x2) x0) x0) : (d2 (op (op (op x0 x1) x2) x0) x0) = (op (op (op (op (op (op x0 x1) x2) x0) x0) (op (op (op x0 x1) x2) x0)) x0)).trans ((e29 x0 x1 x2) : (op (op (op (op (op (op x0 x1) x2) x0) x0) (op (op (op x0 x1) x2) x0)) x0) = x2))
  have e47 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1) x1)) (e26 x0 x1).symm) : (i2 (op x0 x1) x1) = (i2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e10 (d1 x0 x1) x1) : (i2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e54 : ∀ (x0 x1 x3 : M), (op (op x0 x1) (d2 (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x1) (d2 h x0)), (e32 x0 x1 h)⟩) (op (op x0 x1) (d2 (op x3 x0) x0)) x3 (e32 x0 x1 (op x3 x0))
  have e55 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d2 (op x2 x0) x0)) = x2 := fun x0 x1 x2 => ((e54 x0 x1 x2) : (op (op x0 x1) (d2 (op x2 x0) x0)) = x2)
  have e115 : ∀ (x0 x1 : M), (i2 x0 (d2 (op x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (d2 (op x0 x1) x1))) (e55 x1 (d2 (op x0 x1) x1) x0).symm) : (i2 x0 (d2 (op x0 x1) x1)) = (i2 (op (op x1 (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1))).trans ((e10 x1 (d2 (op x0 x1) x1)) : (i2 (op (op x1 (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1)) = x1))
  have e178 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => ((((e47 (op x0 x1) x2).symm : (d1 (op x0 x1) x2) = (i2 (op (op x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (i2 (op (op x0 x1) x2) h)) (e33 x0 x1 x2).symm) : (i2 (op (op x0 x1) x2) x2) = (i2 (op (op x0 x1) x2) (d2 (op (op (op x0 x1) x2) x0) x0)))).trans ((e115 (op (op x0 x1) x2) x0) : (i2 (op (op x0 x1) x2) (d2 (op (op (op x0 x1) x2) x0) x0)) = x0))
  have e192 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e178 x0 x2 x1).symm) : (op x0 x1) = (op (d1 (op x0 x2) x1) x1)).trans ((e26 (op x0 x2) x1) : (op (d1 (op x0 x2) x1) x1) = (op x0 x2)))
  have e212 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) x2) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h x0)) (e192 (op x0 x1) (d2 x3 x0) x2).symm) : (op (op (op x0 x1) x2) x0) = (op (op (op x0 x1) (d2 x3 x0)) x0)).trans ((e32 x0 x1 x3) : (op (op (op x0 x1) (d2 x3 x0)) x0) = x3))
  intro ua ub
  exact (e212 ua ua ua ua).symm.trans (e212 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op (op x0 x1) x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

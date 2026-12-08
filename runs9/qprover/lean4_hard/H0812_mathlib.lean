import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op (op x0 x1) x1) x0) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op (op x0 x1) x1) x0) x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op (op c900 c910) c910) c900) = (op (op (op c901 c910) c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op (op (op x2 x0) x0) x2) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op (op (op x2 x0) x0) x2) x0)) = x2)
    have s2_4 : (op (op (op c900 c910) c910) c900) = (op (op (op c901 c910) c910) c901) := (hyp : (op (op (op c900 c910) c910) c900) = (op (op (op c901 c910) c910) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op c900 c910)) (op (op (op (op c900 c910) c910) c900) c910))).trans ((congrArg (fun (h : M) => (op (op c910 (op c900 c910)) (op h c910))) s2_4) : (op (op c910 (op c900 c910)) (op (op (op (op c900 c910) c910) c900) c910)) = (op (op c910 (op c900 c910)) (op (op (op (op c901 c910) c910) c901) c910)))).trans ((s2_3 c910 c900 c901) : (op (op c910 (op c900 c910)) (op (op (op (op c901 c910) c910) c901) c910)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (op (i1 x2 x1) x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x1) x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x1) x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) c911) = (op (op c901 c910) c911) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op (op (op x2 x0) x0) x2) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op (op (op x2 x0) x0) x2) x0)) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (op (op (i1 x0 x1) x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (op (i1 x0 x1) x1) x1) (i1 x0 x1)) = x0)
    have s4_8 : (op (op c900 c910) c911) = (op (op c901 c910) c911) := (hyp : (op (op c900 c910) c911) = (op (op c901 c910) c911))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op x2 x0)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) (op h x0))) (s4_6 x2 x0).symm) : (op (op x0 (op x1 x0)) (op x2 x0)) = (op (op x0 (op x1 x0)) (op (op (op (op (i1 x2 x0) x0) x0) (i1 x2 x0)) x0))).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op (op x0 (op x1 x0)) (op (op (op (op (i1 x2 x0) x0) x0) (i1 x2 x0)) x0)) = (i1 x2 x0)))
    have s4_20 : (i1 (op c900 c910) c911) = (i1 (op c901 c910) c911) := ((((s4_15 c911 c900 (op c900 c910)).symm : (i1 (op c900 c910) c911) = (op (op c911 (op c900 c911)) (op (op c900 c910) c911))).trans ((congrArg (fun (h : M) => (op (op c911 (op c900 c911)) h)) s4_8) : (op (op c911 (op c900 c911)) (op (op c900 c910) c911)) = (op (op c911 (op c900 c911)) (op (op c901 c910) c911)))).trans ((s4_15 c911 c900 (op c901 c910)) : (op (op c911 (op c900 c911)) (op (op c901 c910) c911)) = (i1 (op c901 c910) c911)))
    have s4_29 : (op c900 c910) = (op c901 c910) := (((((s4_6 (op c900 c910) c911).symm : (op c900 c910) = (op (op (op (i1 (op c900 c910) c911) c911) c911) (i1 (op c900 c910) c911))).trans ((congrArg (fun (h : M) => (op (op (op h c911) c911) (i1 (op c900 c910) c911))) s4_20) : (op (op (op (i1 (op c900 c910) c911) c911) c911) (i1 (op c900 c910) c911)) = (op (op (op (i1 (op c901 c910) c911) c911) c911) (i1 (op c900 c910) c911)))).trans ((congrArg (fun (h : M) => (op (op (op (i1 (op c901 c910) c911) c911) c911) h)) s4_20) : (op (op (op (i1 (op c901 c910) c911) c911) c911) (i1 (op c900 c910) c911)) = (op (op (op (i1 (op c901 c910) c911) c911) c911) (i1 (op c901 c910) c911)))).trans ((s4_6 (op c901 c910) c911) : (op (op (op (i1 (op c901 c910) c911) c911) c911) (i1 (op c901 c910) c911)) = (op c901 c910)))
    have s4_31 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_15 c910 c900 c900).symm : (i1 c900 c910) = (op (op c910 (op c900 c910)) (op c900 c910))).trans ((congrArg (fun (h : M) => (op (op c910 (op c900 c910)) h)) s4_29) : (op (op c910 (op c900 c910)) (op c900 c910)) = (op (op c910 (op c900 c910)) (op c901 c910)))).trans ((s4_15 c910 c900 c901) : (op (op c910 (op c900 c910)) (op c901 c910)) = (i1 c901 c910)))
    have s4_33 : c900 = c901 := (((((s4_6 c900 c910).symm : c900 = (op (op (op (i1 c900 c910) c910) c910) (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op (op (op h c910) c910) (i1 c900 c910))) s4_31) : (op (op (op (i1 c900 c910) c910) c910) (i1 c900 c910)) = (op (op (op (i1 c901 c910) c910) c910) (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op (op (op (i1 c901 c910) c910) c910) h)) s4_31) : (op (op (op (i1 c901 c910) c910) c910) (i1 c900 c910)) = (op (op (op (i1 c901 c910) c910) c910) (i1 c901 c910)))).trans ((s4_6 c901 c910) : (op (op (op (i1 c901 c910) c910) c910) (i1 c901 c910)) = c901))
    exact (s4_33 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x1) x2) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x2)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x2)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op (op (op x2 x0) x0) x2) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op (op (op x2 x0) x0) x2) x0)) = x2)
  have e9 : ∀ (x0 x1 x2 : M), (op (op (i2 x0 x1 x2) x1) x2) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (op (i2 x0 x1 x2) x1) x2) = x0)
  have e11 : ∀ (x1 x2 x3 : M), (op (i2 (op x3 x2) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (i2 h x1 x2) x1), (e9 h x1 x2)⟩) (op (i2 (op x3 x2) x1 x2) x1) x3 (e9 (op x3 x2) x1 x2)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (i2 x0 x0 x1) x0) := ⟨fun x0 x1 => (op (i2 x0 x0 x1) x0), fun x0 x1 => rfl⟩
  have e14 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e12 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (i2 x0 x0 x1) x0) x1)).trans ((e9 x0 x0 x1) : (op (op (i2 x0 x0 x1) x0) x1) = x0))
  have e15 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e12 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (i2 (op x0 x1) (op x0 x1) x1) (op x0 x1))).trans ((e11 (op x0 x1) x1 x0) : (op (i2 (op x0 x1) (op x0 x1) x1) (op x0 x1)) = x0))
  obtain ⟨d2, e35⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 x1) x1) x0) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) x0), fun x0 x1 => rfl⟩
  have e36 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x0) = (d2 x0 x1) := fun x0 x1 => ((e35 x0 x1).symm : (op (op (op x0 x1) x1) x0) = (d2 x0 x1))
  have e95 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (d2 x2 x0) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) (op h x0))) (e36 x2 x0).symm) : (op (op x0 (op x1 x0)) (op (d2 x2 x0) x0)) = (op (op x0 (op x1 x0)) (op (op (op (op x2 x0) x0) x2) x0))).trans ((e6 x0 x1 x2) : (op (op x0 (op x1 x0)) (op (op (op (op x2 x0) x0) x2) x0)) = x2))
  have e96 : ∀ (x0 x1 x3 : M), (op (d2 (op (op x0 (op x1 x0)) x3) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op x0 (op x1 x0)) h)) (fun (h : M) => ⟨(op (d2 h x0) x0), (e95 x0 x1 h)⟩) (op (d2 (op (op x0 (op x1 x0)) x3) x0) x0) x3 (e95 x0 x1 (op (op x0 (op x1 x0)) x3))
  have e97 : ∀ (x0 x1 x2 : M), (op (d2 (op (op x0 (op x1 x0)) x2) x0) x0) = x2 := fun x0 x1 x2 => ((e96 x0 x1 x2) : (op (d2 (op (op x0 (op x1 x0)) x2) x0) x0) = x2)
  have e100 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (d2 x2 x0) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op (d2 x2 x0) x0))) (e14 x1 x0).symm) : (op (op x0 x1) (op (d2 x2 x0) x0)) = (op (op x0 (op (d1 x1 x0) x0)) (op (d2 x2 x0) x0))).trans ((e95 x0 (d1 x1 x0) x2) : (op (op x0 (op (d1 x1 x0) x0)) (op (d2 x2 x0) x0)) = x2))
  obtain ⟨d3, e121⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e123 : ∀ (x0 x1 : M), (op (d2 (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 h x1) x1)) (e121 x0 x1)) : (op (d2 (d3 x0 x1) x1) x1) = (op (d2 (op (op x1 (op x0 x1)) x0) x1) x1)).trans ((e97 x1 x0 x0) : (op (d2 (op (op x1 (op x0 x1)) x0) x1) x1) = x0))
  have e145 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e15 (d2 (d3 x0 x1) x1) x1).symm : (d2 (d3 x0 x1) x1) = (d1 (op (d2 (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e123 x0 x1)) : (d1 (op (d2 (d3 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e250 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d3 x2 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e14 x2 x0).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (op (d1 x2 x0) x0))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (op h x0))) (e145 x2 x0).symm) : (op (op x0 x1) (op (d1 x2 x0) x0)) = (op (op x0 x1) (op (d2 (d3 x2 x0) x0) x0)))).trans ((e100 x0 x1 (d3 x2 x0)) : (op (op x0 x1) (op (d2 (d3 x2 x0) x0) x0)) = (d3 x2 x0)))
  have e253 : ∀ (x0 x1 x2 : M), (d3 x0 (d1 x1 x2)) = (op x1 x0) := fun x0 x1 x2 => (((e250 (d1 x1 x2) x2 x0).symm : (d3 x0 (d1 x1 x2)) = (op (op (d1 x1 x2) x2) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e14 x1 x2)) : (op (op (d1 x1 x2) x2) x0) = (op x1 x0)))
  have e254 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (d3 x2 x0) x2) := fun x0 x1 x2 => (((e15 (op x0 x1) x2).symm : (op x0 x1) = (d1 (op (op x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e250 x0 x1 x2)) : (d1 (op (op x0 x1) x2) x2) = (d1 (d3 x2 x0) x2)))
  have e278 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => ((((e254 (d1 x0 x1) x2 x0) : (op (d1 x0 x1) x2) = (d1 (d3 x0 (d1 x0 x1)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e253 x0 x0 x1)) : (d1 (d3 x0 (d1 x0 x1)) x0) = (d1 (op x0 x0) x0))).trans ((e15 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e289 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x2 x1) := fun x0 x1 x2 => ((((e250 x1 x0 x0).symm : (d3 x0 x1) = (op (op x1 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e254 x1 x0 x2)) : (op (op x1 x0) x0) = (op (d1 (d3 x2 x1) x2) x0))).trans ((e278 (d3 x2 x1) x2 x0) : (op (d1 (d3 x2 x1) x2) x0) = (d3 x2 x1)))
  have e303 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => ((((e145 x0 x1).symm : (d1 x0 x1) = (d2 (d3 x0 x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e289 x2 x1 x0).symm) : (d2 (d3 x0 x1) x1) = (d2 (d3 x2 x1) x1))).trans ((e145 x2 x1) : (d2 (d3 x2 x1) x1) = (d1 x2 x1)))
  have e310 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e278 x0 x0 x0).symm : x0 = (op (d1 x0 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e303 x1 x0 x0).symm) : (op (d1 x0 x0) x0) = (op (d1 x1 x0) x0))).trans ((e278 x1 x0 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e310 ua ua).symm.trans (e310 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op (op x0 x1) x1) x0) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

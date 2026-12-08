import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 x3)) x1) (op x1 (op (op x0 x1) x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 x3)) x1) (op x1 (op (op x0 x1) x0))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) x0) (op x0 (op (op x3 x0) x3))) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 x2)) x0) (op x0 (op (op x3 x0) x3))) x0) = x3)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op c910 (op c900 c900)) c910) (op c910 (op (op c900 c910) c900))) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c900 c900)) c910) (op c910 h)) c910)) s2_4) : (op (op (op (op c910 (op c900 c900)) c910) (op c910 (op (op c900 c910) c900))) c910) = (op (op (op (op c910 (op c900 c900)) c910) (op c910 (op (op c901 c910) c901))) c910))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op (op c910 (op c900 c900)) c910) (op c910 (op (op c901 c910) c901))) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) x0) x1) x0 (e2 x1 (op (op x0 x1) x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op c910 (op c911 c900)) = (op c910 (op c911 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) x0) (op x0 (op (op x3 x0) x3))) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 x2)) x0) (op x0 (op (op x3 x0) x3))) x0) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
    have s4_8 : (op c910 (op c911 c900)) = (op c910 (op c911 c901)) := (hyp : (op c910 (op c911 c900)) = (op c910 (op c911 c901)))
    have s4_13 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 (op (op x2 x0) x2))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) x0) (op x0 (op (op x2 x0) x2))) x0)) (s4_6 x1 x0).symm) : (op (op (op (op x0 x1) x0) (op x0 (op (op x2 x0) x2))) x0) = (op (op (op (op x0 (op (op (i1 x1 x0) x0) (i1 x1 x0))) x0) (op x0 (op (op x2 x0) x2))) x0)).trans ((s4_5 x0 (op (i1 x1 x0) x0) (i1 x1 x0) x2) : (op (op (op (op x0 (op (op (i1 x1 x0) x0) (i1 x1 x0))) x0) (op x0 (op (op x2 x0) x2))) x0) = x2))
    have s4_20 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 x2)) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x0) (op x0 h)) x0)) (s4_6 x2 x0).symm) : (op (op (op (op x0 x1) x0) (op x0 x2)) x0) = (op (op (op (op x0 x1) x0) (op x0 (op (op (i1 x2 x0) x0) (i1 x2 x0)))) x0)).trans ((s4_13 x0 x1 (i1 x2 x0)) : (op (op (op (op x0 x1) x0) (op x0 (op (op (i1 x2 x0) x0) (i1 x2 x0)))) x0) = (i1 x2 x0)))
    have s4_28 : (i1 (op c911 c900) c910) = (i1 (op c911 c901) c910) := ((((s4_20 c910 c900 (op c911 c900)).symm : (i1 (op c911 c900) c910) = (op (op (op (op c910 c900) c910) (op c910 (op c911 c900))) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c900) c910) h) c910)) s4_8) : (op (op (op (op c910 c900) c910) (op c910 (op c911 c900))) c910) = (op (op (op (op c910 c900) c910) (op c910 (op c911 c901))) c910))).trans ((s4_20 c910 c900 (op c911 c901)) : (op (op (op (op c910 c900) c910) (op c910 (op c911 c901))) c910) = (i1 (op c911 c901) c910)))
    have s4_29 : (op c911 c900) = (op c911 c901) := (((((s4_6 (op c911 c900) c910).symm : (op c911 c900) = (op (op (i1 (op c911 c900) c910) c910) (i1 (op c911 c900) c910))).trans ((congrArg (fun (h : M) => (op (op h c910) (i1 (op c911 c900) c910))) s4_28) : (op (op (i1 (op c911 c900) c910) c910) (i1 (op c911 c900) c910)) = (op (op (i1 (op c911 c901) c910) c910) (i1 (op c911 c900) c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 (op c911 c901) c910) c910) h)) s4_28) : (op (op (i1 (op c911 c901) c910) c910) (i1 (op c911 c900) c910)) = (op (op (i1 (op c911 c901) c910) c910) (i1 (op c911 c901) c910)))).trans ((s4_6 (op c911 c901) c910) : (op (op (i1 (op c911 c901) c910) c910) (i1 (op c911 c901) c910)) = (op c911 c901)))
    have s4_32 : (i1 c900 c911) = (i1 c901 c911) := ((((s4_20 c911 c900 c900).symm : (i1 c900 c911) = (op (op (op (op c911 c900) c911) (op c911 c900)) c911)).trans ((congrArg (fun (h : M) => (op (op (op (op c911 c900) c911) h) c911)) s4_29) : (op (op (op (op c911 c900) c911) (op c911 c900)) c911) = (op (op (op (op c911 c900) c911) (op c911 c901)) c911))).trans ((s4_20 c911 c900 c901) : (op (op (op (op c911 c900) c911) (op c911 c901)) c911) = (i1 c901 c911)))
    have s4_33 : c900 = c901 := (((((s4_6 c900 c911).symm : c900 = (op (op (i1 c900 c911) c911) (i1 c900 c911))).trans ((congrArg (fun (h : M) => (op (op h c911) (i1 c900 c911))) s4_32) : (op (op (i1 c900 c911) c911) (i1 c900 c911)) = (op (op (i1 c901 c911) c911) (i1 c900 c911)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c911) c911) h)) s4_32) : (op (op (i1 c901 c911) c911) (i1 c900 c911)) = (op (op (i1 c901 c911) c911) (i1 c901 c911)))).trans ((s4_6 c901 c911) : (op (op (i1 c901 c911) c911) (i1 c901 c911)) = c901))
    exact (s4_33 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op x1 (op x2 (i2 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op x2 x0))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op x2 x0))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) x0) (op x0 (op (op x3 x0) x3))) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 x2)) x0) (op x0 (op (op x3 x0) x3))) x0) = x3)
  have e8 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) x0) x1) = x0)
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (i2 x2 x0 x1))) = x2 := fun x0 x1 x2 => ((e4 x0 x1 x2) : (op x0 (op x1 (i2 x2 x0 x1))) = x2)
  have e12 : ∀ (x0 x1 x3 : M), (op x1 (i2 (op x0 x3) x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x1 (i2 h x0 x1)), (e9 x0 x1 h)⟩) (op x1 (i2 (op x0 x3) x0 x1)) x3 (e9 x0 x1 (op x0 x3))
  obtain ⟨d1, e13⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (i2 x0 x1 x0)) := ⟨fun x0 x1 => (op x0 (i2 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e13 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (i2 x1 x0 x1)))).trans ((e9 x0 x1 x1) : (op x0 (op x1 (i2 x1 x0 x1))) = x1))
  have e16 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e13 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (i2 (op x0 x1) x0 (op x0 x1)))).trans ((e12 x0 (op x0 x1) x1) : (op (op x0 x1) (i2 (op x0 x1) x0 (op x0 x1))) = x1))
  have e59 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 (op x1 x2)) x0) (op x0 (op (op (op x4 x0) x0) (op x4 x0)))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op x1 x2)) x0) (op x0 (op (op h x0) h))), (e6 x0 x1 x2 h)⟩) (op (op (op x0 (op x1 x2)) x0) (op x0 (op (op (op x4 x0) x0) (op x4 x0)))) x4 (e6 x0 x1 x2 (op x4 x0))
  have e60 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) x0) (op x0 (op (op (op x3 x0) x0) (op x3 x0)))) = x3 := fun x0 x1 x2 x3 => ((e59 x0 x1 x2 x3) : (op (op (op x0 (op x1 x2)) x0) (op x0 (op (op (op x3 x0) x0) (op x3 x0)))) = x3)
  have e66 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 (op (op x2 x0) x2))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) x0) (op x0 (op (op x2 x0) x2))) x0)) (e15 x0 x1).symm) : (op (op (op (op x0 x1) x0) (op x0 (op (op x2 x0) x2))) x0) = (op (op (op (op x0 (op x0 (d1 x1 x0))) x0) (op x0 (op (op x2 x0) x2))) x0)).trans ((e6 x0 x0 (d1 x1 x0) x2) : (op (op (op (op x0 (op x0 (d1 x1 x0))) x0) (op x0 (op (op x2 x0) x2))) x0) = x2))
  have e76 : ∀ (x0 x1 : M), (op x0 (op (op (op x1 x0) x0) (op x1 x0))) = (i1 x1 x0) := fun x0 x1 => (((e8 (op x0 (op (op (op x1 x0) x0) (op x1 x0))) x0).symm : (op x0 (op (op (op x1 x0) x0) (op x1 x0))) = (i1 (op (op (op x0 (op (op (op x1 x0) x0) (op x1 x0))) x0) (op x0 (op (op (op x1 x0) x0) (op x1 x0)))) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e60 x0 (op (op x1 x0) x0) (op x1 x0) x1)) : (i1 (op (op (op x0 (op (op (op x1 x0) x0) (op x1 x0))) x0) (op x0 (op (op (op x1 x0) x0) (op x1 x0)))) x0) = (i1 x1 x0)))
  have e92 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) (op x0 x1)) = (d1 (i1 x0 x1) x1) := fun x0 x1 => (((e16 x1 (op (op (op x0 x1) x1) (op x0 x1))).symm : (op (op (op x0 x1) x1) (op x0 x1)) = (d1 (op x1 (op (op (op x0 x1) x1) (op x0 x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e76 x1 x0)) : (d1 (op x1 (op (op (op x0 x1) x1) (op x0 x1))) x1) = (d1 (i1 x0 x1) x1)))
  have e293 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) x0) (op x0 (op (op (op x3 x0) x0) (op x3 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 x1) x0) (op x0 (op (op h x0) h))), (e66 x0 x1 h)⟩) (op (op (op x0 x1) x0) (op x0 (op (op (op x3 x0) x0) (op x3 x0)))) x3 (e66 x0 x1 (op x3 x0))
  have e294 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (i1 x2 x0)) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op x0 x1) x0) h)) (e15 x0 (i1 x2 x0)).symm) : (op (op (op x0 x1) x0) (i1 x2 x0)) = (op (op (op x0 x1) x0) (op x0 (d1 (i1 x2 x0) x0)))).trans ((congrArg (fun (h : M) => (op (op (op x0 x1) x0) (op x0 h))) (e92 x2 x0).symm) : (op (op (op x0 x1) x0) (op x0 (d1 (i1 x2 x0) x0))) = (op (op (op x0 x1) x0) (op x0 (op (op (op x2 x0) x0) (op x2 x0)))))).trans ((e293 x0 x1 x2) : (op (op (op x0 x1) x0) (op x0 (op (op (op x2 x0) x0) (op x2 x0)))) = x2))
  have e331 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i1 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (i1 x2 x1))) (e15 x1 x0).symm) : (op (op x0 x1) (i1 x2 x1)) = (op (op (op x1 (d1 x0 x1)) x1) (i1 x2 x1))).trans ((e294 x1 (d1 x0 x1) x2) : (op (op (op x1 (d1 x0 x1)) x1) (i1 x2 x1)) = x2))
  have e460 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x1 x2))) (e66 x2 x0 x0).symm) : (op x0 (i1 x1 x2)) = (op (op (op (op (op x2 x0) x2) (op x2 (op (op x0 x2) x0))) x2) (i1 x1 x2))).trans ((e331 (op (op (op x2 x0) x2) (op x2 (op (op x0 x2) x0))) x2 x1) : (op (op (op (op (op x2 x0) x2) (op x2 (op (op x0 x2) x0))) x2) (i1 x1 x2)) = x1))
  have e496 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e66 (i1 x1 x0) x0 x0).symm : x0 = (op (op (op (op (i1 x1 x0) x0) (i1 x1 x0)) (op (i1 x1 x0) (op (op x0 (i1 x1 x0)) x0))) (i1 x1 x0))).trans ((e460 (op (op (op (i1 x1 x0) x0) (i1 x1 x0)) (op (i1 x1 x0) (op (op x0 (i1 x1 x0)) x0))) x1 x0) : (op (op (op (op (i1 x1 x0) x0) (i1 x1 x0)) (op (i1 x1 x0) (op (op x0 (i1 x1 x0)) x0))) (i1 x1 x0)) = x1))
  intro ua ub
  exact (e496 ua ua).symm.trans (e496 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 x3)) x1) (op x1 (op (op x0 x1) x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

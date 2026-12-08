import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x1) (op x2 x3)) (op x1 (op (op x1 x2) x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x1) (op x2 x3)) (op x1 (op (op x1 x2) x0))) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) c900) = (op (op c910 c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x0) (op x1 x2)) (op x0 (op (op x0 x1) x3))) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 x0) (op x1 x2)) (op x0 (op (op x0 x1) x3))) x0) = x3)
    have s2_4 : (op (op c910 c911) c900) = (op (op c910 c911) c901) := (hyp : (op (op c910 c911) c900) = (op (op c910 c911) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900 c900).symm : c900 = (op (op (op (op c910 c910) (op c911 c900)) (op c910 (op (op c910 c911) c900))) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c910) (op c911 c900)) (op c910 h)) c910)) s2_4) : (op (op (op (op c910 c910) (op c911 c900)) (op c910 (op (op c910 c911) c900))) c910) = (op (op (op (op c910 c910) (op c911 c900)) (op c910 (op (op c910 c911) c901))) c910))).trans ((s2_3 c910 c911 c900 c901) : (op (op (op (op c910 c910) (op c911 c900)) (op c910 (op (op c910 c911) c901))) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c911 c900) c910) = (op (op c911 c901) c910) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x0) (op x1 x2)) (op x0 (op (op x0 x1) x3))) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 x0) (op x1 x2)) (op x0 (op (op x0 x1) x3))) x0) = x3)
    have s4_6 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i1 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e2 x0 x1 x2) : (op (op x0 x1) (i1 x2 x0 x1)) = x2)
    have s4_9 : ∀ (x0 x1 x2 x3 : M), (op x0 (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (i1 x1 (op x2 x3) (i1 x0 x2 x3)))) (s4_6 x2 x3 x0).symm) : (op x0 (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = (op (op (op x2 x3) (i1 x0 x2 x3)) (i1 x1 (op x2 x3) (i1 x0 x2 x3)))).trans ((s4_6 (op x2 x3) (i1 x0 x2 x3) x1) : (op (op (op x2 x3) (i1 x0 x2 x3)) (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = x1))
    have s4_47 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x0) x1) (op x0 (op (op x0 x2) x3))) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) h) (op x0 (op (op x0 x2) x3))) x0)) (s4_9 x2 x1 x0 x0).symm) : (op (op (op (op x0 x0) x1) (op x0 (op (op x0 x2) x3))) x0) = (op (op (op (op x0 x0) (op x2 (i1 x1 (op x0 x0) (i1 x2 x0 x0)))) (op x0 (op (op x0 x2) x3))) x0)).trans ((s4_5 x0 x2 (i1 x1 (op x0 x0) (i1 x2 x0 x0)) x3) : (op (op (op (op x0 x0) (op x2 (i1 x1 (op x0 x0) (i1 x2 x0 x0)))) (op x0 (op (op x0 x2) x3))) x0) = x3))
    have s4_59 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 (op (op x1 x2) x3))) x1) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 (op (op x1 x2) x3))) x1)) (s4_6 x1 x1 x0).symm) : (op (op x0 (op x1 (op (op x1 x2) x3))) x1) = (op (op (op (op x1 x1) (i1 x0 x1 x1)) (op x1 (op (op x1 x2) x3))) x1)).trans ((s4_47 x1 (i1 x0 x1 x1) x2 x3) : (op (op (op (op x1 x1) (i1 x0 x1 x1)) (op x1 (op (op x1 x2) x3))) x1) = x3))
    have s4_91 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s4_59 x0 (op x1 (op (op x1 x0) x2)) x0 x0).symm) : (op x0 x1) = (op (op (op x0 (op (op x1 (op (op x1 x0) x2)) (op (op (op x1 (op (op x1 x0) x2)) x0) x0))) (op x1 (op (op x1 x0) x2))) x1)).trans ((s4_59 (op x0 (op (op x1 (op (op x1 x0) x2)) (op (op (op x1 (op (op x1 x0) x2)) x0) x0))) x1 x0 x2) : (op (op (op x0 (op (op x1 (op (op x1 x0) x2)) (op (op (op x1 (op (op x1 x0) x2)) x0) x0))) (op x1 (op (op x1 x0) x2))) x1) = x2))
    exact (((s4_91 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_91 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 (i2 x3 x1 x2)) x1) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 x0) x1)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 x0) x1)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x0) (op x1 x2)) (op x0 (op (op x0 x1) x3))) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 x0) (op x1 x2)) (op x0 (op (op x0 x1) x3))) x0) = x3)
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (i2 x1 x2 x0)) x2) = x1 := fun x0 x1 x2 => ((e4 x2 x0 x1) : (op (op x0 (i2 x1 x2 x0)) x2) = x1)
  have e15 : ∀ (x0 x2 x3 : M), (op x0 (i2 (op x3 x2) x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (i2 h x2 x0)), (e9 x0 h x2)⟩) (op x0 (i2 (op x3 x2) x2 x0)) x3 (e9 x0 (op x3 x2) x2)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (i2 x0 x1 x0)) := ⟨fun x0 x1 => (op x0 (i2 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e16 x0 x1)) : (op (d1 x0 x1) x1) = (op (op x0 (i2 x0 x1 x0)) x1)).trans ((e9 x0 x0 x1) : (op (op x0 (i2 x0 x1 x0)) x1) = x0))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e16 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x0 x1) (i2 (op x0 x1) x1 (op x0 x1)))).trans ((e15 (op x0 x1) x1 x0) : (op (op x0 x1) (i2 (op x0 x1) x1 (op x0 x1))) = x0))
  have e20 : ∀ (x0 x1 x2 : M), (op x0 (i2 (op x1 x2) x2 x0)) = x1 := fun x0 x1 x2 => ((e15 x0 x2 x1) : (op x0 (i2 (op x1 x2) x2 x0)) = x1)
  have e41 : ∀ (x0 x1 x2 : M), (d1 x0 (i2 (op x0 x1) x1 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (i2 (op x0 x1) x1 x2))) (e20 x2 x0 x1).symm) : (d1 x0 (i2 (op x0 x1) x1 x2)) = (d1 (op x2 (i2 (op x0 x1) x1 x2)) (i2 (op x0 x1) x1 x2))).trans ((e19 x2 (i2 (op x0 x1) x1 x2)) : (d1 (op x2 (i2 (op x0 x1) x1 x2)) (i2 (op x0 x1) x1 x2)) = x2))
  obtain ⟨d2, e78⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i2 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (i2 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e80 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e78 x1 x0)) : (d1 x0 (d2 x1 x0)) = (d1 x0 (i2 (op x0 x1) x1 x1))).trans ((e41 x0 x1 x1) : (d1 x0 (i2 (op x0 x1) x1 x1)) = x1))
  have e87 : ∀ (x0 x1 : M), (op x0 (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x0 x1))) (e80 x1 x0).symm) : (op x0 (d2 x0 x1)) = (op (d1 x1 (d2 x0 x1)) (d2 x0 x1))).trans ((e18 x1 (d2 x0 x1)) : (op (d1 x1 (d2 x0 x1)) (d2 x0 x1)) = x1))
  have e527 : ∀ (x0 x1 x2 x4 : M), (op x0 (op (op x0 x1) (op (op (op (op x0 x0) (op x1 x2)) x4) x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op (op (op x0 x0) (op x1 x2)) h) x0)) (fun (h : M) => ⟨(op x0 (op (op x0 x1) h)), (e6 x0 x1 x2 h)⟩) (op x0 (op (op x0 x1) (op (op (op (op x0 x0) (op x1 x2)) x4) x0))) x4 (e6 x0 x1 x2 (op (op (op (op x0 x0) (op x1 x2)) x4) x0))
  have e528 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 x1) (op (op (op (op x0 x0) (op x1 x2)) x3) x0))) = x3 := fun x0 x1 x2 x3 => ((e527 x0 x1 x2 x3) : (op x0 (op (op x0 x1) (op (op (op (op x0 x0) (op x1 x2)) x3) x0))) = x3)
  have e529 : ∀ (x0 x1 x2 x4 : M), (op (op x0 x1) (op (op (op (op x0 x0) (op x1 x2)) (op x0 x4)) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op (op (op x0 x0) (op x1 x2)) (op x0 h)) x0)) (fun (h : M) => ⟨(op (op x0 x1) h), (e6 x0 x1 x2 h)⟩) (op (op x0 x1) (op (op (op (op x0 x0) (op x1 x2)) (op x0 x4)) x0)) x4 (e6 x0 x1 x2 (op (op (op (op x0 x0) (op x1 x2)) (op x0 x4)) x0))
  have e530 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0)) = x3 := fun x0 x1 x2 x3 => ((e529 x0 x1 x2 x3) : (op (op x0 x1) (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0)) = x3)
  have e541 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x0) x1) (op x0 (op (op x0 x2) x3))) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) h) (op x0 (op (op x0 x2) x3))) x0)) (e87 x2 x1).symm) : (op (op (op (op x0 x0) x1) (op x0 (op (op x0 x2) x3))) x0) = (op (op (op (op x0 x0) (op x2 (d2 x2 x1))) (op x0 (op (op x0 x2) x3))) x0)).trans ((e6 x0 x2 (d2 x2 x1) x3) : (op (op (op (op x0 x0) (op x2 (d2 x2 x1))) (op x0 (op (op x0 x2) x3))) x0) = x3))
  have e729 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x0 x3) x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e541 x0 (op x1 x0) x3 x2).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (op (op (op (op x0 x0) (op x1 x0)) (op x0 (op (op x0 x3) x2))) x0))).trans ((e530 x0 x1 x0 (op (op x0 x3) x2)) : (op (op x0 x1) (op (op (op (op x0 x0) (op x1 x0)) (op x0 (op (op x0 x3) x2))) x0)) = (op (op x0 x3) x2)))
  have e763 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e528 x0 x0 x0 x0).symm : x0 = (op x0 (op (op x0 x0) (op (op (op (op x0 x0) (op x0 x0)) x0) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op (op x0 x0) h))) (e729 (op (op x0 x0) (op x0 x0)) x1 x0 x0).symm) : (op x0 (op (op x0 x0) (op (op (op (op x0 x0) (op x0 x0)) x0) x0))) = (op x0 (op (op x0 x0) (op (op (op (op x0 x0) (op x0 x0)) x1) x0))))).trans ((e528 x0 x0 x0 x1) : (op x0 (op (op x0 x0) (op (op (op (op x0 x0) (op x0 x0)) x1) x0))) = x1))
  intro ua ub
  exact (e763 ua ua).symm.trans (e763 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x1) (op x2 x3)) (op x1 (op (op x1 x2) x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

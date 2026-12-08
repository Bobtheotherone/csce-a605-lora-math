import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op x2 x3) x0)) (op x1 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op x2 x3) x0)) (op x1 x1))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op (op c910 c911) c900)) = (op c901 (op (op c910 c911) c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op x2 x3) x1)) (op x0 x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op x2 x3) x1)) (op x0 x0))) = x1)
    have s2_4 : (op c900 (op (op c910 c911) c900)) = (op c901 (op (op c910 c911) c901)) := (hyp : (op c900 (op (op c910 c911) c900)) = (op c901 (op (op c910 c911) c901)))
    have s2_6 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h x1)) (op x0 x0)))) (s2_3 x0 x2 x0 x0).symm) : (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = (op x0 (op (op x1 (op (op x0 (op (op x2 (op (op x0 x0) x2)) (op x0 x0))) x1)) (op x0 x0)))).trans ((s2_3 x0 x1 x0 (op (op x2 (op (op x0 x0) x2)) (op x0 x0))) : (op x0 (op (op x1 (op (op x0 (op (op x2 (op (op x0 x0) x2)) (op x0 x0))) x1)) (op x0 x0))) = x1))
    have s2_8 : c900 = c901 := ((((s2_6 c900 c900 (op c910 c911)).symm : c900 = (op c900 (op (op c900 (op (op c910 c911) c900)) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op c900 (op h (op c900 c900)))) s2_4) : (op c900 (op (op c900 (op (op c910 c911) c900)) (op c900 c900))) = (op c900 (op (op c901 (op (op c910 c911) c901)) (op c900 c900))))).trans ((s2_6 c900 c901 (op c910 c911)) : (op c900 (op (op c901 (op (op c910 c911) c901)) (op c900 c900))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op (op x1 x2) (i1 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x1 x2) x0))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x1 x2) x0))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x1 x2) x0)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op (op x1 x2) x0)) x1 x2) x0 (e2 x1 x2 (op x0 (op (op x1 x2) x0)))
  have j4 : ∀ (c900 c901 : M), (op c900 (op c900 c900)) = (op c901 (op c901 c901)) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op x2 x3) x1)) (op x0 x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op x2 x3) x1)) (op x0 x0))) = x1)
    have s4_8 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)) := (hyp : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))
    have s4_13 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h x1)) (op x0 x0)))) (s4_5 x0 x2 x0 x0).symm) : (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = (op x0 (op (op x1 (op (op x0 (op (op x2 (op (op x0 x0) x2)) (op x0 x0))) x1)) (op x0 x0)))).trans ((s4_5 x0 x1 x0 (op (op x2 (op (op x0 x0) x2)) (op x0 x0))) : (op x0 (op (op x1 (op (op x0 (op (op x2 (op (op x0 x0) x2)) (op x0 x0))) x1)) (op x0 x0))) = x1))
    have s4_14 : c900 = c901 := ((((s4_13 c900 c900 c900).symm : c900 = (op c900 (op (op c900 (op c900 c900)) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op c900 (op h (op c900 c900)))) s4_8) : (op c900 (op (op c900 (op c900 c900)) (op c900 c900))) = (op c900 (op (op c901 (op c901 c901)) (op c900 c900))))).trans ((s4_13 c900 c901 c901) : (op c900 (op (op c901 (op c901 c901)) (op c900 c900))) = c901))
    exact (s4_14 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (i2 x1) (op (i2 x1) (i2 x1))) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => j4 (i2 (op x0 (op x0 x0))) x0 (e4 (op x0 (op x0 x0)))
  have j8 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op x2 x3) x1)) (op x0 x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op x2 x3) x1)) (op x0 x0))) = x1)
    have s8_12 : ∀ (x0 : M), (op (i2 x0) (op (i2 x0) (i2 x0))) = x0 := fun x0 => ((e4 x0) : (op (i2 x0) (op (i2 x0) (i2 x0))) = x0)
    have s8_16 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s8_26 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h x1)) (op x0 x0)))) (s8_12 x2).symm) : (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = (op x0 (op (op x1 (op (op (i2 x2) (op (i2 x2) (i2 x2))) x1)) (op x0 x0)))).trans ((s8_9 x0 x1 (i2 x2) (op (i2 x2) (i2 x2))) : (op x0 (op (op x1 (op (op (i2 x2) (op (i2 x2) (i2 x2))) x1)) (op x0 x0))) = x1))
    have s8_32 : ∀ (x0 x1 : M), (op x0 (op x1 (op x0 x0))) = (i2 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 x0)))) (s8_12 x1).symm) : (op x0 (op x1 (op x0 x0))) = (op x0 (op (op (i2 x1) (op (i2 x1) (i2 x1))) (op x0 x0)))).trans ((s8_26 x0 (i2 x1) (i2 x1)) : (op x0 (op (op (i2 x1) (op (i2 x1) (i2 x1))) (op x0 x0))) = (i2 x1)))
    have s8_41 : (i2 c900) = (i2 c901) := ((((s8_32 c910 c900).symm : (i2 c900) = (op c910 (op c900 (op c910 c910)))).trans ((congrArg (fun (h : M) => (op c910 h)) s8_16) : (op c910 (op c900 (op c910 c910))) = (op c910 (op c901 (op c910 c910))))).trans ((s8_32 c910 c901) : (op c910 (op c901 (op c910 c910))) = (i2 c901)))
    have s8_45 : c900 = c901 := ((((((s8_12 c900).symm : c900 = (op (i2 c900) (op (i2 c900) (i2 c900)))).trans ((congrArg (fun (h : M) => (op h (op (i2 c900) (i2 c900)))) s8_41) : (op (i2 c900) (op (i2 c900) (i2 c900))) = (op (i2 c901) (op (i2 c900) (i2 c900))))).trans ((congrArg (fun (h : M) => (op (i2 c901) (op h (i2 c900)))) s8_41) : (op (i2 c901) (op (i2 c900) (i2 c900))) = (op (i2 c901) (op (i2 c901) (i2 c900))))).trans ((congrArg (fun (h : M) => (op (i2 c901) (op (i2 c901) h))) s8_41) : (op (i2 c901) (op (i2 c901) (i2 c900))) = (op (i2 c901) (op (i2 c901) (i2 c901))))).trans ((s8_12 c901) : (op (i2 c901) (op (i2 c901) (i2 c901))) = c901))
    exact (s8_45 : c900 = c901)
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (i4 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j8 x1 a b h) x2)⟩
  have e9 : ∀ (x0 x1 : M), (i4 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => j8 x1 (i4 (op x0 (op x1 x1)) x1) x0 (e8 x1 (op x0 (op x1 x1)))
  have e10 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op x2 x3) x1)) (op x0 x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op x2 x3) x1)) (op x0 x0))) = x1)
  have e12 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x1 x2) x0)) x1 x2) = x0 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (i1 (op x0 (op (op x1 x2) x0)) x1 x2) = x0)
  have e14 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => ((e5 x0) : (i2 (op x0 (op x0 x0))) = x0)
  have e17 : ∀ (x0 x1 : M), (op (i4 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e8 x1 x0) : (op (i4 x0 x1) (op x1 x1)) = x0)
  have e18 : ∀ (x0 x1 : M), (i4 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => ((e9 x0 x1) : (i4 (op x0 (op x1 x1)) x1) = x0)
  have e19 : ∀ (x1 : M), (op (i2 x1) (op (i2 x1) (i2 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i2 h)) (fun (h : M) => ⟨(op h (op h h)), (e14 h)⟩) (op (i2 x1) (op (i2 x1) (i2 x1))) x1 (e14 (i2 x1))
  obtain ⟨d1, e20⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e21 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e20 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e22 : ∀ (x0 : M), (i2 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h)) (e20 x0)) : (i2 (d1 x0)) = (i2 (op x0 (op x0 x0)))).trans ((e14 x0) : (i2 (op x0 (op x0 x0))) = x0))
  have e23 : ∀ (x0 : M), (d1 (i2 x0)) = x0 := fun x0 => (((e20 (i2 x0)) : (d1 (i2 x0)) = (op (i2 x0) (op (i2 x0) (i2 x0)))).trans ((e19 x0) : (op (i2 x0) (op (i2 x0) (i2 x0))) = x0))
  have e33 : ∀ (x0 : M), (i4 (d1 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i4 h x0)) (e21 x0).symm) : (i4 (d1 x0) x0) = (i4 (op x0 (op x0 x0)) x0)).trans ((e18 x0 x0) : (i4 (op x0 (op x0 x0)) x0) = x0))
  obtain ⟨d2, e38⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op x0 (op (op x1 x2) x0)) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x2) x0)), fun x0 x1 x2 => rfl⟩
  have e39 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x0)) = (d2 x0 x1 x2) := fun x0 x1 x2 => ((e38 x0 x1 x2).symm : (op x0 (op (op x1 x2) x0)) = (d2 x0 x1 x2))
  have e40 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e38 x0 x1 x2)) : (i1 (d2 x0 x1 x2) x1 x2) = (i1 (op x0 (op (op x1 x2) x0)) x1 x2)).trans ((e12 x0 x1 x2) : (i1 (op x0 (op (op x1 x2) x0)) x1 x2) = x0))
  have e42 : ∀ (x0 x1 : M), (i1 (d1 (op x0 x1)) x0 x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0 x1)) (e21 (op x0 x1)).symm) : (i1 (d1 (op x0 x1)) x0 x1) = (i1 (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0 x1)).trans ((e12 (op x0 x1) x0 x1) : (i1 (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0 x1) = (op x0 x1)))
  have e44 : ∀ (x0 x1 : M), (i1 (op x0 (op (d1 x1) x0)) x1 (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op x0 (op h x0)) x1 (op x1 x1))) (e21 x1).symm) : (i1 (op x0 (op (d1 x1) x0)) x1 (op x1 x1)) = (i1 (op x0 (op (op x1 (op x1 x1)) x0)) x1 (op x1 x1))).trans ((e12 x0 x1 (op x1 x1)) : (i1 (op x0 (op (op x1 (op x1 x1)) x0)) x1 (op x1 x1)) = x0))
  have e49 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0 x1) = (d1 (op x0 x1)) := fun x0 x1 => (((e39 (op x0 x1) x0 x1).symm : (d2 (op x0 x1) x0 x1) = (op (op x0 x1) (op (op x0 x1) (op x0 x1)))).trans ((e21 (op x0 x1)) : (op (op x0 x1) (op (op x0 x1) (op x0 x1))) = (d1 (op x0 x1))))
  have e59 : ∀ (x0 : M), (i1 (d1 (d1 x0)) x0 (op x0 x0)) = (d1 x0) := fun x0 => ((((congrArg (fun (h : M) => (i1 (d1 h) x0 (op x0 x0))) (e21 x0).symm) : (i1 (d1 (d1 x0)) x0 (op x0 x0)) = (i1 (d1 (op x0 (op x0 x0))) x0 (op x0 x0))).trans ((e42 x0 (op x0 x0)) : (i1 (d1 (op x0 (op x0 x0))) x0 (op x0 x0)) = (op x0 (op x0 x0)))).trans ((e21 x0) : (op x0 (op x0 x0)) = (d1 x0)))
  have e67 : ∀ (x0 : M), (i1 (d1 x0) (i2 x0) (op (i2 x0) (i2 x0))) = x0 := fun x0 => ((((congrArg (fun (h : M) => (i1 (d1 h) (i2 x0) (op (i2 x0) (i2 x0)))) (e23 x0).symm) : (i1 (d1 x0) (i2 x0) (op (i2 x0) (i2 x0))) = (i1 (d1 (d1 (i2 x0))) (i2 x0) (op (i2 x0) (i2 x0)))).trans ((e59 (i2 x0)) : (i1 (d1 (d1 (i2 x0))) (i2 x0) (op (i2 x0) (i2 x0))) = (d1 (i2 x0)))).trans ((e23 x0) : (d1 (i2 x0)) = x0))
  have e72 : ∀ (x1 x2 : M), (op (i1 x2 x1 (op x1 x1)) (op (d1 x1) (i1 x2 x1 (op x1 x1)))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1 (op x1 x1))) (fun (h : M) => ⟨(op h (op (d1 x1) h)), (e44 h x1)⟩) (op (i1 x2 x1 (op x1 x1)) (op (d1 x1) (i1 x2 x1 (op x1 x1)))) x2 (e44 (i1 x2 x1 (op x1 x1)) x1)
  obtain ⟨d3, e73⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (d1 x1) x0)) := ⟨fun x0 x1 => (op x0 (op (d1 x1) x0)), fun x0 x1 => rfl⟩
  have e74 : ∀ (x0 x1 : M), (op x0 (op (d1 x1) x0)) = (d3 x0 x1) := fun x0 x1 => ((e73 x0 x1).symm : (op x0 (op (d1 x1) x0)) = (d3 x0 x1))
  have e76 : ∀ (x0 x1 : M), (d3 (i1 x0 x1 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e73 (i1 x0 x1 (op x1 x1)) x1) : (d3 (i1 x0 x1 (op x1 x1)) x1) = (op (i1 x0 x1 (op x1 x1)) (op (d1 x1) (i1 x0 x1 (op x1 x1))))).trans ((e72 x1 x0) : (op (i1 x0 x1 (op x1 x1)) (op (d1 x1) (i1 x0 x1 (op x1 x1)))) = x0))
  obtain ⟨d4, e84⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (i1 x0 x1 (op x1 x1)) := ⟨fun x0 x1 => (i1 x0 x1 (op x1 x1)), fun x0 x1 => rfl⟩
  have e86 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e84 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (i1 x0 x1 (op x1 x1)) x1)).trans ((e76 x0 x1) : (d3 (i1 x0 x1 (op x1 x1)) x1) = x0))
  have e89 : ∀ (x0 : M), (d3 x0 (i2 x0)) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h (i2 x0))) (e67 x0).symm) : (d3 x0 (i2 x0)) = (d3 (i1 (d1 x0) (i2 x0) (op (i2 x0) (i2 x0))) (i2 x0))).trans ((e76 (d1 x0) (i2 x0)) : (d3 (i1 (d1 x0) (i2 x0) (op (i2 x0) (i2 x0))) (i2 x0)) = (d1 x0)))
  have e92 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d3 x0 (i2 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e23 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op (d1 (i2 x1)) x0))).trans ((e74 x0 (i2 x1)) : (op x0 (op (d1 (i2 x1)) x0)) = (d3 x0 (i2 x1))))
  have e114 : ∀ (x0 x1 x2 : M), (d3 x0 (i2 (op x1 x2))) = (d2 x0 x1 x2) := fun x0 x1 x2 => (((e92 x0 (op x1 x2)).symm : (d3 x0 (i2 (op x1 x2))) = (op x0 (op (op x1 x2) x0))).trans ((e39 x0 x1 x2) : (op x0 (op (op x1 x2) x0)) = (d2 x0 x1 x2)))
  have e117 : ∀ (x0 x1 x2 : M), (d2 (d4 x0 (i2 (op x1 x2))) x1 x2) = x0 := fun x0 x1 x2 => (((e114 (d4 x0 (i2 (op x1 x2))) x1 x2).symm : (d2 (d4 x0 (i2 (op x1 x2))) x1 x2) = (d3 (d4 x0 (i2 (op x1 x2))) (i2 (op x1 x2)))).trans ((e86 x0 (i2 (op x1 x2))) : (d3 (d4 x0 (i2 (op x1 x2))) (i2 (op x1 x2))) = x0))
  have e123 : ∀ (x0 x1 x2 : M), (d4 x0 (i2 (op x1 x2))) = (i1 x0 x1 x2) := fun x0 x1 x2 => (((e40 (d4 x0 (i2 (op x1 x2))) x1 x2).symm : (d4 x0 (i2 (op x1 x2))) = (i1 (d2 (d4 x0 (i2 (op x1 x2))) x1 x2) x1 x2)).trans ((congrArg (fun (h : M) => (i1 h x1 x2)) (e117 x0 x1 x2)) : (i1 (d2 (d4 x0 (i2 (op x1 x2))) x1 x2) x1 x2) = (i1 x0 x1 x2)))
  have e129 : ∀ (x0 x1 x2 : M), (i1 x0 (i4 x1 x2) (op x2 x2)) = (d4 x0 (i2 x1)) := fun x0 x1 x2 => (((e123 x0 (i4 x1 x2) (op x2 x2)).symm : (i1 x0 (i4 x1 x2) (op x2 x2)) = (d4 x0 (i2 (op (i4 x1 x2) (op x2 x2))))).trans ((congrArg (fun (h : M) => (d4 x0 (i2 h))) (e17 x1 x2)) : (d4 x0 (i2 (op (i4 x1 x2) (op x2 x2)))) = (d4 x0 (i2 x1))))
  have e362 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (d2 x1 x2 x3) (op x0 x0))) = x1 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op x0 (op h (op x0 x0)))) (e114 x1 x2 x3).symm) : (op x0 (op (d2 x1 x2 x3) (op x0 x0))) = (op x0 (op (d3 x1 (i2 (op x2 x3))) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op h (op x0 x0)))) (e92 x1 (op x2 x3)).symm) : (op x0 (op (d3 x1 (i2 (op x2 x3))) (op x0 x0))) = (op x0 (op (op x1 (op (op x2 x3) x1)) (op x0 x0))))).trans ((e10 x0 x1 x2 x3) : (op x0 (op (op x1 (op (op x2 x3) x1)) (op x0 x0))) = x1))
  have e363 : ∀ (x0 x2 x3 x4 : M), (op (d2 (op x0 x4) x2 x3) (op x0 x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d2 h x2 x3) (op x0 x0)), (e362 x0 h x2 x3)⟩) (op (d2 (op x0 x4) x2 x3) (op x0 x0)) x4 (e362 x0 (op x0 x4) x2 x3)
  obtain ⟨d7, e364⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (op (d2 x0 x0 x0) (op x1 x1)) := ⟨fun x0 x1 => (op (d2 x0 x0 x0) (op x1 x1)), fun x0 x1 => rfl⟩
  have e367 : ∀ (x0 x1 : M), (d7 (op x0 x1) x0) = x1 := fun x0 x1 => (((e364 (op x0 x1) x0) : (d7 (op x0 x1) x0) = (op (d2 (op x0 x1) (op x0 x1) (op x0 x1)) (op x0 x0))).trans ((e363 x0 (op x0 x1) (op x0 x1) x1) : (op (d2 (op x0 x1) (op x0 x1) (op x0 x1)) (op x0 x0)) = x1))
  have e369 : ∀ (x0 x2 x3 x4 : M), (d2 (op x0 (op x4 (op x0 x0))) x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op h (op x0 x0)))) (fun (h : M) => ⟨(d2 h x2 x3), (e362 x0 h x2 x3)⟩) (d2 (op x0 (op x4 (op x0 x0))) x2 x3) x4 (e362 x0 (op x0 (op x4 (op x0 x0))) x2 x3)
  have e370 : ∀ (x0 x1 x2 x3 : M), (d2 (op x0 (op x1 (op x0 x0))) x2 x3) = x1 := fun x0 x1 x2 x3 => ((e369 x0 x2 x3 x1) : (d2 (op x0 (op x1 (op x0 x0))) x2 x3) = x1)
  have e409 : ∀ (x0 x1 : M), (op x0 x0) = (d7 x1 (i4 x1 x0)) := fun x0 x1 => (((e367 (i4 x1 x0) (op x0 x0)).symm : (op x0 x0) = (d7 (op (i4 x1 x0) (op x0 x0)) (i4 x1 x0))).trans ((congrArg (fun (h : M) => (d7 h (i4 x1 x0))) (e17 x1 x0)) : (d7 (op (i4 x1 x0) (op x0 x0)) (i4 x1 x0)) = (d7 x1 (i4 x1 x0))))
  have e411 : ∀ (x0 x1 : M), (d7 (d3 x0 (i2 x1)) x0) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d7 h x0)) (e92 x0 x1).symm) : (d7 (d3 x0 (i2 x1)) x0) = (d7 (op x0 (op x1 x0)) x0)).trans ((e367 x0 (op x1 x0)) : (d7 (op x0 (op x1 x0)) x0) = (op x1 x0)))
  have e456 : ∀ (x0 x1 x2 : M), (d2 (op x0 (d1 x0)) x1 x2) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d2 (op x0 h) x1 x2)) (e89 x0).symm) : (d2 (op x0 (d1 x0)) x1 x2) = (d2 (op x0 (d3 x0 (i2 x0))) x1 x2)).trans ((congrArg (fun (h : M) => (d2 (op x0 h) x1 x2)) (e92 x0 x0).symm) : (d2 (op x0 (d3 x0 (i2 x0))) x1 x2) = (d2 (op x0 (op x0 (op x0 x0))) x1 x2))).trans ((e370 x0 x0 x1 x2) : (d2 (op x0 (op x0 (op x0 x0))) x1 x2) = x0))
  have e480 : ∀ (x0 : M), (d7 (d1 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d7 (d1 x0) h)) (e33 x0).symm) : (d7 (d1 x0) x0) = (d7 (d1 x0) (i4 (d1 x0) x0))).trans ((e409 x0 (d1 x0)).symm : (d7 (d1 x0) (i4 (d1 x0) x0)) = (op x0 x0)))
  have e516 : ∀ (x0 : M), (d1 (op x0 (d1 x0))) = x0 := fun x0 => (((e49 x0 (d1 x0)).symm : (d1 (op x0 (d1 x0))) = (d2 (op x0 (d1 x0)) x0 (d1 x0))).trans ((e456 x0 x0 (d1 x0)) : (d2 (op x0 (d1 x0)) x0 (d1 x0)) = x0))
  have e524 : ∀ (x1 : M), (op (d1 x1) (d1 (d1 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d1 h)) (fun (h : M) => ⟨(op h (d1 h)), (e516 h)⟩) (op (d1 x1) (d1 (d1 x1))) x1 (e516 (d1 x1))
  have e525 : ∀ (x0 : M), (op (d1 x0) (d1 (d1 x0))) = x0 := fun x0 => ((e524 x0) : (op (d1 x0) (d1 (d1 x0))) = x0)
  have e565 : ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (d1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e525 x0).symm) : (d2 x0 x1 x2) = (d2 (op (d1 x0) (d1 (d1 x0))) x1 x2)).trans ((e456 (d1 x0) x1 x2) : (d2 (op (d1 x0) (d1 (d1 x0))) x1 x2) = (d1 x0)))
  have e616 : ∀ (x0 x1 x2 : M), (i1 (d1 x0) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e565 x0 x1 x2).symm) : (i1 (d1 x0) x1 x2) = (i1 (d2 x0 x1 x2) x1 x2)).trans ((e40 x0 x1 x2) : (i1 (d2 x0 x1 x2) x1 x2) = x0))
  have e620 : ∀ (x0 x1 : M), (d4 (d1 x0) (i2 x1)) = x0 := fun x0 x1 => (((e129 (d1 x0) x1 x0).symm : (d4 (d1 x0) (i2 x1)) = (i1 (d1 x0) (i4 x1 x0) (op x0 x0))).trans ((e616 x0 (i4 x1 x0) (op x0 x0)) : (i1 (d1 x0) (i4 x1 x0) (op x0 x0)) = x0))
  have e649 : ∀ (x0 x1 : M), (d4 (d1 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (d1 x0) h)) (e22 x1).symm) : (d4 (d1 x0) x1) = (d4 (d1 x0) (i2 (d1 x1)))).trans ((e620 x0 (d1 x1)) : (d4 (d1 x0) (i2 (d1 x1))) = x0))
  have e658 : ∀ (x0 x1 : M), (d3 x0 x1) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e649 x0 x1).symm) : (d3 x0 x1) = (d3 (d4 (d1 x0) x1) x1)).trans ((e86 (d1 x0) x1) : (d3 (d4 (d1 x0) x1) x1) = (d1 x0)))
  have e705 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => ((((e480 x0).symm : (op x0 x0) = (d7 (d1 x0) x0)).trans ((congrArg (fun (h : M) => (d7 h x0)) (e658 x0 (i2 x1)).symm) : (d7 (d1 x0) x0) = (d7 (d3 x0 (i2 x1)) x0))).trans ((e411 x0 x1) : (d7 (d3 x0 (i2 x1)) x0) = (op x1 x0)))
  have e707 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x0)) = x1 := fun x0 x1 => (((e705 (op x0 x0) (i4 x1 x0)) : (op (op x0 x0) (op x0 x0)) = (op (i4 x1 x0) (op x0 x0))).trans ((e17 x1 x0) : (op (i4 x1 x0) (op x0 x0)) = x1))
  intro ua ub
  exact (e707 ua ua).symm.trans (e707 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op x2 x3) x0)) (op x1 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

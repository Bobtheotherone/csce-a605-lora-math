import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op (op (op x0 x2) x3) x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op (op (op x0 x2) x3) x0)) x1))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op (op (op c900 c910) c911) c900)) = (op c901 (op (op (op c901 c910) c911) c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op x1 (op (op (op x1 x2) x3) x1)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op x1 (op (op (op x1 x2) x3) x1)) x0))) = x1)
    have s2_4 : (op c900 (op (op (op c900 c910) c911) c900)) = (op c901 (op (op (op c901 c910) c911) c901)) := (hyp : (op c900 (op (op (op c900 c910) c911) c900)) = (op c901 (op (op (op c901 c910) c911) c901)))
    have s2_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 (op h x1)) x0)))) (s2_3 (op x1 x0) x2 x0 x0).symm) : (op x0 (op x0 (op (op x1 (op x2 x1)) x0))) = (op x0 (op x0 (op (op x1 (op (op (op x1 x0) (op (op x1 x0) (op (op x2 (op (op (op x2 x0) x0) x2)) (op x1 x0)))) x1)) x0)))).trans ((s2_3 x0 x1 x0 (op (op x1 x0) (op (op x2 (op (op (op x2 x0) x0) x2)) (op x1 x0)))) : (op x0 (op x0 (op (op x1 (op (op (op x1 x0) (op (op x1 x0) (op (op x2 (op (op (op x2 x0) x0) x2)) (op x1 x0)))) x1)) x0))) = x1))
    have s2_9 : c900 = c901 := ((((s2_5 c900 c900 (op (op c900 c910) c911)).symm : c900 = (op c900 (op c900 (op (op c900 (op (op (op c900 c910) c911) c900)) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op h c900)))) s2_4) : (op c900 (op c900 (op (op c900 (op (op (op c900 c910) c911) c900)) c900))) = (op c900 (op c900 (op (op c901 (op (op (op c901 c910) c911) c901)) c900))))).trans ((s2_5 c900 c901 (op (op c901 c910) c911)) : (op c900 (op c900 (op (op c901 (op (op (op c901 c910) c911) c901)) c900))) = c901))
    exact (s2_9 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op (op (op (i1 x3 x1 x2) x1) x2) (i1 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op (op x0 x1) x2) x0))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op (op x0 x1) x2) x0))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op (op x0 x1) x2) x0)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op (op (op x0 x1) x2) x0)) x1 x2) x0 (e2 x1 x2 (op x0 (op (op (op x0 x1) x2) x0)))
  have j4 : ∀ (c900 c901 : M), (op c900 (op c900 c900)) = (op c901 (op c901 c901)) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op x1 (op (op (op x1 x2) x3) x1)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op x1 (op (op (op x1 x2) x3) x1)) x0))) = x1)
    have s4_8 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)) := (hyp : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))
    have s4_13 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 (op h x1)) x0)))) (s4_5 (op x1 x0) x2 x0 x0).symm) : (op x0 (op x0 (op (op x1 (op x2 x1)) x0))) = (op x0 (op x0 (op (op x1 (op (op (op x1 x0) (op (op x1 x0) (op (op x2 (op (op (op x2 x0) x0) x2)) (op x1 x0)))) x1)) x0)))).trans ((s4_5 x0 x1 x0 (op (op x1 x0) (op (op x2 (op (op (op x2 x0) x0) x2)) (op x1 x0)))) : (op x0 (op x0 (op (op x1 (op (op (op x1 x0) (op (op x1 x0) (op (op x2 (op (op (op x2 x0) x0) x2)) (op x1 x0)))) x1)) x0))) = x1))
    have s4_15 : c900 = c901 := ((((s4_13 c900 c900 c900).symm : c900 = (op c900 (op c900 (op (op c900 (op c900 c900)) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op h c900)))) s4_8) : (op c900 (op c900 (op (op c900 (op c900 c900)) c900))) = (op c900 (op c900 (op (op c901 (op c901 c901)) c900))))).trans ((s4_13 c900 c901 c901) : (op c900 (op c900 (op (op c901 (op c901 c901)) c900))) = c901))
    exact (s4_15 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (i2 x1) (op (i2 x1) (i2 x1))) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => j4 (i2 (op x0 (op x0 x0))) x0 (e4 (op x0 (op x0 x0)))
  have j6 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op x1 (op (op (op x1 x2) x3) x1)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op x1 (op (op (op x1 x2) x3) x1)) x0))) = x1)
    have s6_12 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s6_19 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 (op h x1)) x0)))) (s6_7 (op x1 x0) x2 x0 x0).symm) : (op x0 (op x0 (op (op x1 (op x2 x1)) x0))) = (op x0 (op x0 (op (op x1 (op (op (op x1 x0) (op (op x1 x0) (op (op x2 (op (op (op x2 x0) x0) x2)) (op x1 x0)))) x1)) x0)))).trans ((s6_7 x0 x1 x0 (op (op x1 x0) (op (op x2 (op (op (op x2 x0) x0) x2)) (op x1 x0)))) : (op x0 (op x0 (op (op x1 (op (op (op x1 x0) (op (op x1 x0) (op (op x2 (op (op (op x2 x0) x0) x2)) (op x1 x0)))) x1)) x0))) = x1))
    have s6_23 : c900 = c901 := ((((s6_19 c900 c900 c910).symm : c900 = (op c900 (op c900 (op (op c900 (op c910 c900)) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op h c900)))) s6_12) : (op c900 (op c900 (op (op c900 (op c910 c900)) c900))) = (op c900 (op c900 (op (op c901 (op c910 c901)) c900))))).trans ((s6_19 c900 c901 c910) : (op c900 (op c900 (op (op c901 (op c910 c901)) c900))) = c901))
    exact (s6_23 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (i3 x2 x1) (op x1 (i3 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x0 (op x1 x0)) x1) x0 (e6 x1 (op x0 (op x1 x0)))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op x1 (op (op (op x1 x2) x3) x1)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op x1 (op (op (op x1 x2) x3) x1)) x0))) = x1)
  have e10 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op (op x0 x1) x2) x0)) x1 x2) = x0 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (i1 (op x0 (op (op (op x0 x1) x2) x0)) x1 x2) = x0)
  have e12 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => ((e5 x0) : (i2 (op x0 (op x0 x0))) = x0)
  have e13 : ∀ (x0 x1 : M), (op (i3 x0 x1) (op x1 (i3 x0 x1))) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (i3 x0 x1) (op x1 (i3 x0 x1))) = x0)
  have e14 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op x0 (op x1 x0)) x1) = x0)
  have e15 : ∀ (x1 : M), (op (i2 x1) (op (i2 x1) (i2 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i2 h)) (fun (h : M) => ⟨(op h (op h h)), (e12 h)⟩) (op (i2 x1) (op (i2 x1) (i2 x1))) x1 (e12 (i2 x1))
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e16 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e18 : ∀ (x0 : M), (i2 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h)) (e16 x0)) : (i2 (d1 x0)) = (i2 (op x0 (op x0 x0)))).trans ((e12 x0) : (i2 (op x0 (op x0 x0))) = x0))
  have e19 : ∀ (x0 : M), (d1 (i2 x0)) = x0 := fun x0 => (((e16 (i2 x0)) : (d1 (i2 x0)) = (op (i2 x0) (op (i2 x0) (i2 x0)))).trans ((e15 x0) : (op (i2 x0) (op (i2 x0) (i2 x0))) = x0))
  obtain ⟨d2, e29⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op x0 (op (op (op x0 x1) x2) x0)) := ⟨fun x0 x1 x2 => (op x0 (op (op (op x0 x1) x2) x0)), fun x0 x1 x2 => rfl⟩
  have e30 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 x1) x2) x0)) = (d2 x0 x1 x2) := fun x0 x1 x2 => ((e29 x0 x1 x2).symm : (op x0 (op (op (op x0 x1) x2) x0)) = (d2 x0 x1 x2))
  have e31 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e29 x0 x1 x2)) : (i1 (d2 x0 x1 x2) x1 x2) = (i1 (op x0 (op (op (op x0 x1) x2) x0)) x1 x2)).trans ((e10 x0 x1 x2) : (i1 (op x0 (op (op (op x0 x1) x2) x0)) x1 x2) = x0))
  have e40 : ∀ (x0 x1 x2 : M), (i3 (d2 x0 x1 x2) (op (op x0 x1) x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (op (op x0 x1) x2))) (e30 x0 x1 x2).symm) : (i3 (d2 x0 x1 x2) (op (op x0 x1) x2)) = (i3 (op x0 (op (op (op x0 x1) x2) x0)) (op (op x0 x1) x2))).trans ((e14 x0 (op (op x0 x1) x2)) : (i3 (op x0 (op (op (op x0 x1) x2) x0)) (op (op x0 x1) x2)) = x0))
  have e71 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (d2 x1 x2 x3) x0))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e30 x1 x2 x3).symm) : (op x0 (op x0 (op (d2 x1 x2 x3) x0))) = (op x0 (op x0 (op (op x1 (op (op (op x1 x2) x3) x1)) x0)))).trans ((e8 x0 x1 x2 x3) : (op x0 (op x0 (op (op x1 (op (op (op x1 x2) x3) x1)) x0))) = x1))
  have e72 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (d2 (op x0 x4) x2 x3) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d2 h x2 x3) x0)), (e71 x0 h x2 x3)⟩) (op x0 (op (d2 (op x0 x4) x2 x3) x0)) x4 (e71 x0 (op x0 x4) x2 x3)
  obtain ⟨d3, e73⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (op (d2 x0 x0 x0) x1)) := ⟨fun x0 x1 => (op x1 (op (d2 x0 x0 x0) x1)), fun x0 x1 => rfl⟩
  have e75 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e73 x1 x0)) : (op x0 (d3 x1 x0)) = (op x0 (op x0 (op (d2 x1 x1 x1) x0)))).trans ((e71 x0 x1 x1 x1) : (op x0 (op x0 (op (d2 x1 x1 x1) x0))) = x1))
  have e76 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = x1 := fun x0 x1 => (((e73 (op x0 x1) x0) : (d3 (op x0 x1) x0) = (op x0 (op (d2 (op x0 x1) (op x0 x1) (op x0 x1)) x0))).trans ((e72 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (d2 (op x0 x1) (op x0 x1) (op x0 x1)) x0)) = x1))
  have e78 : ∀ (x0 x2 x3 x4 : M), (op (d2 (op x0 (op x0 x4)) x2 x3) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d2 h x2 x3) x0), (e71 x0 h x2 x3)⟩) (op (d2 (op x0 (op x0 x4)) x2 x3) x0) x4 (e71 x0 (op x0 (op x0 x4)) x2 x3)
  obtain ⟨d4, e79⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (d2 x0 x0 x0) x1) := ⟨fun x0 x1 => (op (d2 x0 x0 x0) x1), fun x0 x1 => rfl⟩
  have e80 : ∀ (x0 x1 : M), (op (d2 x0 x0 x0) x1) = (d4 x0 x1) := fun x0 x1 => ((e79 x0 x1).symm : (op (d2 x0 x0 x0) x1) = (d4 x0 x1))
  have e81 : ∀ (x0 x1 : M), (op x0 (op x0 (d4 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e79 x1 x0)) : (op x0 (op x0 (d4 x1 x0))) = (op x0 (op x0 (op (d2 x1 x1 x1) x0)))).trans ((e71 x0 x1 x1 x1) : (op x0 (op x0 (op (d2 x1 x1 x1) x0))) = x1))
  have e82 : ∀ (x0 x1 : M), (d4 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e79 (op x0 (op x0 x1)) x0) : (d4 (op x0 (op x0 x1)) x0) = (op (d2 (op x0 (op x0 x1)) (op x0 (op x0 x1)) (op x0 (op x0 x1))) x0)).trans ((e78 x0 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x1) : (op (d2 (op x0 (op x0 x1)) (op x0 (op x0 x1)) (op x0 (op x0 x1))) x0) = x1))
  have e83 : ∀ (x0 x1 x2 x3 : M), (op (d2 (op x0 (op x0 x1)) x2 x3) x0) = x1 := fun x0 x1 x2 x3 => ((e78 x0 x2 x3 x1) : (op (d2 (op x0 (op x0 x1)) x2 x3) x0) = x1)
  have e84 : ∀ (x0 x2 x3 x4 : M), (d2 (op x0 (op x0 (op x4 x0))) x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(d2 h x2 x3), (e71 x0 h x2 x3)⟩) (d2 (op x0 (op x0 (op x4 x0))) x2 x3) x4 (e71 x0 (op x0 (op x0 (op x4 x0))) x2 x3)
  have e85 : ∀ (x0 x1 x2 x3 : M), (d2 (op x0 (op x0 (op x1 x0))) x2 x3) = x1 := fun x0 x1 x2 x3 => ((e84 x0 x2 x3 x1) : (d2 (op x0 (op x0 (op x1 x0))) x2 x3) = x1)
  have e89 : ∀ (x0 x1 x2 x3 : M), (op (i3 x0 (d2 x1 x2 x3)) x0) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (i3 x0 (d2 x1 x2 x3)) h)) (e13 x0 (d2 x1 x2 x3)).symm) : (op (i3 x0 (d2 x1 x2 x3)) x0) = (op (i3 x0 (d2 x1 x2 x3)) (op (i3 x0 (d2 x1 x2 x3)) (op (d2 x1 x2 x3) (i3 x0 (d2 x1 x2 x3)))))).trans ((e71 (i3 x0 (d2 x1 x2 x3)) x1 x2 x3) : (op (i3 x0 (d2 x1 x2 x3)) (op (i3 x0 (d2 x1 x2 x3)) (op (d2 x1 x2 x3) (i3 x0 (d2 x1 x2 x3))))) = x1))
  have e128 : ∀ (x0 x1 : M), (op x0 (d4 x1 x0)) = (d3 x1 x0) := fun x0 x1 => (((e76 x0 (op x0 (d4 x1 x0))).symm : (op x0 (d4 x1 x0)) = (d3 (op x0 (op x0 (d4 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e81 x0 x1)) : (d3 (op x0 (op x0 (d4 x1 x0))) x0) = (d3 x1 x0)))
  have e135 : ∀ (x0 x1 x2 x3 : M), (op (d2 x0 x1 x2) x3) = (d4 x0 x3) := fun x0 x1 x2 x3 => (((e82 x3 (op (d2 x0 x1 x2) x3)).symm : (op (d2 x0 x1 x2) x3) = (d4 (op x3 (op x3 (op (d2 x0 x1 x2) x3))) x3)).trans ((congrArg (fun (h : M) => (d4 h x3)) (e71 x3 x0 x1 x2)) : (d4 (op x3 (op x3 (op (d2 x0 x1 x2) x3))) x3) = (d4 x0 x3)))
  have e151 : ∀ (x0 x1 : M), (d4 x0 (d3 x1 (d2 x0 x0 x0))) = x1 := fun x0 x1 => (((e80 x0 (d3 x1 (d2 x0 x0 x0))).symm : (d4 x0 (d3 x1 (d2 x0 x0 x0))) = (op (d2 x0 x0 x0) (d3 x1 (d2 x0 x0 x0)))).trans ((e75 (d2 x0 x0 x0) x1) : (op (d2 x0 x0 x0) (d3 x1 (d2 x0 x0 x0))) = x1))
  have e192 : ∀ (x0 x1 x2 : M), (op (d2 (d1 x0) x1 x2) x0) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 h x1 x2) x0)) (e17 x0).symm) : (op (d2 (d1 x0) x1 x2) x0) = (op (d2 (op x0 (op x0 x0)) x1 x2) x0)).trans ((e83 x0 x0 x1 x2) : (op (d2 (op x0 (op x0 x0)) x1 x2) x0) = x0))
  have e208 : ∀ (x0 x1 x2 : M), (d2 (op x0 (d1 x0)) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op x0 h) x1 x2)) (e17 x0).symm) : (d2 (op x0 (d1 x0)) x1 x2) = (d2 (op x0 (op x0 (op x0 x0))) x1 x2)).trans ((e85 x0 x0 x1 x2) : (d2 (op x0 (op x0 (op x0 x0))) x1 x2) = x0))
  have e210 : ∀ (x0 x1 x2 x3 : M), (d2 (op (i3 x0 x1) x0) x2 x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 (op (i3 x0 x1) h) x2 x3)) (e13 x0 x1).symm) : (d2 (op (i3 x0 x1) x0) x2 x3) = (d2 (op (i3 x0 x1) (op (i3 x0 x1) (op x1 (i3 x0 x1)))) x2 x3)).trans ((e85 (i3 x0 x1) x1 x2 x3) : (d2 (op (i3 x0 x1) (op (i3 x0 x1) (op x1 (i3 x0 x1)))) x2 x3) = x1))
  have e219 : ∀ (x0 x1 x2 x3 x4 : M), (d2 x0 x1 x2) = (d2 x0 x3 x4) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e71 x0 x0 x3 x4).symm) : (d2 x0 x1 x2) = (d2 (op x0 (op x0 (op (d2 x0 x3 x4) x0))) x1 x2)).trans ((e85 x0 (d2 x0 x3 x4) x1 x2) : (d2 (op x0 (op x0 (op (d2 x0 x3 x4) x0))) x1 x2) = (d2 x0 x3 x4)))
  have e241 : ∀ (x0 x1 : M), (d3 (d3 x0 x1) x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e128 x1 x0).symm) : (d3 (d3 x0 x1) x1) = (d3 (op x1 (d4 x0 x1)) x1)).trans ((e76 x1 (d4 x0 x1)) : (d3 (op x1 (d4 x0 x1)) x1) = (d4 x0 x1)))
  have e257 : ∀ (x0 x1 x2 : M), (d3 x0 (d2 (d1 x0) x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h (d2 (d1 x0) x1 x2))) (e192 x0 x1 x2).symm) : (d3 x0 (d2 (d1 x0) x1 x2)) = (d3 (op (d2 (d1 x0) x1 x2) x0) (d2 (d1 x0) x1 x2))).trans ((e76 (d2 (d1 x0) x1 x2) x0) : (d3 (op (d2 (d1 x0) x1 x2) x0) (d2 (d1 x0) x1 x2)) = x0))
  have e264 : ∀ (x0 x1 x2 : M), (op x0 (d1 x0)) = (i1 x0 x1 x2) := fun x0 x1 x2 => (((e31 (op x0 (d1 x0)) x1 x2).symm : (op x0 (d1 x0)) = (i1 (d2 (op x0 (d1 x0)) x1 x2) x1 x2)).trans ((congrArg (fun (h : M) => (i1 h x1 x2)) (e208 x0 x1 x2)) : (i1 (d2 (op x0 (d1 x0)) x1 x2) x1 x2) = (i1 x0 x1 x2)))
  have e271 : ∀ (x0 x1 x2 x3 x4 : M), (i1 (d2 x0 x1 x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (i1 h x3 x4)) (e219 x0 x3 x4 x1 x2).symm) : (i1 (d2 x0 x1 x2) x3 x4) = (i1 (d2 x0 x3 x4) x3 x4)).trans ((e31 x0 x3 x4) : (i1 (d2 x0 x3 x4) x3 x4) = x0))
  have e284 : ∀ (x0 x1 x2 : M), (d3 (i2 x0) (d2 x0 x1 x2)) = (i2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (i2 x0) (d2 h x1 x2))) (e19 x0).symm) : (d3 (i2 x0) (d2 x0 x1 x2)) = (d3 (i2 x0) (d2 (d1 (i2 x0)) x1 x2))).trans ((e257 (i2 x0) x1 x2) : (d3 (i2 x0) (d2 (d1 (i2 x0)) x1 x2)) = (i2 x0)))
  have e285 : ∀ (x0 x1 x2 : M), (d4 x0 (d2 (d1 x0) x1 x2)) = x0 := fun x0 x1 x2 => ((((e241 x0 (d2 (d1 x0) x1 x2)).symm : (d4 x0 (d2 (d1 x0) x1 x2)) = (d3 (d3 x0 (d2 (d1 x0) x1 x2)) (d2 (d1 x0) x1 x2))).trans ((congrArg (fun (h : M) => (d3 h (d2 (d1 x0) x1 x2))) (e257 x0 x1 x2)) : (d3 (d3 x0 (d2 (d1 x0) x1 x2)) (d2 (d1 x0) x1 x2)) = (d3 x0 (d2 (d1 x0) x1 x2)))).trans ((e257 x0 x1 x2) : (d3 x0 (d2 (d1 x0) x1 x2)) = x0))
  have e297 : ∀ (x0 x1 x2 : M), (d3 (i1 x0 x1 x2) x0) = (d1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x0)) (e264 x0 x1 x2).symm) : (d3 (i1 x0 x1 x2) x0) = (d3 (op x0 (d1 x0)) x0)).trans ((e76 x0 (d1 x0)) : (d3 (op x0 (d1 x0)) x0) = (d1 x0)))
  have e319 : ∀ (x0 x1 x2 x3 : M), (d3 x0 (i3 x1 (d2 x0 x2 x3))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d3 h (i3 x1 (d2 x0 x2 x3)))) (e89 x1 x0 x2 x3).symm) : (d3 x0 (i3 x1 (d2 x0 x2 x3))) = (d3 (op (i3 x1 (d2 x0 x2 x3)) x1) (i3 x1 (d2 x0 x2 x3)))).trans ((e76 (i3 x1 (d2 x0 x2 x3)) x1) : (d3 (op (i3 x1 (d2 x0 x2 x3)) x1) (i3 x1 (d2 x0 x2 x3))) = x1))
  have e329 : ∀ (x0 x1 x2 x3 : M), (i3 (d3 x0 x1) (d2 x0 x2 x3)) = x1 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (i3 h (d2 x0 x2 x3))) (e128 x1 x0).symm) : (i3 (d3 x0 x1) (d2 x0 x2 x3)) = (i3 (op x1 (d4 x0 x1)) (d2 x0 x2 x3))).trans ((congrArg (fun (h : M) => (i3 (op x1 h) (d2 x0 x2 x3))) (e135 x0 x2 x3 x1).symm) : (i3 (op x1 (d4 x0 x1)) (d2 x0 x2 x3)) = (i3 (op x1 (op (d2 x0 x2 x3) x1)) (d2 x0 x2 x3)))).trans ((e14 x1 (d2 x0 x2 x3)) : (i3 (op x1 (op (d2 x0 x2 x3) x1)) (d2 x0 x2 x3)) = x1))
  have e343 : ∀ (x0 x1 x2 : M), (d4 x0 (d1 (d2 x0 x1 x2))) = x0 := fun x0 x1 x2 => ((((e135 x0 x1 x2 (d1 (d2 x0 x1 x2))).symm : (d4 x0 (d1 (d2 x0 x1 x2))) = (op (d2 x0 x1 x2) (d1 (d2 x0 x1 x2)))).trans ((e264 (d2 x0 x1 x2) x0 x0) : (op (d2 x0 x1 x2) (d1 (d2 x0 x1 x2))) = (i1 (d2 x0 x1 x2) x0 x0))).trans ((e271 x0 x1 x2 x0 x0) : (i1 (d2 x0 x1 x2) x0 x0) = x0))
  have e348 : ∀ (x0 x2 : M), (d3 (d4 x0 x2) (d2 x0 x0 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(d3 h (d2 x0 x0 x0)), (e151 x0 h)⟩) (d3 (d4 x0 x2) (d2 x0 x0 x0)) x2 (e151 x0 (d4 x0 x2))
  obtain ⟨d5, e349⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 x0 (d2 x1 x1 x1)) := ⟨fun x0 x1 => (d3 x0 (d2 x1 x1 x1)), fun x0 x1 => rfl⟩
  have e350 : ∀ (x0 x1 : M), (d3 x0 (d2 x1 x1 x1)) = (d5 x0 x1) := fun x0 x1 => ((e349 x0 x1).symm : (d3 x0 (d2 x1 x1 x1)) = (d5 x0 x1))
  have e352 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x0) = x1 := fun x0 x1 => (((e349 (d4 x0 x1) x0) : (d5 (d4 x0 x1) x0) = (d3 (d4 x0 x1) (d2 x0 x0 x0))).trans ((e348 x0 x1) : (d3 (d4 x0 x1) (d2 x0 x0 x0)) = x1))
  have e363 : ∀ (x0 x1 x2 : M), (d5 x0 x0) = (d2 (d1 x0) x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x0)) (e285 x0 x1 x2).symm) : (d5 x0 x0) = (d5 (d4 x0 (d2 (d1 x0) x1 x2)) x0)).trans ((e352 x0 (d2 (d1 x0) x1 x2)) : (d5 (d4 x0 (d2 (d1 x0) x1 x2)) x0) = (d2 (d1 x0) x1 x2)))
  have e364 : ∀ (x0 x1 x2 : M), (d5 x0 x0) = (d1 (d2 x0 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x0)) (e343 x0 x1 x2).symm) : (d5 x0 x0) = (d5 (d4 x0 (d1 (d2 x0 x1 x2))) x0)).trans ((e352 x0 (d1 (d2 x0 x1 x2))) : (d5 (d4 x0 (d1 (d2 x0 x1 x2))) x0) = (d1 (d2 x0 x1 x2))))
  have e387 : ∀ (x0 : M), (d3 x0 (d5 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 x0 h)) (e363 x0 x0 x0)) : (d3 x0 (d5 x0 x0)) = (d3 x0 (d2 (d1 x0) x0 x0))).trans ((e257 x0 x0 x0) : (d3 x0 (d2 (d1 x0) x0 x0)) = x0))
  have e399 : ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (i2 (d5 x0 x0)) := fun x0 x1 x2 => (((e18 (d2 x0 x1 x2)).symm : (d2 x0 x1 x2) = (i2 (d1 (d2 x0 x1 x2)))).trans ((congrArg (fun (h : M) => (i2 h)) (e364 x0 x1 x2).symm) : (i2 (d1 (d2 x0 x1 x2))) = (i2 (d5 x0 x0))))
  have e587 : ∀ (x0 x2 x3 x4 : M), (i3 (d3 x0 x4) (d2 x0 x2 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (d3 x0 h)) (fun (h : M) => ⟨(i3 h (d2 x0 x2 x3)), (e319 x0 h x2 x3)⟩) (i3 (d3 x0 x4) (d2 x0 x2 x3)) x4 (e319 x0 (d3 x0 x4) x2 x3)
  obtain ⟨d6, e588⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (i3 x0 (d2 x1 x0 x0)) := ⟨fun x0 x1 => (i3 x0 (d2 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e590 : ∀ (x0 x1 : M), (d3 x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 x0 h)) (e588 x1 x0)) : (d3 x0 (d6 x1 x0)) = (d3 x0 (i3 x1 (d2 x0 x1 x1)))).trans ((e319 x0 x1 x1 x1) : (d3 x0 (i3 x1 (d2 x0 x1 x1))) = x1))
  have e591 : ∀ (x0 x1 : M), (d6 (d3 x0 x1) x0) = x1 := fun x0 x1 => (((e588 (d3 x0 x1) x0) : (d6 (d3 x0 x1) x0) = (i3 (d3 x0 x1) (d2 x0 (d3 x0 x1) (d3 x0 x1)))).trans ((e587 x0 (d3 x0 x1) (d3 x0 x1) x1) : (i3 (d3 x0 x1) (d2 x0 (d3 x0 x1) (d3 x0 x1))) = x1))
  have e601 : ∀ (x0 x1 : M), (op (d6 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d6 x0 x1) h)) (e590 x1 x0).symm) : (op (d6 x0 x1) x0) = (op (d6 x0 x1) (d3 x1 (d6 x0 x1)))).trans ((e75 (d6 x0 x1) x1) : (op (d6 x0 x1) (d3 x1 (d6 x0 x1))) = x1))
  have e608 : ∀ (x0 x1 x2 : M), (d6 x0 x0) = (d2 (d1 x0) x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d6 h x0)) (e257 x0 x1 x2).symm) : (d6 x0 x0) = (d6 (d3 x0 (d2 (d1 x0) x1 x2)) x0)).trans ((e591 x0 (d2 (d1 x0) x1 x2)) : (d6 (d3 x0 (d2 (d1 x0) x1 x2)) x0) = (d2 (d1 x0) x1 x2)))
  have e609 : ∀ (x0 x1 x2 : M), (d6 (d1 x0) (i1 x0 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d6 h (i1 x0 x1 x2))) (e297 x0 x1 x2).symm) : (d6 (d1 x0) (i1 x0 x1 x2)) = (d6 (d3 (i1 x0 x1 x2) x0) (i1 x0 x1 x2))).trans ((e591 (i1 x0 x1 x2) x0) : (d6 (d3 (i1 x0 x1 x2) x0) (i1 x0 x1 x2)) = x0))
  have e610 : ∀ (x0 x1 : M), (d2 x0 x0 x0) = (d6 (d5 x1 x0) x1) := fun x0 x1 => (((e591 x1 (d2 x0 x0 x0)).symm : (d2 x0 x0 x0) = (d6 (d3 x1 (d2 x0 x0 x0)) x1)).trans ((congrArg (fun (h : M) => (d6 h x1)) (e350 x1 x0)) : (d6 (d3 x1 (d2 x0 x0 x0)) x1) = (d6 (d5 x1 x0) x1)))
  have e611 : ∀ (x0 : M), (d5 x0 x0) = (d6 x0 x0) := fun x0 => (((e591 x0 (d5 x0 x0)).symm : (d5 x0 x0) = (d6 (d3 x0 (d5 x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d6 h x0)) (e387 x0)) : (d6 (d3 x0 (d5 x0 x0)) x0) = (d6 x0 x0)))
  have e613 : ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (d6 (i2 x0) (i2 x0)) := fun x0 x1 x2 => (((e591 (i2 x0) (d2 x0 x1 x2)).symm : (d2 x0 x1 x2) = (d6 (d3 (i2 x0) (d2 x0 x1 x2)) (i2 x0))).trans ((congrArg (fun (h : M) => (d6 h (i2 x0))) (e284 x0 x1 x2)) : (d6 (d3 (i2 x0) (d2 x0 x1 x2)) (i2 x0)) = (d6 (i2 x0) (i2 x0))))
  have e627 : ∀ (x0 x1 : M), (i3 (op x0 x1) (d6 x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op x0 h) (d6 x0 x1))) (e601 x0 x1).symm) : (i3 (op x0 x1) (d6 x0 x1)) = (i3 (op x0 (op (d6 x0 x1) x0)) (d6 x0 x1))).trans ((e14 x0 (d6 x0 x1)) : (i3 (op x0 (op (d6 x0 x1) x0)) (d6 x0 x1)) = x0))
  have e652 : ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (i2 (d6 x0 x0)) := fun x0 x1 x2 => (((e399 x0 x1 x2) : (d2 x0 x1 x2) = (i2 (d5 x0 x0))).trans ((congrArg (fun (h : M) => (i2 h)) (e611 x0)) : (i2 (d5 x0 x0)) = (i2 (d6 x0 x0))))
  have e661 : ∀ (x0 x1 x2 : M), (i1 (i2 (d6 x0 x0)) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e652 x0 x0 x0).symm) : (i1 (i2 (d6 x0 x0)) x1 x2) = (i1 (d2 x0 x0 x0) x1 x2)).trans ((e271 x0 x0 x0 x1 x2) : (i1 (d2 x0 x0 x0) x1 x2) = x0))
  have e719 : ∀ (x0 x1 : M), (i3 x0 (d6 x1 (d3 x0 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (d6 x1 (d3 x0 x1)))) (e75 x1 x0).symm) : (i3 x0 (d6 x1 (d3 x0 x1))) = (i3 (op x1 (d3 x0 x1)) (d6 x1 (d3 x0 x1)))).trans ((e627 x1 (d3 x0 x1)) : (i3 (op x1 (d3 x0 x1)) (d6 x1 (d3 x0 x1))) = x1))
  have e740 : ∀ (x0 : M), (d6 (d6 x0 x0) x0) = (i2 (d6 x0 x0)) := fun x0 => ((((congrArg (fun (h : M) => (d6 h x0)) (e19 (d6 x0 x0)).symm) : (d6 (d6 x0 x0) x0) = (d6 (d1 (i2 (d6 x0 x0))) x0)).trans ((congrArg (fun (h : M) => (d6 (d1 (i2 (d6 x0 x0))) h)) (e661 x0 x0 x0).symm) : (d6 (d1 (i2 (d6 x0 x0))) x0) = (d6 (d1 (i2 (d6 x0 x0))) (i1 (i2 (d6 x0 x0)) x0 x0)))).trans ((e609 (i2 (d6 x0 x0)) x0 x0) : (d6 (d1 (i2 (d6 x0 x0))) (i1 (i2 (d6 x0 x0)) x0 x0)) = (i2 (d6 x0 x0))))
  have e805 : ∀ (x0 x1 : M), (i3 (d3 (op x0 (d1 x0)) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (d3 (op x0 (d1 x0)) x1) h)) (e208 x0 x0 x0).symm) : (i3 (d3 (op x0 (d1 x0)) x1) x0) = (i3 (d3 (op x0 (d1 x0)) x1) (d2 (op x0 (d1 x0)) x0 x0))).trans ((e329 (op x0 (d1 x0)) x1 x0 x0) : (i3 (d3 (op x0 (d1 x0)) x1) (d2 (op x0 (d1 x0)) x0 x0)) = x1))
  have e903 : ∀ (x0 : M), (d6 (i2 x0) (i2 x0)) = (i2 (d6 x0 x0)) := fun x0 => (((e613 x0 x0 x0).symm : (d6 (i2 x0) (i2 x0)) = (d2 x0 x0 x0)).trans ((e652 x0 x0 x0) : (d2 x0 x0 x0) = (i2 (d6 x0 x0))))
  obtain ⟨d7, e1230⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (d3 (op x1 (d1 x1)) x0) := ⟨fun x0 x1 => (d3 (op x1 (d1 x1)) x0), fun x0 x1 => rfl⟩
  have e1232 : ∀ (x0 x1 : M), (i3 (d7 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h x1)) (e1230 x0 x1)) : (i3 (d7 x0 x1) x1) = (i3 (d3 (op x1 (d1 x1)) x0) x1)).trans ((e805 x1 x0) : (i3 (d3 (op x1 (d1 x1)) x0) x1) = x0))
  have e1240 : ∀ (x0 x1 x2 x3 : M), (d2 (op x0 (d7 x0 x1)) x2 x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 (op h (d7 x0 x1)) x2 x3)) (e1232 x0 x1).symm) : (d2 (op x0 (d7 x0 x1)) x2 x3) = (d2 (op (i3 (d7 x0 x1) x1) (d7 x0 x1)) x2 x3)).trans ((e210 (d7 x0 x1) x1 x2 x3) : (d2 (op (i3 (d7 x0 x1) x1) (d7 x0 x1)) x2 x3) = x1))
  have e1843 : ∀ (x0 x2 x3 x4 : M), (op x0 (d7 x0 (d2 x4 x2 x3))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (d2 h x2 x3)) (fun (h : M) => ⟨(op x0 (d7 x0 h)), (e1240 x0 h x2 x3)⟩) (op x0 (d7 x0 (d2 x4 x2 x3))) x4 (e1240 x0 (d2 x4 x2 x3) x2 x3)
  obtain ⟨d8, e1844⟩ : ∃ d8 : M → M, ∀ (x0 : M), (d8 x0) = (op x0 (d7 x0 x0)) := ⟨fun x0 => (op x0 (d7 x0 x0)), fun x0 => rfl⟩
  have e1847 : ∀ (x0 x1 x2 : M), (d8 (d2 x0 x1 x2)) = x0 := fun x0 x1 x2 => (((e1844 (d2 x0 x1 x2)) : (d8 (d2 x0 x1 x2)) = (op (d2 x0 x1 x2) (d7 (d2 x0 x1 x2) (d2 x0 x1 x2)))).trans ((e1843 (d2 x0 x1 x2) x1 x2 x0) : (op (d2 x0 x1 x2) (d7 (d2 x0 x1 x2) (d2 x0 x1 x2))) = x0))
  have e1848 : ∀ (x0 x1 x2 x3 : M), (op x0 (d7 x0 (d2 x1 x2 x3))) = x1 := fun x0 x1 x2 x3 => ((e1843 x0 x2 x3 x1) : (op x0 (d7 x0 (d2 x1 x2 x3))) = x1)
  have e1887 : ∀ (x0 : M), (d8 (d6 x0 x0)) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (d8 h)) (e608 x0 x0 x0)) : (d8 (d6 x0 x0)) = (d8 (d2 (d1 x0) x0 x0))).trans ((e1847 (d1 x0) x0 x0) : (d8 (d2 (d1 x0) x0 x0)) = (d1 x0)))
  have e1888 : ∀ (x0 x1 : M), (d8 (d6 (d5 x0 x1) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d8 h)) (e610 x1 x0).symm) : (d8 (d6 (d5 x0 x1) x0)) = (d8 (d2 x1 x1 x1))).trans ((e1847 x1 x1 x1) : (d8 (d2 x1 x1 x1)) = x1))
  have e1897 : ∀ (x0 x1 : M), (i3 (i2 (d6 x0 x0)) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i3 h x1)) (e652 x0 x0 (d7 (op x0 x0) (d2 x1 x0 x0))).symm) : (i3 (i2 (d6 x0 x0)) x1) = (i3 (d2 x0 x0 (d7 (op x0 x0) (d2 x1 x0 x0))) x1)).trans ((congrArg (fun (h : M) => (i3 (d2 x0 x0 (d7 (op x0 x0) (d2 x1 x0 x0))) h)) (e1848 (op x0 x0) x1 x0 x0).symm) : (i3 (d2 x0 x0 (d7 (op x0 x0) (d2 x1 x0 x0))) x1) = (i3 (d2 x0 x0 (d7 (op x0 x0) (d2 x1 x0 x0))) (op (op x0 x0) (d7 (op x0 x0) (d2 x1 x0 x0)))))).trans ((e40 x0 x0 (d7 (op x0 x0) (d2 x1 x0 x0))) : (i3 (d2 x0 x0 (d7 (op x0 x0) (d2 x1 x0 x0))) (op (op x0 x0) (d7 (op x0 x0) (d2 x1 x0 x0)))) = x0))
  have e2087 : ∀ (x0 x2 : M), (d6 (d5 x0 (d8 x2)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d8 h)) (fun (h : M) => ⟨(d6 (d5 x0 h) x0), (e1888 x0 h)⟩) (d6 (d5 x0 (d8 x2)) x0) x2 (e1888 x0 (d8 x2))
  obtain ⟨d9, e2088⟩ : ∃ d9 : M → M, ∀ (x0 : M), (d9 x0) = (d6 (d5 x0 x0) x0) := ⟨fun x0 => (d6 (d5 x0 x0) x0), fun x0 => rfl⟩
  have e2089 : ∀ (x0 : M), (i2 (d6 x0 x0)) = (d9 x0) := fun x0 => ((((e740 x0).symm : (i2 (d6 x0 x0)) = (d6 (d6 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d6 h x0)) (e611 x0).symm) : (d6 (d6 x0 x0) x0) = (d6 (d5 x0 x0) x0))).trans ((e2088 x0).symm : (d6 (d5 x0 x0) x0) = (d9 x0)))
  have e2091 : ∀ (x0 : M), (d9 (d8 x0)) = x0 := fun x0 => (((e2088 (d8 x0)) : (d9 (d8 x0)) = (d6 (d5 (d8 x0) (d8 x0)) (d8 x0))).trans ((e2087 (d8 x0) x0) : (d6 (d5 (d8 x0) (d8 x0)) (d8 x0)) = x0))
  have e2107 : ∀ (x0 : M), (d6 x0 x0) = (d9 (d1 x0)) := fun x0 => (((e2091 (d6 x0 x0)).symm : (d6 x0 x0) = (d9 (d8 (d6 x0 x0)))).trans ((congrArg (fun (h : M) => (d9 h)) (e1887 x0)) : (d9 (d8 (d6 x0 x0))) = (d9 (d1 x0))))
  have e2121 : ∀ (x0 : M), (i2 (d9 x0)) = (d9 (i2 x0)) := fun x0 => ((((congrArg (fun (h : M) => (i2 h)) (e2089 x0).symm) : (i2 (d9 x0)) = (i2 (i2 (d6 x0 x0)))).trans ((congrArg (fun (h : M) => (i2 h)) (e903 x0).symm) : (i2 (i2 (d6 x0 x0))) = (i2 (d6 (i2 x0) (i2 x0))))).trans ((e2089 (i2 x0)) : (i2 (d6 (i2 x0) (i2 x0))) = (d9 (i2 x0))))
  have e2202 : ∀ (x0 x1 : M), (i3 (d9 x0) x1) = x0 := fun x0 x1 => (((((congrArg (fun (h : M) => (i3 (d9 h) x1)) (e18 x0).symm) : (i3 (d9 x0) x1) = (i3 (d9 (i2 (d1 x0))) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e2121 (d1 x0)).symm) : (i3 (d9 (i2 (d1 x0))) x1) = (i3 (i2 (d9 (d1 x0))) x1))).trans ((congrArg (fun (h : M) => (i3 (i2 h) x1)) (e2107 x0).symm) : (i3 (i2 (d9 (d1 x0))) x1) = (i3 (i2 (d6 x0 x0)) x1))).trans ((e1897 x0 x1) : (i3 (i2 (d6 x0 x0)) x1) = x0))
  have e2206 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e719 (d9 x1) x0).symm : x0 = (i3 (d9 x1) (d6 x0 (d3 (d9 x1) x0)))).trans ((e2202 x1 (d6 x0 (d3 (d9 x1) x0))) : (i3 (d9 x1) (d6 x0 (d3 (d9 x1) x0))) = x1))
  intro ua ub
  exact (e2206 ua ua).symm.trans (e2206 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op x2 (op x3 x0))) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 x3 : M) => hL x0 x1 x3 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op x2 (op x3 x0))) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

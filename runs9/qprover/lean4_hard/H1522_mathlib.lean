import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x3) x2)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x3) x2)) x0)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c900 (op (op c910 c911) c910)) c900) = (op (op c901 (op (op c910 c911) c910)) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op (op x2 x3) x2)) x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op (op x2 x3) x2)) x1)) x0) x0) = x1)
    have s2_4 : (op (op c900 (op (op c910 c911) c910)) c900) = (op (op c901 (op (op c910 c911) c910)) c901) := (hyp : (op (op c900 (op (op c910 c911) c910)) c900) = (op (op c901 (op (op c910 c911) c910)) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c910 c911).symm : c900 = (op (op (op c900 (op (op c900 (op (op c910 c911) c910)) c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 h) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 (op (op c910 c911) c910)) c900)) c900) c900) = (op (op (op c900 (op (op c901 (op (op c910 c911) c910)) c901)) c900) c900))).trans ((s2_3 c900 c901 c910 c911) : (op (op (op c900 (op (op c901 (op (op c910 c911) c910)) c901)) c900) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i1 x3 x1 x2) (op (op x1 x2) x1)) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op (op x1 x2) x1)) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op (op x1 x2) x1)) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op (op x1 x2) x1)) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x0 (op (op x1 x2) x1)) x0) x1 x2) x0 (e2 x1 x2 (op (op x0 (op (op x1 x2) x1)) x0))
  have j4 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op (op x2 x3) x2)) x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op (op x2 x3) x2)) x1)) x0) x0) = x1)
    have s4_6 : ∀ (x0 x1 x2 : M), (op (op (i1 x0 x1 x2) (op (op x1 x2) x1)) (i1 x0 x1 x2)) = x0 := fun x0 x1 x2 => ((e2 x1 x2 x0) : (op (op (i1 x0 x1 x2) (op (op x1 x2) x1)) (i1 x0 x1 x2)) = x0)
    have s4_7 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op (op x1 x2) x1)) x0) x1 x2) = x0 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (i1 (op (op x0 (op (op x1 x2) x1)) x0) x1 x2) = x0)
    have s4_8 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s4_9 : ∀ (x0 : M), (i1 (op (op x0 (op (op c901 c901) c901)) x0) c900 c900) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 (op (op x0 h) x0) c900 c900)) s4_8.symm) : (i1 (op (op x0 (op (op c901 c901) c901)) x0) c900 c900) = (i1 (op (op x0 (op (op c900 c900) c900)) x0) c900 c900)).trans ((s4_7 x0 c900 c900) : (i1 (op (op x0 (op (op c900 c900) c900)) x0) c900 c900) = x0))
    have s4_18 : ∀ (x0 : M), (i1 x0 c900 c900) = (i1 x0 c901 c901) := fun x0 => (((congrArg (fun (h : M) => (i1 h c900 c900)) (s4_6 x0 c901 c901).symm) : (i1 x0 c900 c900) = (i1 (op (op (i1 x0 c901 c901) (op (op c901 c901) c901)) (i1 x0 c901 c901)) c900 c900)).trans ((s4_9 (i1 x0 c901 c901)) : (i1 (op (op (i1 x0 c901 c901) (op (op c901 c901) c901)) (i1 x0 c901 c901)) c900 c900) = (i1 x0 c901 c901)))
    have s4_19 : ∀ (x0 x1 x2 x3 : M), (op x0 (i1 x0 x1 (op (op x2 x3) x2))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (i1 x0 x1 (op (op x2 x3) x2)))) (s4_6 x0 x1 (op (op x2 x3) x2)).symm) : (op x0 (i1 x0 x1 (op (op x2 x3) x2))) = (op (op (op (i1 x0 x1 (op (op x2 x3) x2)) (op (op x1 (op (op x2 x3) x2)) x1)) (i1 x0 x1 (op (op x2 x3) x2))) (i1 x0 x1 (op (op x2 x3) x2)))).trans ((s4_5 (i1 x0 x1 (op (op x2 x3) x2)) x1 x2 x3) : (op (op (op (i1 x0 x1 (op (op x2 x3) x2)) (op (op x1 (op (op x2 x3) x2)) x1)) (i1 x0 x1 (op (op x2 x3) x2))) (i1 x0 x1 (op (op x2 x3) x2))) = x1))
    have s4_28 : ∀ (x0 x1 x2 : M), (op x0 (i1 x0 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (i1 x0 x1 h))) (s4_6 x2 x0 x0).symm) : (op x0 (i1 x0 x1 x2)) = (op x0 (i1 x0 x1 (op (op (i1 x2 x0 x0) (op (op x0 x0) x0)) (i1 x2 x0 x0))))).trans ((s4_19 x0 x1 (i1 x2 x0 x0) (op (op x0 x0) x0)) : (op x0 (i1 x0 x1 (op (op (i1 x2 x0 x0) (op (op x0 x0) x0)) (i1 x2 x0 x0)))) = x1))
    have s4_34 : c900 = c901 := ((((s4_28 c900 c900 c900).symm : c900 = (op c900 (i1 c900 c900 c900))).trans ((congrArg (fun (h : M) => (op c900 h)) (s4_18 c900)) : (op c900 (i1 c900 c900 c900)) = (op c900 (i1 c900 c901 c901)))).trans ((s4_28 c900 c901 c901) : (op c900 (i1 c900 c901 c901)) = c901))
    exact (s4_34 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (op (i2 x1) (i2 x1)) (i2 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op (op x0 x0) x0)) = x0 := fun x0 => j4 (i2 (op (op x0 x0) x0)) x0 (e4 (op (op x0 x0) x0))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op (op x2 x3) x2)) x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op (op x2 x3) x2)) x1)) x0) x0) = x1)
  have e8 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op (op x1 x2) x1)) x0) x1 x2) = x0 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (i1 (op (op x0 (op (op x1 x2) x1)) x0) x1 x2) = x0)
  have e10 : ∀ (x0 : M), (i2 (op (op x0 x0) x0)) = x0 := fun x0 => ((e5 x0) : (i2 (op (op x0 x0) x0)) = x0)
  have e11 : ∀ (x1 : M), (op (op (i2 x1) (i2 x1)) (i2 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i2 h)) (fun (h : M) => ⟨(op (op h h) h), (e10 h)⟩) (op (op (i2 x1) (i2 x1)) (i2 x1)) x1 (e10 (i2 x1))
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e12 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e15 : ∀ (x0 : M), (d1 (i2 x0)) = x0 := fun x0 => (((e12 (i2 x0)) : (d1 (i2 x0)) = (op (op (i2 x0) (i2 x0)) (i2 x0))).trans ((e11 x0) : (op (op (i2 x0) (i2 x0)) (i2 x0)) = x0))
  have e18 : ∀ (x1 x2 x3 : M), (op (op (i1 x3 x1 x2) (op (op x1 x2) x1)) (i1 x3 x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x1 x2)) (fun (h : M) => ⟨(op (op h (op (op x1 x2) x1)) h), (e8 h x1 x2)⟩) (op (op (i1 x3 x1 x2) (op (op x1 x2) x1)) (i1 x3 x1 x2)) x3 (e8 (i1 x3 x1 x2) x1 x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op x0 (op (op x1 x2) x1)) x0) := ⟨fun x0 x1 x2 => (op (op x0 (op (op x1 x2) x1)) x0), fun x0 x1 x2 => rfl⟩
  have e20 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x2) x1)) x0) = (d2 x0 x1 x2) := fun x0 x1 x2 => ((e19 x0 x1 x2).symm : (op (op x0 (op (op x1 x2) x1)) x0) = (d2 x0 x1 x2))
  have e22 : ∀ (x0 x1 x2 : M), (d2 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e19 (i1 x0 x1 x2) x1 x2) : (d2 (i1 x0 x1 x2) x1 x2) = (op (op (i1 x0 x1 x2) (op (op x1 x2) x1)) (i1 x0 x1 x2))).trans ((e18 x1 x2 x0) : (op (op (i1 x0 x1 x2) (op (op x1 x2) x1)) (i1 x0 x1 x2)) = x0))
  have e25 : ∀ (x0 x1 : M), (i1 (op (op x0 (d1 x1)) x0) x1 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op (op x0 h) x0) x1 x1)) (e13 x1).symm) : (i1 (op (op x0 (d1 x1)) x0) x1 x1) = (i1 (op (op x0 (op (op x1 x1) x1)) x0) x1 x1)).trans ((e8 x0 x1 x1) : (i1 (op (op x0 (op (op x1 x1) x1)) x0) x1 x1) = x0))
  have e36 : ∀ (x1 x2 : M), (op (op (i1 x2 x1 x1) (d1 x1)) (i1 x2 x1 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1 x1)) (fun (h : M) => ⟨(op (op h (d1 x1)) h), (e25 h x1)⟩) (op (op (i1 x2 x1 x1) (d1 x1)) (i1 x2 x1 x1)) x2 (e25 (i1 x2 x1 x1) x1)
  obtain ⟨d3, e37⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 (d1 x1)) x0) := ⟨fun x0 x1 => (op (op x0 (d1 x1)) x0), fun x0 x1 => rfl⟩
  have e38 : ∀ (x0 x1 : M), (op (op x0 (d1 x1)) x0) = (d3 x0 x1) := fun x0 x1 => ((e37 x0 x1).symm : (op (op x0 (d1 x1)) x0) = (d3 x0 x1))
  have e40 : ∀ (x0 x1 : M), (d3 (i1 x0 x1 x1) x1) = x0 := fun x0 x1 => (((e37 (i1 x0 x1 x1) x1) : (d3 (i1 x0 x1 x1) x1) = (op (op (i1 x0 x1 x1) (d1 x1)) (i1 x0 x1 x1))).trans ((e36 x1 x0) : (op (op (i1 x0 x1 x1) (d1 x1)) (i1 x0 x1 x1)) = x0))
  have e49 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d3 x0 (i2 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e15 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (d1 (i2 x1))) x0)).trans ((e38 x0 (i2 x1)) : (op (op x0 (d1 (i2 x1))) x0) = (d3 x0 (i2 x1))))
  have e54 : ∀ (x0 x1 x2 : M), (op (op x0 (d3 x1 x2)) x0) = (d2 x0 x1 (d1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e38 x1 x2).symm) : (op (op x0 (d3 x1 x2)) x0) = (op (op x0 (op (op x1 (d1 x2)) x1)) x0)).trans ((e20 x0 x1 (d1 x2)) : (op (op x0 (op (op x1 (d1 x2)) x1)) x0) = (d2 x0 x1 (d1 x2))))
  have e61 : ∀ (x0 x1 x2 : M), (d3 x0 (i2 (d3 x1 x2))) = (d2 x0 x1 (d1 x2)) := fun x0 x1 x2 => (((e49 x0 (d3 x1 x2)).symm : (d3 x0 (i2 (d3 x1 x2))) = (op (op x0 (d3 x1 x2)) x0)).trans ((e54 x0 x1 x2) : (op (op x0 (d3 x1 x2)) x0) = (d2 x0 x1 (d1 x2))))
  have e64 : ∀ (x0 x1 x2 : M), (d2 x0 (i1 x1 x2 x2) (d1 x2)) = (d3 x0 (i2 x1)) := fun x0 x1 x2 => (((e61 x0 (i1 x1 x2 x2) x2).symm : (d2 x0 (i1 x1 x2 x2) (d1 x2)) = (d3 x0 (i2 (d3 (i1 x1 x2 x2) x2)))).trans ((congrArg (fun (h : M) => (d3 x0 (i2 h))) (e40 x1 x2)) : (d3 x0 (i2 (d3 (i1 x1 x2 x2) x2))) = (d3 x0 (i2 x1))))
  have e80 : ∀ (x0 x1 x2 : M), (d3 (i1 x0 (i1 x1 x2 x2) (d1 x2)) (i2 x1)) = x0 := fun x0 x1 x2 => (((e64 (i1 x0 (i1 x1 x2 x2) (d1 x2)) x1 x2).symm : (d3 (i1 x0 (i1 x1 x2 x2) (d1 x2)) (i2 x1)) = (d2 (i1 x0 (i1 x1 x2 x2) (d1 x2)) (i1 x1 x2 x2) (d1 x2))).trans ((e22 x0 (i1 x1 x2 x2) (d1 x2)) : (d2 (i1 x0 (i1 x1 x2 x2) (d1 x2)) (i1 x1 x2 x2) (d1 x2)) = x0))
  obtain ⟨d4, e87⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (i1 x0 (i1 x1 x0 x0) (d1 x0)) := ⟨fun x0 x1 => (i1 x0 (i1 x1 x0 x0) (d1 x0)), fun x0 x1 => rfl⟩
  have e89 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) (i2 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (i2 x1))) (e87 x0 x1)) : (d3 (d4 x0 x1) (i2 x1)) = (d3 (i1 x0 (i1 x1 x0 x0) (d1 x0)) (i2 x1))).trans ((e80 x0 x1 x0) : (d3 (i1 x0 (i1 x1 x0 x0) (d1 x0)) (i2 x1)) = x0))
  have e101 : ∀ (x0 x1 x2 : M), (d2 (d4 x0 (d3 x1 x2)) x1 (d1 x2)) = x0 := fun x0 x1 x2 => (((e61 (d4 x0 (d3 x1 x2)) x1 x2).symm : (d2 (d4 x0 (d3 x1 x2)) x1 (d1 x2)) = (d3 (d4 x0 (d3 x1 x2)) (i2 (d3 x1 x2)))).trans ((e89 x0 (d3 x1 x2)) : (d3 (d4 x0 (d3 x1 x2)) (i2 (d3 x1 x2))) = x0))
  have e128 : ∀ (x0 x1 x2 : M), (d2 (d4 x0 x1) (d4 x1 x2) x2) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d2 (d4 x0 x1) (d4 x1 x2) h)) (e15 x2).symm) : (d2 (d4 x0 x1) (d4 x1 x2) x2) = (d2 (d4 x0 x1) (d4 x1 x2) (d1 (i2 x2)))).trans ((congrArg (fun (h : M) => (d2 (d4 x0 h) (d4 x1 x2) (d1 (i2 x2)))) (e89 x1 x2).symm) : (d2 (d4 x0 x1) (d4 x1 x2) (d1 (i2 x2))) = (d2 (d4 x0 (d3 (d4 x1 x2) (i2 x2))) (d4 x1 x2) (d1 (i2 x2))))).trans ((e101 x0 (d4 x1 x2) (i2 x2)) : (d2 (d4 x0 (d3 (d4 x1 x2) (i2 x2))) (d4 x1 x2) (d1 (i2 x2))) = x0))
  have e130 : ∀ (x1 x2 x3 : M), (d4 (d2 x3 (d4 x1 x2) x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h (d4 x1 x2) x2)) (fun (h : M) => ⟨(d4 h x1), (e128 h x1 x2)⟩) (d4 (d2 x3 (d4 x1 x2) x2) x1) x3 (e128 (d2 x3 (d4 x1 x2) x2) x1 x2)
  have e131 : ∀ (x0 x1 x2 : M), (d4 (d2 x0 (d4 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => ((e130 x1 x2 x0) : (d4 (d2 x0 (d4 x1 x2) x2) x1) = x0)
  obtain ⟨d5, e135⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d2 x0 (d4 x1 x0) x0) := ⟨fun x0 x1 => (d2 x0 (d4 x1 x0) x0), fun x0 x1 => rfl⟩
  have e137 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e135 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (d2 x0 (d4 x1 x0) x0) x1)).trans ((e131 x0 x1 x0) : (d4 (d2 x0 (d4 x1 x0) x0) x1) = x0))
  have e147 : ∀ (x0 x1 : M), (d3 x0 (i2 x1)) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (i2 x1))) (e137 x0 x1).symm) : (d3 x0 (i2 x1)) = (d3 (d4 (d5 x0 x1) x1) (i2 x1))).trans ((e89 (d5 x0 x1) x1) : (d3 (d4 (d5 x0 x1) x1) (i2 x1)) = (d5 x0 x1)))
  have e152 : ∀ (x0 x1 x2 : M), (d2 x0 (d4 x1 x2) x2) = (d5 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d4 x1 x2) x2)) (e137 x0 x1).symm) : (d2 x0 (d4 x1 x2) x2) = (d2 (d4 (d5 x0 x1) x1) (d4 x1 x2) x2)).trans ((e128 (d5 x0 x1) x1 x2) : (d2 (d4 (d5 x0 x1) x1) (d4 x1 x2) x2) = (d5 x0 x1)))
  have e167 : ∀ (x0 x1 x2 : M), (d5 x0 (d5 x1 x2)) = (d2 x0 x1 x2) := fun x0 x1 x2 => (((e152 x0 (d5 x1 x2) x2).symm : (d5 x0 (d5 x1 x2)) = (d2 x0 (d4 (d5 x1 x2) x2) x2)).trans ((congrArg (fun (h : M) => (d2 x0 h x2)) (e137 x1 x2)) : (d2 x0 (d4 (d5 x1 x2) x2) x2) = (d2 x0 x1 x2)))
  have e213 : ∀ (x0 x1 x2 x3 : M), (op (d5 x0 (d2 x1 x2 x3)) x0) = x1 := fun x0 x1 x2 x3 => (((((((((congrArg (fun (h : M) => (op h x0)) (e147 x0 (d2 x1 x2 x3)).symm) : (op (d5 x0 (d2 x1 x2 x3)) x0) = (op (d3 x0 (i2 (d2 x1 x2 x3))) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e49 x0 (d2 x1 x2 x3)).symm) : (op (d3 x0 (i2 (d2 x1 x2 x3))) x0) = (op (op (op x0 (d2 x1 x2 x3)) x0) x0))).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e167 x1 x2 x3).symm) : (op (op (op x0 (d2 x1 x2 x3)) x0) x0) = (op (op (op x0 (d5 x1 (d5 x2 x3))) x0) x0))).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e147 x1 (d5 x2 x3)).symm) : (op (op (op x0 (d5 x1 (d5 x2 x3))) x0) x0) = (op (op (op x0 (d3 x1 (i2 (d5 x2 x3)))) x0) x0))).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e49 x1 (d5 x2 x3)).symm) : (op (op (op x0 (d3 x1 (i2 (d5 x2 x3)))) x0) x0) = (op (op (op x0 (op (op x1 (d5 x2 x3)) x1)) x0) x0))).trans ((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 h) x1)) x0) x0)) (e147 x2 x3).symm) : (op (op (op x0 (op (op x1 (d5 x2 x3)) x1)) x0) x0) = (op (op (op x0 (op (op x1 (d3 x2 (i2 x3))) x1)) x0) x0))).trans ((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 h) x1)) x0) x0)) (e49 x2 x3).symm) : (op (op (op x0 (op (op x1 (d3 x2 (i2 x3))) x1)) x0) x0) = (op (op (op x0 (op (op x1 (op (op x2 x3) x2)) x1)) x0) x0))).trans ((e6 x0 x1 x2 x3) : (op (op (op x0 (op (op x1 (op (op x2 x3) x2)) x1)) x0) x0) = x1))
  have e220 : ∀ (x0 x2 x3 x4 : M), (d2 (op (d5 x0 x4) x0) x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (d5 x0 h) x0)) (fun (h : M) => ⟨(d2 h x2 x3), (e213 x0 h x2 x3)⟩) (d2 (op (d5 x0 x4) x0) x2 x3) x4 (e213 x0 (op (d5 x0 x4) x0) x2 x3)
  have e221 : ∀ (x0 x1 x2 x3 : M), (d2 (op (d5 x0 x1) x0) x2 x3) = x1 := fun x0 x1 x2 x3 => ((e220 x0 x2 x3 x1) : (d2 (op (d5 x0 x1) x0) x2 x3) = x1)
  have e227 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1 x2) x0) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h x0)) (e167 x0 x1 x2).symm) : (op (d2 x0 x1 x2) x0) = (op (d5 x0 (d5 x1 x2)) x0)).trans ((congrArg (fun (h : M) => (op (d5 x0 h) x0)) (e152 x1 x2 x0).symm) : (op (d5 x0 (d5 x1 x2)) x0) = (op (d5 x0 (d2 x1 (d4 x2 x0) x0)) x0))).trans ((e213 x0 x1 (d4 x2 x0) x0) : (op (d5 x0 (d2 x1 (d4 x2 x0) x0)) x0) = x1))
  have e298 : ∀ (x0 x1 x2 : M), (op x0 (op (d5 x1 x0) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (d5 x1 x0) x1))) (e221 x1 x0 x2 x0).symm) : (op x0 (op (d5 x1 x0) x1)) = (op (d2 (op (d5 x1 x0) x1) x2 x0) (op (d5 x1 x0) x1))).trans ((e227 (op (d5 x1 x0) x1) x2 x0) : (op (d2 (op (d5 x1 x0) x1) x2 x0) (op (d5 x1 x0) x1)) = x2))
  intro ua ub
  exact (e298 ua ua ua).symm.trans (e298 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x3) x2)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

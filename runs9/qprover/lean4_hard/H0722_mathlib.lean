import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) x1) (op (op (op x1 x2) x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) x1) (op (op (op x1 x2) x1) x0)) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) x2)) x0) = x2)
    have s2_4 : (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901) := (hyp : (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900).symm : c900 = (op (op (op (op c910 c911) c910) (op (op (op c910 c911) c910) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c911) c910) h) c910)) s2_4) : (op (op (op (op c910 c911) c910) (op (op (op c910 c911) c910) c900)) c910) = (op (op (op (op c910 c911) c910) (op (op (op c910 c911) c910) c901)) c910))).trans ((s2_3 c910 c911 c901) : (op (op (op (op c910 c911) c910) (op (op (op c910 c911) c910) c901)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) x1) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 x2) x1) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 x2) x1) x0) x1 x2) x0 (e2 x1 x2 (op (op (op x1 x2) x1) x0))
  have j4 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) x2)) x0) = x2)
    have s4_6 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (i1 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e2 x0 x1 x2) : (op (op (op x0 x1) x0) (i1 x2 x0 x1)) = x2)
    have s4_7 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x1) x0) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op (op x0 x1) x0) x2) x0 x1) = x2)
    have s4_8 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s4_9 : ∀ (x0 : M), (op (op (op c901 c901) c901) (i1 x0 c900 c900)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h (i1 x0 c900 c900))) s4_8.symm) : (op (op (op c901 c901) c901) (i1 x0 c900 c900)) = (op (op (op c900 c900) c900) (i1 x0 c900 c900))).trans ((s4_6 c900 c900 x0) : (op (op (op c900 c900) c900) (i1 x0 c900 c900)) = x0))
    have s4_16 : ∀ (x0 : M), (i1 x0 c900 c900) = (i1 x0 c901 c901) := fun x0 => (((s4_7 c901 c901 (i1 x0 c900 c900)).symm : (i1 x0 c900 c900) = (i1 (op (op (op c901 c901) c901) (i1 x0 c900 c900)) c901 c901)).trans ((congrArg (fun (h : M) => (i1 h c901 c901)) (s4_9 x0)) : (i1 (op (op (op c901 c901) c901) (i1 x0 c900 c900)) c901 c901) = (i1 x0 c901 c901)))
    have s4_21 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) x2) x0) = (i1 x2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x0) h) x0)) (s4_6 x0 x1 x2).symm) : (op (op (op (op x0 x1) x0) x2) x0) = (op (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) (i1 x2 x0 x1))) x0)).trans ((s4_5 x0 x1 (i1 x2 x0 x1)) : (op (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) (i1 x2 x0 x1))) x0) = (i1 x2 x0 x1)))
    have s4_26 : ∀ (x0 x1 x2 : M), (i1 (i1 x0 x1 x2) x1 x2) = (op x0 x1) := fun x0 x1 x2 => (((s4_21 x1 x2 (i1 x0 x1 x2)).symm : (i1 (i1 x0 x1 x2) x1 x2) = (op (op (op (op x1 x2) x1) (i1 x0 x1 x2)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (s4_6 x1 x2 x0)) : (op (op (op (op x1 x2) x1) (i1 x0 x1 x2)) x1) = (op x0 x1)))
    have s4_34 : ∀ (x0 : M), (op x0 c900) = (op x0 c901) := fun x0 => (((((s4_26 x0 c900 c900).symm : (op x0 c900) = (i1 (i1 x0 c900 c900) c900 c900)).trans ((s4_16 (i1 x0 c900 c900)) : (i1 (i1 x0 c900 c900) c900 c900) = (i1 (i1 x0 c900 c900) c901 c901))).trans ((congrArg (fun (h : M) => (i1 h c901 c901)) (s4_16 x0)) : (i1 (i1 x0 c900 c900) c901 c901) = (i1 (i1 x0 c901 c901) c901 c901))).trans ((s4_26 x0 c901 c901) : (i1 (i1 x0 c901 c901) c901 c901) = (op x0 c901)))
    have s4_38 : c900 = c901 := ((((s4_7 c900 c900 c900).symm : c900 = (i1 (op (op (op c900 c900) c900) c900) c900 c900)).trans ((congrArg (fun (h : M) => (i1 h c900 c900)) (s4_34 (op (op c900 c900) c900))) : (i1 (op (op (op c900 c900) c900) c900) c900 c900) = (i1 (op (op (op c900 c900) c900) c901) c900 c900))).trans ((s4_7 c900 c900 c901) : (i1 (op (op (op c900 c900) c900) c901) c900 c900) = c901))
    exact (s4_38 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (op (i2 x1) (i2 x1)) (i2 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op (op x0 x0) x0)) = x0 := fun x0 => j4 (i2 (op (op x0 x0) x0)) x0 (e4 (op (op x0 x0) x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) x2)) x0) = x2)
  have e7 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (i1 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e2 x0 x1 x2) : (op (op (op x0 x1) x0) (i1 x2 x0 x1)) = x2)
  have e10 : ∀ (x0 : M), (i2 (op (op x0 x0) x0)) = x0 := fun x0 => ((e5 x0) : (i2 (op (op x0 x0) x0)) = x0)
  have e11 : ∀ (x1 : M), (op (op (i2 x1) (i2 x1)) (i2 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i2 h)) (fun (h : M) => ⟨(op (op h h) h), (e10 h)⟩) (op (op (i2 x1) (i2 x1)) (i2 x1)) x1 (e10 (i2 x1))
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e12 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e15 : ∀ (x0 : M), (d1 (i2 x0)) = x0 := fun x0 => (((e12 (i2 x0)) : (d1 (i2 x0)) = (op (op (i2 x0) (i2 x0)) (i2 x0))).trans ((e11 x0) : (op (op (i2 x0) (i2 x0)) (i2 x0)) = x0))
  have e19 : ∀ (x0 x1 : M), (op (d1 x0) (i1 x1 x0 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (i1 x1 x0 x0))) (e13 x0).symm) : (op (d1 x0) (i1 x1 x0 x0)) = (op (op (op x0 x0) x0) (i1 x1 x0 x0))).trans ((e7 x0 x0 x1) : (op (op (op x0 x0) x0) (i1 x1 x0 x0)) = x1))
  have e24 : ∀ (x0 x1 : M), (op x0 (i1 x1 (i2 x0) (i2 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (i1 x1 (i2 x0) (i2 x0)))) (e15 x0).symm) : (op x0 (i1 x1 (i2 x0) (i2 x0))) = (op (d1 (i2 x0)) (i1 x1 (i2 x0) (i2 x0)))).trans ((e19 (i2 x0) x1) : (op (d1 (i2 x0)) (i1 x1 (i2 x0) (i2 x0))) = x1))
  have e28 : ∀ (x0 x2 : M), (i1 (op x0 x2) (i2 x0) (i2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(i1 h (i2 x0) (i2 x0)), (e24 x0 h)⟩) (i1 (op x0 x2) (i2 x0) (i2 x0)) x2 (e24 x0 (op x0 x2))
  obtain ⟨d2, e29⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i1 x0 (i2 x1) (i2 x1)) := ⟨fun x0 x1 => (i1 x0 (i2 x1) (i2 x1)), fun x0 x1 => rfl⟩
  have e32 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e29 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (i1 (op x0 x1) (i2 x0) (i2 x0))).trans ((e28 x0 x1) : (i1 (op x0 x1) (i2 x0) (i2 x0)) = x1))
  have e38 : ∀ (x0 : M), (d2 (d1 x0) (op x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h (op x0 x0))) (e13 x0).symm) : (d2 (d1 x0) (op x0 x0)) = (d2 (op (op x0 x0) x0) (op x0 x0))).trans ((e32 (op x0 x0) x0) : (d2 (op (op x0 x0) x0) (op x0 x0)) = x0))
  have e40 : ∀ (x0 : M), (d2 x0 (op (i2 x0) (i2 x0))) = (i2 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h (op (i2 x0) (i2 x0)))) (e15 x0).symm) : (d2 x0 (op (i2 x0) (i2 x0))) = (d2 (d1 (i2 x0)) (op (i2 x0) (i2 x0)))).trans ((e38 (i2 x0)) : (d2 (d1 (i2 x0)) (op (i2 x0) (i2 x0))) = (i2 x0)))
  obtain ⟨d3, e42⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (op (op x1 x2) x1) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x1) x0), fun x0 x1 x2 => rfl⟩
  have e43 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x2) = (d3 x2 x0 x1) := fun x0 x1 x2 => ((e42 x2 x0 x1).symm : (op (op (op x0 x1) x0) x2) = (d3 x2 x0 x1))
  have e53 : ∀ (x0 x1 : M), (op (d1 x0) x1) = (d3 x1 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e13 x0).symm) : (op (d1 x0) x1) = (op (op (op x0 x0) x0) x1)).trans ((e43 x0 x0 x1) : (op (op (op x0 x0) x0) x1) = (d3 x1 x0 x0)))
  have e414 : ∀ (x0 x1 x2 : M), (op (d3 (d3 x0 x1 x2) x1 x2) x1) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h x1)) (e43 x1 x2 (d3 x0 x1 x2)).symm) : (op (d3 (d3 x0 x1 x2) x1 x2) x1) = (op (op (op (op x1 x2) x1) (d3 x0 x1 x2)) x1)).trans ((congrArg (fun (h : M) => (op (op (op (op x1 x2) x1) h) x1)) (e43 x1 x2 x0).symm) : (op (op (op (op x1 x2) x1) (d3 x0 x1 x2)) x1) = (op (op (op (op x1 x2) x1) (op (op (op x1 x2) x1) x0)) x1))).trans ((e6 x1 x2 x0) : (op (op (op (op x1 x2) x1) (op (op (op x1 x2) x1) x0)) x1) = x0))
  have e419 : ∀ (x0 x1 x2 : M), (d2 x0 (d3 (d3 x0 x1 x2) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d3 (d3 x0 x1 x2) x1 x2))) (e414 x0 x1 x2).symm) : (d2 x0 (d3 (d3 x0 x1 x2) x1 x2)) = (d2 (op (d3 (d3 x0 x1 x2) x1 x2) x1) (d3 (d3 x0 x1 x2) x1 x2))).trans ((e32 (d3 (d3 x0 x1 x2) x1 x2) x1) : (d2 (op (d3 (d3 x0 x1 x2) x1 x2) x1) (d3 (d3 x0 x1 x2) x1 x2)) = x1))
  have e423 : ∀ (x0 x1 : M), (op (op (d1 x0) (d3 x1 x0 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e53 x0 (d3 x1 x0 x0))) : (op (op (d1 x0) (d3 x1 x0 x0)) x0) = (op (d3 (d3 x1 x0 x0) x0 x0) x0)).trans ((e414 x1 x0 x0) : (op (d3 (d3 x1 x0 x0) x0 x0) x0) = x1))
  have e482 : ∀ (x0 x2 x3 : M), (d3 (d3 x0 (d2 x0 x3) x2) (d2 x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d3 (d3 x0 h x2) h x2), (e419 x0 h x2)⟩) (d3 (d3 x0 (d2 x0 x3) x2) (d2 x0 x3) x2) x3 (e419 x0 (d2 x0 x3) x2)
  obtain ⟨d10, e483⟩ : ∃ d10 : M → M → M, ∀ (x0 x1 : M), (d10 x0 x1) = (d3 (d3 x1 x0 x0) x0 x0) := ⟨fun x0 x1 => (d3 (d3 x1 x0 x0) x0 x0), fun x0 x1 => rfl⟩
  have e486 : ∀ (x0 x1 : M), (d10 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e483 (d2 x0 x1) x0) : (d10 (d2 x0 x1) x0) = (d3 (d3 x0 (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1))).trans ((e482 x0 (d2 x0 x1) x1) : (d3 (d3 x0 (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e501 : ∀ (x0 x1 : M), (d10 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d10 h (op x1 x0))) (e32 x1 x0).symm) : (d10 x0 (op x1 x0)) = (d10 (d2 (op x1 x0) x1) (op x1 x0))).trans ((e486 (op x1 x0) x1) : (d10 (d2 (op x1 x0) x1) (op x1 x0)) = x1))
  have e503 : ∀ (x0 : M), (op (i2 x0) (i2 x0)) = (d10 (i2 x0) x0) := fun x0 => (((e486 x0 (op (i2 x0) (i2 x0))).symm : (op (i2 x0) (i2 x0)) = (d10 (d2 x0 (op (i2 x0) (i2 x0))) x0)).trans ((congrArg (fun (h : M) => (d10 h x0)) (e40 x0)) : (d10 (d2 x0 (op (i2 x0) (i2 x0))) x0) = (d10 (i2 x0) x0)))
  have e546 : ∀ (x0 : M), (d2 (d10 (i2 x0) x0) (i2 x0)) = (i2 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h (i2 x0))) (e503 x0).symm) : (d2 (d10 (i2 x0) x0) (i2 x0)) = (d2 (op (i2 x0) (i2 x0)) (i2 x0))).trans ((e32 (i2 x0) (i2 x0)) : (d2 (op (i2 x0) (i2 x0)) (i2 x0)) = (i2 x0)))
  have e574 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) (i2 x0)) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (op (op x0 (op h x1)) (i2 x0))) (e15 x0).symm) : (op (op x0 (op x0 x1)) (i2 x0)) = (op (op x0 (op (d1 (i2 x0)) x1)) (i2 x0))).trans ((congrArg (fun (h : M) => (op (op x0 h) (i2 x0))) (e53 (i2 x0) x1)) : (op (op x0 (op (d1 (i2 x0)) x1)) (i2 x0)) = (op (op x0 (d3 x1 (i2 x0) (i2 x0))) (i2 x0)))).trans ((congrArg (fun (h : M) => (op (op h (d3 x1 (i2 x0) (i2 x0))) (i2 x0))) (e15 x0).symm) : (op (op x0 (d3 x1 (i2 x0) (i2 x0))) (i2 x0)) = (op (op (d1 (i2 x0)) (d3 x1 (i2 x0) (i2 x0))) (i2 x0)))).trans ((e423 (i2 x0) x1) : (op (op (d1 (i2 x0)) (d3 x1 (i2 x0) (i2 x0))) (i2 x0)) = x1))
  have e589 : ∀ (x0 x1 : M), (d2 x0 (op x1 (op x1 x0))) = (i2 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 (op x1 x0)))) (e574 x1 x0).symm) : (d2 x0 (op x1 (op x1 x0))) = (d2 (op (op x1 (op x1 x0)) (i2 x1)) (op x1 (op x1 x0)))).trans ((e32 (op x1 (op x1 x0)) (i2 x1)) : (d2 (op (op x1 (op x1 x0)) (i2 x1)) (op x1 (op x1 x0))) = (i2 x1)))
  have e711 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0)) = x0 := fun x0 x1 => (((((e589 x0 (op (op x0 x1) x0)).symm : (i2 (op (op x0 x1) x0)) = (d2 x0 (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) x0)))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e43 x0 x1 (op (op (op x0 x1) x0) x0))) : (d2 x0 (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) x0))) = (d2 x0 (d3 (op (op (op x0 x1) x0) x0) x0 x1)))).trans ((congrArg (fun (h : M) => (d2 x0 (d3 h x0 x1))) (e43 x0 x1 x0)) : (d2 x0 (d3 (op (op (op x0 x1) x0) x0) x0 x1)) = (d2 x0 (d3 (d3 x0 x0 x1) x0 x1)))).trans ((e419 x0 x0 x1) : (d2 x0 (d3 (d3 x0 x0 x1) x0 x1)) = x0))
  have e754 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((((e32 x1 x0).symm : x0 = (d2 (op x1 x0) x1)).trans ((congrArg (fun (h : M) => (d2 (op x1 x0) h)) (e711 x1 x0).symm) : (d2 (op x1 x0) x1) = (d2 (op x1 x0) (i2 (op (op x1 x0) x1))))).trans ((congrArg (fun (h : M) => (d2 h (i2 (op (op x1 x0) x1)))) (e501 x1 (op x1 x0)).symm) : (d2 (op x1 x0) (i2 (op (op x1 x0) x1))) = (d2 (d10 x1 (op (op x1 x0) x1)) (i2 (op (op x1 x0) x1))))).trans ((congrArg (fun (h : M) => (d2 (d10 h (op (op x1 x0) x1)) (i2 (op (op x1 x0) x1)))) (e711 x1 x0).symm) : (d2 (d10 x1 (op (op x1 x0) x1)) (i2 (op (op x1 x0) x1))) = (d2 (d10 (i2 (op (op x1 x0) x1)) (op (op x1 x0) x1)) (i2 (op (op x1 x0) x1))))).trans ((e546 (op (op x1 x0) x1)) : (d2 (d10 (i2 (op (op x1 x0) x1)) (op (op x1 x0) x1)) (i2 (op (op x1 x0) x1))) = (i2 (op (op x1 x0) x1)))).trans ((e711 x1 x0) : (i2 (op (op x1 x0) x1)) = x1))
  intro ua ub
  exact (e754 ua ua).symm.trans (e754 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) x1) (op (op (op x1 x2) x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

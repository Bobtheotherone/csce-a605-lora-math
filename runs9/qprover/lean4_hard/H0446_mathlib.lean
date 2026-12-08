import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x1) (op x2 x3)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x1) (op x2 x3)) (op x1 x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op c910 c910) (op c900 c900)) (op c910 c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c910) (op c900 c900)) h) c910)) s2_4) : (op (op (op (op c910 c910) (op c900 c900)) (op c910 c900)) c910) = (op (op (op (op c910 c910) (op c900 c900)) (op c910 c901)) c910))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op (op c910 c910) (op c900 c900)) (op c910 c901)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c900) (op c910 c911)) = (op (op c901 c901) (op c910 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_9 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) h) (op x0 x2)) x0)) (s4_6 x0 x1).symm) : (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = (op (op (op (op x0 x0) (op x0 (i1 x1 x0))) (op x0 x2)) x0)).trans ((s4_5 x0 x0 (i1 x1 x0) x2) : (op (op (op (op x0 x0) (op x0 (i1 x1 x0))) (op x0 x2)) x0) = x2))
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (s4_6 (op x1 x1) x0).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (op x1 x2)) x1)).trans ((s4_9 x1 (i1 x0 (op x1 x1)) x2) : (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (op x1 x2)) x1) = x2))
    have s4_18 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s4_12 x0 (op x1 x2) x0).symm) : (op x0 x1) = (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1)).trans ((s4_12 (op x0 (op (op x1 x2) x0)) x1 x2) : (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1) = x2))
    exact (((s4_18 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_18 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) (i2 x3 x1 x2)) (op x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) (op x1 x2))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) (op x1 x2))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x0) (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x0 x0) (op x1 x2)) x1 x2) x0 (e4 x1 x2 (op (op x0 x0) (op x1 x2)))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c910) (op c900 c911)) = (op (op c910 c910) (op c901 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) = x3)
    have s6_8 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s6_15 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) h) (op x0 x2)) x0)) (s6_8 x0 x1).symm) : (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = (op (op (op (op x0 x0) (op x0 (i1 x1 x0))) (op x0 x2)) x0)).trans ((s6_7 x0 x0 (i1 x1 x0) x2) : (op (op (op (op x0 x0) (op x0 (i1 x1 x0))) (op x0 x2)) x0) = x2))
    have s6_19 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (s6_8 (op x1 x1) x0).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (op x1 x2)) x1)).trans ((s6_15 x1 (i1 x0 (op x1 x1)) x2) : (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (op x1 x2)) x1) = x2))
    have s6_29 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s6_19 x0 (op x1 x2) x0).symm) : (op x0 x1) = (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1)).trans ((s6_19 (op x0 (op (op x1 x2) x0)) x1 x2) : (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1) = x2))
    exact (((s6_29 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_29 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x1) (op (i3 x3 x1 x2) x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x1) (op x0 x2))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x1) (op x0 x2))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) = x3)
  have e9 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e12 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x0) (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => ((e5 x0 x1 x2) : (i2 (op (op x0 x0) (op x1 x2)) x1 x2) = x0)
  have e13 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (i3 x1 x0 x2) x2)) = x1 := fun x0 x1 x2 => ((e6 x0 x2 x1) : (op (op x0 x0) (op (i3 x1 x0 x2) x2)) = x1)
  have e17 : ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) (i2 x3 x1 x2)) (op x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i2 h x1 x2)) (fun (h : M) => ⟨(op (op h h) (op x1 x2)), (e12 h x1 x2)⟩) (op (op (i2 x3 x1 x2) (i2 x3 x1 x2)) (op x1 x2)) x3 (e12 (i2 x3 x1 x2) x1 x2)
  obtain ⟨d1, e18⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x0) (op x1 x2)) := ⟨fun x0 x1 x2 => (op (op x0 x0) (op x1 x2)), fun x0 x1 x2 => rfl⟩
  have e19 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e18 x0 x1 x2).symm : (op (op x0 x0) (op x1 x2)) = (d1 x0 x1 x2))
  have e21 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e18 (i2 x0 x1 x2) x1 x2) : (d1 (i2 x0 x1 x2) x1 x2) = (op (op (i2 x0 x1 x2) (i2 x0 x1 x2)) (op x1 x2))).trans ((e17 x1 x2 x0) : (op (op (i2 x0 x1 x2) (i2 x0 x1 x2)) (op x1 x2)) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x0) x1) x2 (i1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op (op x0 x0) h) x2 (i1 x1 x2))) (e9 x2 x1).symm) : (i2 (op (op x0 x0) x1) x2 (i1 x1 x2)) = (i2 (op (op x0 x0) (op x2 (i1 x1 x2))) x2 (i1 x1 x2))).trans ((e12 x0 x2 (i1 x1 x2)) : (i2 (op (op x0 x0) (op x2 (i1 x1 x2))) x2 (i1 x1 x2)) = x0))
  have e27 : ∀ (x0 x1 x2 : M), (op (op x0 x0) x1) = (d1 x0 x2 (i1 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e9 x2 x1).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (op x2 (i1 x1 x2)))).trans ((e19 x0 x2 (i1 x1 x2)) : (op (op x0 x0) (op x2 (i1 x1 x2))) = (d1 x0 x2 (i1 x1 x2))))
  have e28 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) (op x0 x0)) = (op x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x0 x0))) (e19 x0 x1 x2).symm) : (i1 (d1 x0 x1 x2) (op x0 x0)) = (i1 (op (op x0 x0) (op x1 x2)) (op x0 x0))).trans ((e10 (op x0 x0) (op x1 x2)) : (i1 (op (op x0 x0) (op x1 x2)) (op x0 x0)) = (op x1 x2)))
  have e31 : ∀ (x0 x1 x2 : M), (d1 x0 (i3 x1 x0 x2) x2) = x1 := fun x0 x1 x2 => (((e19 x0 (i3 x1 x0 x2) x2).symm : (d1 x0 (i3 x1 x0 x2) x2) = (op (op x0 x0) (op (i3 x1 x0 x2) x2))).trans ((e13 x0 x1 x2) : (op (op x0 x0) (op (i3 x1 x0 x2) x2)) = x1))
  have e32 : ∀ (x0 x2 x3 : M), (i3 (d1 x0 x3 x2) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 x0 h x2)) (fun (h : M) => ⟨(i3 h x0 x2), (e31 x0 h x2)⟩) (i3 (d1 x0 x3 x2) x0 x2) x3 (e31 x0 (d1 x0 x3 x2) x2)
  have e33 : ∀ (x0 x1 x2 : M), (i3 (d1 x0 x1 x2) x0 x2) = x1 := fun x0 x1 x2 => ((e32 x0 x2 x1) : (i3 (d1 x0 x1 x2) x0 x2) = x1)
  have e36 : ∀ (x0 x1 x2 : M), (i3 x0 (i2 x0 x1 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (i2 x0 x1 x2) x2)) (e21 x0 x1 x2).symm) : (i3 x0 (i2 x0 x1 x2) x2) = (i3 (d1 (i2 x0 x1 x2) x1 x2) (i2 x0 x1 x2) x2)).trans ((e33 (i2 x0 x1 x2) x1 x2) : (i3 (d1 (i2 x0 x1 x2) x1 x2) (i2 x0 x1 x2) x2) = x1))
  have e44 : ∀ (x0 x1 x2 x3 : M), (i2 (d1 x0 x1 x2) x3 (i1 (op x1 x2) x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i2 h x3 (i1 (op x1 x2) x3))) (e19 x0 x1 x2).symm) : (i2 (d1 x0 x1 x2) x3 (i1 (op x1 x2) x3)) = (i2 (op (op x0 x0) (op x1 x2)) x3 (i1 (op x1 x2) x3))).trans ((e24 x0 (op x1 x2) x3) : (i2 (op (op x0 x0) (op x1 x2)) x3 (i1 (op x1 x2) x3)) = x0))
  have e46 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x0) x1) x0 (i1 x1 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op (op x0 x0) x1) h (i1 x1 x2))) (e24 x0 x1 x2).symm) : (i3 (op (op x0 x0) x1) x0 (i1 x1 x2)) = (i3 (op (op x0 x0) x1) (i2 (op (op x0 x0) x1) x2 (i1 x1 x2)) (i1 x1 x2))).trans ((e36 (op (op x0 x0) x1) x2 (i1 x1 x2)) : (i3 (op (op x0 x0) x1) (i2 (op (op x0 x0) x1) x2 (i1 x1 x2)) (i1 x1 x2)) = x2))
  have e53 : ∀ (x0 x1 x2 x3 : M), (i2 (d1 x0 x1 (i1 x2 x1)) x3 (i1 x2 x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i2 h x3 (i1 x2 x3))) (e27 x0 x2 x1).symm) : (i2 (d1 x0 x1 (i1 x2 x1)) x3 (i1 x2 x3)) = (i2 (op (op x0 x0) x2) x3 (i1 x2 x3))).trans ((e24 x0 x2 x3) : (i2 (op (op x0 x0) x2) x3 (i1 x2 x3)) = x0))
  have e58 : ∀ (x0 x1 x2 : M), (i1 x0 (op x1 x1)) = (op (i3 x0 x1 x2) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x1 x1))) (e31 x1 x0 x2).symm) : (i1 x0 (op x1 x1)) = (i1 (d1 x1 (i3 x0 x1 x2) x2) (op x1 x1))).trans ((e28 x1 (i3 x0 x1 x2) x2) : (i1 (d1 x1 (i3 x0 x1 x2) x2) (op x1 x1)) = (op (i3 x0 x1 x2) x2)))
  have e74 : ∀ (x0 x1 x3 : M), (i1 x1 (i3 (op (op x0 x0) x1) x0 x3)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i3 (op (op x0 x0) x1) x0 h)) (fun (h : M) => ⟨(i1 x1 h), (e46 x0 x1 h)⟩) (i1 x1 (i3 (op (op x0 x0) x1) x0 x3)) x3 (e46 x0 x1 (i3 (op (op x0 x0) x1) x0 x3))
  have e75 : ∀ (x0 x1 x2 : M), (i1 x0 (i3 (op (op x1 x1) x0) x1 x2)) = x2 := fun x0 x1 x2 => ((e74 x1 x0 x2) : (i1 x0 (i3 (op (op x1 x1) x0) x1 x2)) = x2)
  have e87 : ∀ (x0 x1 x2 : M), (op (i3 (op (op x0 x0) x1) x0 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i3 (op (op x0 x0) x1) x0 x2) h)) (e75 x1 x0 x2).symm) : (op (i3 (op (op x0 x0) x1) x0 x2) x2) = (op (i3 (op (op x0 x0) x1) x0 x2) (i1 x1 (i3 (op (op x0 x0) x1) x0 x2)))).trans ((e9 (i3 (op (op x0 x0) x1) x0 x2) x1) : (op (i3 (op (op x0 x0) x1) x0 x2) (i1 x1 (i3 (op (op x0 x0) x1) x0 x2))) = x1))
  have e161 : ∀ (x0 x2 x3 : M), (i3 (op (op x0 x0) (op x3 x2)) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(i3 (op (op x0 x0) h) x0 x2), (e87 x0 h x2)⟩) (i3 (op (op x0 x0) (op x3 x2)) x0 x2) x3 (e87 x0 (op x3 x2) x2)
  obtain ⟨d4, e162⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (i3 (op (op x0 x0) x0) x0 x1) := ⟨fun x0 x1 => (i3 (op (op x0 x0) x0) x0 x1), fun x0 x1 => rfl⟩
  have e165 : ∀ (x0 x1 : M), (d4 (op x0 x1) x1) = x0 := fun x0 x1 => (((e162 (op x0 x1) x1) : (d4 (op x0 x1) x1) = (i3 (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) (op x0 x1) x1)).trans ((e161 (op x0 x1) x1 x0) : (i3 (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) (op x0 x1) x1) = x0))
  have e643 : ∀ (x1 x2 x3 x4 : M), (d1 (i2 x4 x3 (i1 x2 x3)) x1 (i1 x2 x1)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (i2 h x3 (i1 x2 x3))) (fun (h : M) => ⟨(d1 h x1 (i1 x2 x1)), (e53 h x1 x2 x3)⟩) (d1 (i2 x4 x3 (i1 x2 x3)) x1 (i1 x2 x1)) x4 (e53 (i2 x4 x3 (i1 x2 x3)) x1 x2 x3)
  obtain ⟨d5, e644⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 x0 x0 (i1 x1 x0)) := ⟨fun x0 x1 => (d1 x0 x0 (i1 x1 x0)), fun x0 x1 => rfl⟩
  have e645 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d5 x0 x1) := fun x0 x1 => (((e27 x0 x1 x0) : (op (op x0 x0) x1) = (d1 x0 x0 (i1 x1 x0))).trans ((e644 x0 x1).symm : (d1 x0 x0 (i1 x1 x0)) = (d5 x0 x1)))
  have e646 : ∀ (x0 x1 x2 : M), (i2 (d5 x0 x1) x2 (i1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x2 (i1 x1 x2))) (e644 x0 x1)) : (i2 (d5 x0 x1) x2 (i1 x1 x2)) = (i2 (d1 x0 x0 (i1 x1 x0)) x2 (i1 x1 x2))).trans ((e53 x0 x0 x1 x2) : (i2 (d1 x0 x0 (i1 x1 x0)) x2 (i1 x1 x2)) = x0))
  have e647 : ∀ (x0 x1 x2 : M), (d5 (i2 x0 x1 (i1 x2 x1)) x2) = x0 := fun x0 x1 x2 => (((e644 (i2 x0 x1 (i1 x2 x1)) x2) : (d5 (i2 x0 x1 (i1 x2 x1)) x2) = (d1 (i2 x0 x1 (i1 x2 x1)) (i2 x0 x1 (i1 x2 x1)) (i1 x2 (i2 x0 x1 (i1 x2 x1))))).trans ((e643 (i2 x0 x1 (i1 x2 x1)) x2 x1 x0) : (d1 (i2 x0 x1 (i1 x2 x1)) (i2 x0 x1 (i1 x2 x1)) (i1 x2 (i2 x0 x1 (i1 x2 x1)))) = x0))
  have e660 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i1 x2 x1)) = (d5 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 (i1 x2 x1))) (e646 x0 x2 x1).symm) : (d1 x0 x1 (i1 x2 x1)) = (d1 (i2 (d5 x0 x2) x1 (i1 x2 x1)) x1 (i1 x2 x1))).trans ((e21 (d5 x0 x2) x1 (i1 x2 x1)) : (d1 (i2 (d5 x0 x2) x1 (i1 x2 x1)) x1 (i1 x2 x1)) = (d5 x0 x2)))
  have e673 : ∀ (x1 x2 x3 : M), (i2 (d5 x3 x2) x1 (i1 x2 x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d5 h x2)) (fun (h : M) => ⟨(i2 h x1 (i1 x2 x1)), (e647 h x1 x2)⟩) (i2 (d5 x3 x2) x1 (i1 x2 x1)) x3 (e647 (d5 x3 x2) x1 x2)
  obtain ⟨d6, e674⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (i2 x0 x0 (i1 x1 x0)) := ⟨fun x0 x1 => (i2 x0 x0 (i1 x1 x0)), fun x0 x1 => rfl⟩
  have e676 : ∀ (x0 x1 : M), (d5 (d6 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e674 x0 x1)) : (d5 (d6 x0 x1) x1) = (d5 (i2 x0 x0 (i1 x1 x0)) x1)).trans ((e647 x0 x0 x1) : (d5 (i2 x0 x0 (i1 x1 x0)) x1) = x0))
  have e677 : ∀ (x0 x1 : M), (d6 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((e674 (d5 x0 x1) x1) : (d6 (d5 x0 x1) x1) = (i2 (d5 x0 x1) (d5 x0 x1) (i1 x1 (d5 x0 x1)))).trans ((e673 (d5 x0 x1) x1 x0) : (i2 (d5 x0 x1) (d5 x0 x1) (i1 x1 (d5 x0 x1))) = x0))
  have e689 : ∀ (x0 x1 x2 : M), (d5 x0 (op x1 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h (op x1 x2))) (e44 x0 x1 x2 x0).symm) : (d5 x0 (op x1 x2)) = (d5 (i2 (d1 x0 x1 x2) x0 (i1 (op x1 x2) x0)) (op x1 x2))).trans ((e647 (d1 x0 x1 x2) x0 (op x1 x2)) : (d5 (i2 (d1 x0 x1 x2) x0 (i1 (op x1 x2) x0)) (op x1 x2)) = (d1 x0 x1 x2)))
  have e693 : ∀ (x0 x1 : M), (d5 x0 (i1 x1 (op x0 x0))) = x1 := fun x0 x1 => (((e645 x0 (i1 x1 (op x0 x0))).symm : (d5 x0 (i1 x1 (op x0 x0))) = (op (op x0 x0) (i1 x1 (op x0 x0)))).trans ((e9 (op x0 x0) x1) : (op (op x0 x0) (i1 x1 (op x0 x0))) = x1))
  have e698 : ∀ (x0 x1 : M), (op x0 x0) = (d4 (d5 x0 x1) x1) := fun x0 x1 => (((e165 (op x0 x0) x1).symm : (op x0 x0) = (d4 (op (op x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d4 h x1)) (e645 x0 x1)) : (d4 (op (op x0 x0) x1) x1) = (d4 (d5 x0 x1) x1)))
  have e745 : ∀ (x0 x1 : M), (d6 x0 (i1 x0 (op x1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h (i1 x0 (op x1 x1)))) (e693 x1 x0).symm) : (d6 x0 (i1 x0 (op x1 x1))) = (d6 (d5 x1 (i1 x0 (op x1 x1))) (i1 x0 (op x1 x1)))).trans ((e677 x1 (i1 x0 (op x1 x1))) : (d6 (d5 x1 (i1 x0 (op x1 x1))) (i1 x0 (op x1 x1))) = x1))
  have e782 : ∀ (x0 x1 x2 : M), (op (d4 (d5 x0 x1) x1) x2) = (d5 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e698 x0 x1).symm) : (op (d4 (d5 x0 x1) x1) x2) = (op (op x0 x0) x2)).trans ((e645 x0 x2) : (op (op x0 x0) x2) = (d5 x0 x2)))
  have e789 : ∀ (x0 x1 x2 : M), (d6 x0 (op (i3 x0 x1 x2) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d6 x0 h)) (e58 x0 x1 x2).symm) : (d6 x0 (op (i3 x0 x1 x2) x2)) = (d6 x0 (i1 x0 (op x1 x1)))).trans ((e745 x0 x1) : (d6 x0 (i1 x0 (op x1 x1))) = x1))
  have e802 : ∀ (x0 x1 x2 : M), (d6 x0 (i1 x0 (d4 (d5 x1 x2) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d6 x0 (i1 x0 h))) (e698 x1 x2).symm) : (d6 x0 (i1 x0 (d4 (d5 x1 x2) x2))) = (d6 x0 (i1 x0 (op x1 x1)))).trans ((e745 x0 x1) : (d6 x0 (i1 x0 (op x1 x1))) = x1))
  obtain ⟨d7, e962⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (op (i3 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (i3 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e964 : ∀ (x0 x1 : M), (d6 x0 (d7 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 x0 h)) (e962 x1 x0)) : (d6 x0 (d7 x1 x0)) = (d6 x0 (op (i3 x0 x1 x1) x1))).trans ((e789 x0 x1 x1) : (d6 x0 (op (i3 x0 x1 x1) x1)) = x1))
  have e971 : ∀ (x0 x1 : M), (d5 x0 (d7 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (d7 x0 x1))) (e964 x1 x0).symm) : (d5 x0 (d7 x0 x1)) = (d5 (d6 x1 (d7 x0 x1)) (d7 x0 x1))).trans ((e676 x1 (d7 x0 x1)) : (d5 (d6 x1 (d7 x0 x1)) (d7 x0 x1)) = x1))
  have e1146 : ∀ (x0 x2 x3 : M), (d4 (d5 (d6 x0 (i1 x0 x3)) x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d6 x0 (i1 x0 h))) (fun (h : M) => ⟨(d4 (d5 h x2) x2), (e802 x0 h x2)⟩) (d4 (d5 (d6 x0 (i1 x0 x3)) x2) x2) x3 (e802 x0 (d6 x0 (i1 x0 x3)) x2)
  obtain ⟨d8, e1147⟩ : ∃ d8 : M → M, ∀ (x0 : M), (d8 x0) = (d4 (d5 x0 x0) x0) := ⟨fun x0 => (d4 (d5 x0 x0) x0), fun x0 => rfl⟩
  have e1148 : ∀ (x0 : M), (op x0 x0) = (d8 x0) := fun x0 => (((e698 x0 x0) : (op x0 x0) = (d4 (d5 x0 x0) x0)).trans ((e1147 x0).symm : (d4 (d5 x0 x0) x0) = (d8 x0)))
  have e1149 : ∀ (x0 x1 : M), (d6 x0 (i1 x0 (d8 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 x0 (i1 x0 h))) (e1147 x1)) : (d6 x0 (i1 x0 (d8 x1))) = (d6 x0 (i1 x0 (d4 (d5 x1 x1) x1)))).trans ((e802 x0 x1 x1) : (d6 x0 (i1 x0 (d4 (d5 x1 x1) x1))) = x1))
  have e1150 : ∀ (x0 x1 : M), (d8 (d6 x0 (i1 x0 x1))) = x1 := fun x0 x1 => (((e1147 (d6 x0 (i1 x0 x1))) : (d8 (d6 x0 (i1 x0 x1))) = (d4 (d5 (d6 x0 (i1 x0 x1)) (d6 x0 (i1 x0 x1))) (d6 x0 (i1 x0 x1)))).trans ((e1146 x0 (d6 x0 (i1 x0 x1)) x1) : (d4 (d5 (d6 x0 (i1 x0 x1)) (d6 x0 (i1 x0 x1))) (d6 x0 (i1 x0 x1))) = x1))
  have e1159 : ∀ (x0 : M), (i1 (d8 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e1148 x0).symm) : (i1 (d8 x0) x0) = (i1 (op x0 x0) x0)).trans ((e10 x0 x0) : (i1 (op x0 x0) x0) = x0))
  have e1160 : ∀ (x0 : M), (d4 (d8 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h x0)) (e1148 x0).symm) : (d4 (d8 x0) x0) = (d4 (op x0 x0) x0)).trans ((e165 x0 x0) : (d4 (op x0 x0) x0) = x0))
  have e1169 : ∀ (x0 x1 : M), (d6 (op (d8 x0) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 (op (d8 x0) x1) h)) (e10 (d8 x0) x1).symm) : (d6 (op (d8 x0) x1) x1) = (d6 (op (d8 x0) x1) (i1 (op (d8 x0) x1) (d8 x0)))).trans ((e1149 (op (d8 x0) x1) x0) : (d6 (op (d8 x0) x1) (i1 (op (d8 x0) x1) (d8 x0))) = x0))
  have e1178 : ∀ (x0 x2 : M), (d6 x0 (i1 x0 (d8 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d8 h)) (fun (h : M) => ⟨(d6 x0 (i1 x0 h)), (e1150 x0 h)⟩) (d6 x0 (i1 x0 (d8 x2))) x2 (e1150 x0 (d8 x2))
  obtain ⟨d9, e1179⟩ : ∃ d9 : M → M, ∀ (x0 : M), (d9 x0) = (d6 x0 (i1 x0 x0)) := ⟨fun x0 => (d6 x0 (i1 x0 x0)), fun x0 => rfl⟩
  have e1182 : ∀ (x0 : M), (d9 (d8 x0)) = x0 := fun x0 => (((e1179 (d8 x0)) : (d9 (d8 x0)) = (d6 (d8 x0) (i1 (d8 x0) (d8 x0)))).trans ((e1178 (d8 x0) x0) : (d6 (d8 x0) (i1 (d8 x0) (d8 x0))) = x0))
  have e1208 : ∀ (x0 : M), (d8 (d6 (d8 x0) x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d8 (d6 (d8 x0) h))) (e1159 x0).symm) : (d8 (d6 (d8 x0) x0)) = (d8 (d6 (d8 x0) (i1 (d8 x0) x0)))).trans ((e1150 (d8 x0) x0) : (d8 (d6 (d8 x0) (i1 (d8 x0) x0))) = x0))
  have e1240 : ∀ (x0 : M), (d6 (d8 x0) x0) = (d9 x0) := fun x0 => (((e1182 (d6 (d8 x0) x0)).symm : (d6 (d8 x0) x0) = (d9 (d8 (d6 (d8 x0) x0)))).trans ((congrArg (fun (h : M) => (d9 h)) (e1208 x0)) : (d9 (d8 (d6 (d8 x0) x0))) = (d9 x0)))
  have e1249 : ∀ (x0 : M), (d5 (d9 x0) x0) = (d8 x0) := fun x0 => (((congrArg (fun (h : M) => (d5 h x0)) (e1240 x0).symm) : (d5 (d9 x0) x0) = (d5 (d6 (d8 x0) x0) x0)).trans ((e676 (d8 x0) x0) : (d5 (d6 (d8 x0) x0) x0) = (d8 x0)))
  have e1256 : ∀ (x0 x1 : M), (d1 (d9 (op x0 x1)) x0 x1) = (d8 (op x0 x1)) := fun x0 x1 => (((e689 (d9 (op x0 x1)) x0 x1).symm : (d1 (d9 (op x0 x1)) x0 x1) = (d5 (d9 (op x0 x1)) (op x0 x1))).trans ((e1249 (op x0 x1)) : (d5 (d9 (op x0 x1)) (op x0 x1)) = (d8 (op x0 x1))))
  have e1257 : ∀ (x0 x1 : M), (d5 (d9 x0) x1) = (op x0 x1) := fun x0 x1 => ((((e782 (d9 x0) x0 x1).symm : (d5 (d9 x0) x1) = (op (d4 (d5 (d9 x0) x0) x0) x1)).trans ((congrArg (fun (h : M) => (op (d4 h x0) x1)) (e1249 x0)) : (op (d4 (d5 (d9 x0) x0) x0) x1) = (op (d4 (d8 x0) x0) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e1160 x0)) : (op (d4 (d8 x0) x0) x1) = (op x0 x1)))
  have e1267 : ∀ (x0 x1 : M), (op (d8 x0) x1) = (d5 x0 x1) := fun x0 x1 => (((e676 (op (d8 x0) x1) x1).symm : (op (d8 x0) x1) = (d5 (d6 (op (d8 x0) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d5 h x1)) (e1169 x0 x1)) : (d5 (d6 (op (d8 x0) x1) x1) x1) = (d5 x0 x1)))
  have e1321 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d1 (d9 x0) x1 x2) := fun x0 x1 x2 => (((e1257 x0 (op x1 x2)).symm : (op x0 (op x1 x2)) = (d5 (d9 x0) (op x1 x2))).trans ((e689 (d9 x0) x1 x2) : (d5 (d9 x0) (op x1 x2)) = (d1 (d9 x0) x1 x2)))
  have e3123 : ∀ (x0 x1 x2 x3 : M), (op (d1 (d9 (d1 x0 x1 x2)) x0 x3) x0) = x3 := fun x0 x1 x2 x3 => ((((((congrArg (fun (h : M) => (op h x0)) (e1321 (d1 x0 x1 x2) x0 x3).symm) : (op (d1 (d9 (d1 x0 x1 x2)) x0 x3) x0) = (op (op (d1 x0 x1 x2) (op x0 x3)) x0)).trans ((congrArg (fun (h : M) => (op (op h (op x0 x3)) x0)) (e689 x0 x1 x2).symm) : (op (op (d1 x0 x1 x2) (op x0 x3)) x0) = (op (op (d5 x0 (op x1 x2)) (op x0 x3)) x0))).trans ((congrArg (fun (h : M) => (op (op h (op x0 x3)) x0)) (e1267 x0 (op x1 x2)).symm) : (op (op (d5 x0 (op x1 x2)) (op x0 x3)) x0) = (op (op (op (d8 x0) (op x1 x2)) (op x0 x3)) x0))).trans ((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) (op x0 x3)) x0)) (e1148 x0).symm) : (op (op (op (d8 x0) (op x1 x2)) (op x0 x3)) x0) = (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0))).trans ((e8 x0 x1 x2 x3) : (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) = x3))
  have e3129 : ∀ (x0 x1 x2 : M), (op (d1 (d9 (d5 x0 x1)) x0 x2) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 (d9 h) x0 x2) x0)) (e660 x0 x0 x1).symm) : (op (d1 (d9 (d5 x0 x1)) x0 x2) x0) = (op (d1 (d9 (d1 x0 x0 (i1 x1 x0))) x0 x2) x0)).trans ((e3123 x0 x0 (i1 x1 x0) x2) : (op (d1 (d9 (d1 x0 x0 (i1 x1 x0))) x0 x2) x0) = x2))
  have e3201 : ∀ (x0 x1 x2 : M), (op (d1 (d9 x0) x1 x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 (d9 h) x1 x2) x1)) (e971 x1 x0).symm) : (op (d1 (d9 x0) x1 x2) x1) = (op (d1 (d9 (d5 x1 (d7 x1 x0))) x1 x2) x1)).trans ((e3129 x1 (d7 x1 x0) x2) : (op (d1 (d9 (d5 x1 (d7 x1 x0))) x1 x2) x1) = x2))
  have e3250 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 h x1 x2) x1)) (e1182 x0).symm) : (op (d1 x0 x1 x2) x1) = (op (d1 (d9 (d8 x0)) x1 x2) x1)).trans ((e3201 (d8 x0) x1 x2) : (op (d1 (d9 (d8 x0)) x1 x2) x1) = x2))
  have e3259 : ∀ (x0 x1 : M), (d5 (op x0 x1) x0) = x1 := fun x0 x1 => ((((e1267 (op x0 x1) x0).symm : (d5 (op x0 x1) x0) = (op (d8 (op x0 x1)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e1256 x0 x1).symm) : (op (d8 (op x0 x1)) x0) = (op (d1 (d9 (op x0 x1)) x0 x1) x0))).trans ((e3201 (op x0 x1) x0 x1) : (op (d1 (d9 (op x0 x1)) x0 x1) x0) = x1))
  have e3319 : ∀ (x0 x1 : M), (op x0 x1) = (d6 x1 x0) := fun x0 x1 => (((e677 (op x0 x1) x0).symm : (op x0 x1) = (d6 (d5 (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d6 h x0)) (e3259 x0 x1)) : (d6 (d5 (op x0 x1) x0) x0) = (d6 x1 x0)))
  have e3682 : ∀ (x0 x1 x2 : M), (d6 x0 (d1 x1 x0 x2)) = x2 := fun x0 x1 x2 => (((e3319 (d1 x1 x0 x2) x0).symm : (d6 x0 (d1 x1 x0 x2)) = (op (d1 x1 x0 x2) x0)).trans ((e3250 x1 x0 x2) : (op (d1 x1 x0 x2) x0) = x2))
  have e3685 : ∀ (x0 x1 x2 : M), (d6 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d6 x0 h)) (e21 x1 x0 x2).symm) : (d6 x0 x1) = (d6 x0 (d1 (i2 x1 x0 x2) x0 x2))).trans ((e3682 x0 (i2 x1 x0 x2) x2) : (d6 x0 (d1 (i2 x1 x0 x2) x0 x2)) = x2))
  intro ua ub
  exact (e3685 ua ua ua).symm.trans (e3685 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x1) (op x2 x3)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

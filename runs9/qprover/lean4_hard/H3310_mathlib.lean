import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op (op x1 x3) (op x0 x0))) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op (op x1 x3) (op x0 x0))) x1) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op (op x0 x2) (op x3 x3))) x0) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 x1) (op (op x0 x2) (op x3 x3))) x0) x0) x0) = x3)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_7 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op (op (op c900 c900) (op (op c900 c900) (op c900 c900))) c900) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c900 c900) (op (op c900 c900) h)) c900) c900) c900)) s2_4) : (op (op (op (op (op c900 c900) (op (op c900 c900) (op c900 c900))) c900) c900) c900) = (op (op (op (op (op c900 c900) (op (op c900 c900) (op c901 c901))) c900) c900) c900))).trans ((s2_3 c900 c900 c900 c901) : (op (op (op (op (op c900 c900) (op (op c900 c900) (op c901 c901))) c900) c900) c900) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op (op x0 x2) (op x3 x3))) x0) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 x1) (op (op x0 x2) (op x3 x3))) x0) x0) x0) = x3)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s4_11 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op (op x0 x2) x3)) x0) x0) x0) = (i1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) (op (op x0 x2) h)) x0) x0) x0)) (s4_6 x3).symm) : (op (op (op (op (op x0 x1) (op (op x0 x2) x3)) x0) x0) x0) = (op (op (op (op (op x0 x1) (op (op x0 x2) (op (i1 x3) (i1 x3)))) x0) x0) x0)).trans ((s4_5 x0 x1 x2 (i1 x3)) : (op (op (op (op (op x0 x1) (op (op x0 x2) (op (i1 x3) (i1 x3)))) x0) x0) x0) = (i1 x3)))
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op (op (i1 x0) x1) x2)) (i1 x0)) (i1 x0)) (i1 x0)) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h (op (op (i1 x0) x1) x2)) (i1 x0)) (i1 x0)) (i1 x0))) (s4_6 x0).symm) : (op (op (op (op x0 (op (op (i1 x0) x1) x2)) (i1 x0)) (i1 x0)) (i1 x0)) = (op (op (op (op (op (i1 x0) (i1 x0)) (op (op (i1 x0) x1) x2)) (i1 x0)) (i1 x0)) (i1 x0))).trans ((s4_11 (i1 x0) (i1 x0) x1 x2) : (op (op (op (op (op (i1 x0) (i1 x0)) (op (op (i1 x0) x1) x2)) (i1 x0)) (i1 x0)) (i1 x0)) = (i1 x2)))
    have s4_14 : ∀ (x0 x1 : M), (op (op (op (op x0 (op x0 x1)) (i1 x0)) (i1 x0)) (i1 x0)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op h x1)) (i1 x0)) (i1 x0)) (i1 x0))) (s4_6 x0).symm) : (op (op (op (op x0 (op x0 x1)) (i1 x0)) (i1 x0)) (i1 x0)) = (op (op (op (op x0 (op (op (i1 x0) (i1 x0)) x1)) (i1 x0)) (i1 x0)) (i1 x0))).trans ((s4_12 x0 (i1 x0) x1) : (op (op (op (op x0 (op (op (i1 x0) (i1 x0)) x1)) (i1 x0)) (i1 x0)) (i1 x0)) = (i1 x1)))
    have s4_16 : (i1 c900) = (i1 c901) := ((((s4_14 c910 c900).symm : (i1 c900) = (op (op (op (op c910 (op c910 c900)) (i1 c910)) (i1 c910)) (i1 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 h) (i1 c910)) (i1 c910)) (i1 c910))) s4_8) : (op (op (op (op c910 (op c910 c900)) (i1 c910)) (i1 c910)) (i1 c910)) = (op (op (op (op c910 (op c910 c901)) (i1 c910)) (i1 c910)) (i1 c910)))).trans ((s4_14 c910 c901) : (op (op (op (op c910 (op c910 c901)) (i1 c910)) (i1 c910)) (i1 c910)) = (i1 c901)))
    have s4_17 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_16) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_16) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_17 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c911) (op c910 c910)) = (op (op c901 c911) (op c910 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op (op x0 x2) (op x3 x3))) x0) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 x1) (op (op x0 x2) (op x3 x3))) x0) x0) x0) = x3)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_18 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op (op x1 x2) (op x3 x3))) x1) x1) x1) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op h (op (op x1 x2) (op x3 x3))) x1) x1) x1)) (s6_10 x1 x0).symm) : (op (op (op (op x0 (op (op x1 x2) (op x3 x3))) x1) x1) x1) = (op (op (op (op (op x1 (i2 x0 x1)) (op (op x1 x2) (op x3 x3))) x1) x1) x1)).trans ((s6_7 x1 (i2 x0 x1) x2 x3) : (op (op (op (op (op x1 (i2 x0 x1)) (op (op x1 x2) (op x3 x3))) x1) x1) x1) = x3))
    have s6_30 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) x1)) (s6_18 x0 (op (op x1 x0) (op x2 x2)) x0 x0).symm) : (op (op (op x0 x1) x1) x1) = (op (op (op (op (op (op (op x0 (op (op (op (op x1 x0) (op x2 x2)) x0) (op x0 x0))) (op (op x1 x0) (op x2 x2))) (op (op x1 x0) (op x2 x2))) (op (op x1 x0) (op x2 x2))) x1) x1) x1)).trans ((s6_18 (op (op (op x0 (op (op (op (op x1 x0) (op x2 x2)) x0) (op x0 x0))) (op (op x1 x0) (op x2 x2))) (op (op x1 x0) (op x2 x2))) x1 x0 x2) : (op (op (op (op (op (op (op x0 (op (op (op (op x1 x0) (op x2 x2)) x0) (op x0 x0))) (op (op x1 x0) (op x2 x2))) (op (op x1 x0) (op x2 x2))) (op (op x1 x0) (op x2 x2))) x1) x1) x1) = x2))
    exact (((s6_30 c900 c900 c900).symm : c900 = (op (op (op c900 c900) c900) c900)).trans ((s6_30 c900 c900 c901) : (op (op (op c900 c900) c900) c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i3 x3 x1 x2) x2) (op x1 x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x2) (op x1 x1))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x2) (op x1 x1))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op (op x0 x2) (op x3 x3))) x0) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 x1) (op (op x0 x2) (op x3 x3))) x0) x0) x0) = x3)
  have e9 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e13 : ∀ (x0 x1 x2 : M), (op (op (i3 x0 x1 x2) x2) (op x1 x1)) = x0 := fun x0 x1 x2 => ((e6 x1 x2 x0) : (op (op (i3 x0 x1 x2) x2) (op x1 x1)) = x0)
  have e19 : ∀ (x1 x2 x3 : M), (op (i3 (op x3 (op x1 x1)) x1 x2) x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (i3 h x1 x2) x2), (e13 h x1 x2)⟩) (op (i3 (op x3 (op x1 x1)) x1 x2) x2) x3 (e13 (op x3 (op x1 x1)) x1 x2)
  obtain ⟨d1, e20⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (i3 x0 x1 x0) x0) := ⟨fun x0 x1 => (op (i3 x0 x1 x0) x0), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e20 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (i3 x0 x1 x0) x0) (op x1 x1))).trans ((e13 x0 x1 x0) : (op (op (i3 x0 x1 x0) x0) (op x1 x1)) = x0))
  have e23 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e20 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (i3 (op x0 (op x1 x1)) x1 (op x0 (op x1 x1))) (op x0 (op x1 x1)))).trans ((e19 x1 (op x0 (op x1 x1)) x0) : (op (i3 (op x0 (op x1 x1)) x1 (op x0 (op x1 x1))) (op x0 (op x1 x1))) = x0))
  have e29 : ∀ (x0 x1 : M), (op (d1 x0 (i1 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0 (i1 x1)) h)) (e9 x1).symm) : (op (d1 x0 (i1 x1)) x1) = (op (d1 x0 (i1 x1)) (op (i1 x1) (i1 x1)))).trans ((e22 x0 (i1 x1)) : (op (d1 x0 (i1 x1)) (op (i1 x1) (i1 x1))) = x0))
  have e32 : ∀ (x0 x1 : M), (d1 (op x0 x1) (i1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 h) (i1 x1))) (e9 x1).symm) : (d1 (op x0 x1) (i1 x1)) = (d1 (op x0 (op (i1 x1) (i1 x1))) (i1 x1))).trans ((e23 x0 (i1 x1)) : (d1 (op x0 (op (i1 x1) (i1 x1))) (i1 x1)) = x0))
  have e44 : ∀ (x0 x1 : M), (i2 x0 (d1 x0 (i1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (d1 x0 (i1 x1)))) (e29 x0 x1).symm) : (i2 x0 (d1 x0 (i1 x1))) = (i2 (op (d1 x0 (i1 x1)) x1) (d1 x0 (i1 x1)))).trans ((e12 (d1 x0 (i1 x1)) x1) : (i2 (op (d1 x0 (i1 x1)) x1) (d1 x0 (i1 x1))) = x1))
  have e51 : ∀ (x0 x2 : M), (i1 (i2 x0 (d1 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 x0 (d1 x0 h))) (fun (h : M) => ⟨(i1 h), (e44 x0 h)⟩) (i1 (i2 x0 (d1 x0 x2))) x2 (e44 x0 (i2 x0 (d1 x0 x2)))
  have e52 : ∀ (x0 x1 : M), (i1 (i2 x0 (d1 x0 x1))) = x1 := fun x0 x1 => ((e51 x0 x1) : (i1 (i2 x0 (d1 x0 x1))) = x1)
  obtain ⟨d2, e54⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (i2 x0 (d1 x0 x0)) := ⟨fun x0 => (i2 x0 (d1 x0 x0)), fun x0 => rfl⟩
  have e56 : ∀ (x0 : M), (i1 (d2 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e54 x0)) : (i1 (d2 x0)) = (i1 (i2 x0 (d1 x0 x0)))).trans ((e52 x0 x0) : (i1 (i2 x0 (d1 x0 x0))) = x0))
  have e63 : ∀ (x0 : M), (op x0 x0) = (d2 x0) := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e56 x0).symm) : (op x0 x0) = (op x0 (i1 (d2 x0)))).trans ((congrArg (fun (h : M) => (op h (i1 (d2 x0)))) (e56 x0).symm) : (op x0 (i1 (d2 x0))) = (op (i1 (d2 x0)) (i1 (d2 x0))))).trans ((e9 (d2 x0)) : (op (i1 (d2 x0)) (i1 (d2 x0))) = (d2 x0)))
  have e66 : ∀ (x0 x1 : M), (d1 (op x0 (d2 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 (d2 x1)) h)) (e56 x1).symm) : (d1 (op x0 (d2 x1)) x1) = (d1 (op x0 (d2 x1)) (i1 (d2 x1)))).trans ((e32 x0 (d2 x1)) : (d1 (op x0 (d2 x1)) (i1 (d2 x1))) = x0))
  have e252 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op (op x0 x2) (d2 x3))) x0) x0) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) (op (op x0 x2) h)) x0) x0) x0)) (e63 x3).symm) : (op (op (op (op (op x0 x1) (op (op x0 x2) (d2 x3))) x0) x0) x0) = (op (op (op (op (op x0 x1) (op (op x0 x2) (op x3 x3))) x0) x0) x0)).trans ((e8 x0 x1 x2 x3) : (op (op (op (op (op x0 x1) (op (op x0 x2) (op x3 x3))) x0) x0) x0) = x3))
  have e253 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op x0 x1) (op (op x0 x2) (d2 (op x4 x0)))) x0) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 x1) (op (op x0 x2) (d2 h))) x0) x0), (e252 x0 x1 x2 h)⟩) (op (op (op (op x0 x1) (op (op x0 x2) (d2 (op x4 x0)))) x0) x0) x4 (e252 x0 x1 x2 (op x4 x0))
  obtain ⟨d6, e254⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (op (op (op x1 x0) (op (op x1 x0) (d2 x0))) x1) x1) := ⟨fun x0 x1 => (op (op (op (op x1 x0) (op (op x1 x0) (d2 x0))) x1) x1), fun x0 x1 => rfl⟩
  have e256 : ∀ (x0 x1 : M), (op (d6 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e254 x0 x1)) : (op (d6 x0 x1) x1) = (op (op (op (op (op x1 x0) (op (op x1 x0) (d2 x0))) x1) x1) x1)).trans ((e252 x1 x0 x0 x0) : (op (op (op (op (op x1 x0) (op (op x1 x0) (d2 x0))) x1) x1) x1) = x0))
  have e258 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) (op (op x0 x2) (d2 (op x3 x0)))) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e253 x0 x1 x2 x3) : (op (op (op (op x0 x1) (op (op x0 x2) (d2 (op x3 x0)))) x0) x0) = x3)
  obtain ⟨d9, e347⟩ : ∃ d9 : M → M → M, ∀ (x0 x1 : M), (d9 x0 x1) = (op (op (op x0 x1) x1) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) x1), fun x0 x1 => rfl⟩
  have e348 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x1) = (d9 x0 x1) := fun x0 x1 => ((e347 x0 x1).symm : (op (op (op x0 x1) x1) x1) = (d9 x0 x1))
  have e391 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d9 (d6 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e256 x0 x1).symm) : (op (op x0 x1) x1) = (op (op (op (d6 x0 x1) x1) x1) x1)).trans ((e348 (d6 x0 x1) x1) : (op (op (op (d6 x0 x1) x1) x1) x1) = (d9 (d6 x0 x1) x1)))
  have e399 : ∀ (x0 x1 : M), (op (d9 x0 x1) x1) = (d9 (op x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e348 x0 x1).symm) : (op (d9 x0 x1) x1) = (op (op (op (op x0 x1) x1) x1) x1)).trans ((e348 (op x0 x1) x1) : (op (op (op (op x0 x1) x1) x1) x1) = (d9 (op x0 x1) x1)))
  have e1101 : ∀ (x0 x1 x2 x3 : M), (d9 (d6 (op (op x0 x1) (op (op x0 x2) (d2 (op x3 x0)))) x0) x0) = x3 := fun x0 x1 x2 x3 => (((e391 (op (op x0 x1) (op (op x0 x2) (d2 (op x3 x0)))) x0).symm : (d9 (d6 (op (op x0 x1) (op (op x0 x2) (d2 (op x3 x0)))) x0) x0) = (op (op (op (op x0 x1) (op (op x0 x2) (d2 (op x3 x0)))) x0) x0)).trans ((e258 x0 x1 x2 x3) : (op (op (op (op x0 x1) (op (op x0 x2) (d2 (op x3 x0)))) x0) x0) = x3))
  have e1108 : ∀ (x0 x1 x2 x4 : M), (op (op x0 x1) (op (op x0 x2) (d2 (op (d9 (d6 x4 x0) x0) x0)))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (d9 (d6 h x0) x0)) (fun (h : M) => ⟨(op (op x0 x1) (op (op x0 x2) (d2 (op h x0)))), (e1101 x0 x1 x2 h)⟩) (op (op x0 x1) (op (op x0 x2) (d2 (op (d9 (d6 x4 x0) x0) x0)))) x4 (e1101 x0 x1 x2 (d9 (d6 x4 x0) x0))
  have e1109 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op x0 x2) (d2 (d9 x3 x0)))) = x3 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op x0 x1) (op (op x0 x2) (d2 (d9 h x0))))) (e256 x3 x0).symm) : (op (op x0 x1) (op (op x0 x2) (d2 (d9 x3 x0)))) = (op (op x0 x1) (op (op x0 x2) (d2 (d9 (op (d6 x3 x0) x0) x0))))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (op (op x0 x2) (d2 h)))) (e399 (d6 x3 x0) x0).symm) : (op (op x0 x1) (op (op x0 x2) (d2 (d9 (op (d6 x3 x0) x0) x0)))) = (op (op x0 x1) (op (op x0 x2) (d2 (op (d9 (d6 x3 x0) x0) x0)))))).trans ((e1108 x0 x1 x2 x3) : (op (op x0 x1) (op (op x0 x2) (d2 (op (d9 (d6 x3 x0) x0) x0)))) = x3))
  have e1110 : ∀ (x0 x1 x2 x4 : M), (op (op x0 x2) (d2 (op (d9 (d6 (op (op x0 x1) x4) x0) x0) x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (d9 (d6 (op (op x0 x1) h) x0) x0)) (fun (h : M) => ⟨(op (op x0 x2) (d2 (op h x0))), (e1101 x0 x1 x2 h)⟩) (op (op x0 x2) (d2 (op (d9 (d6 (op (op x0 x1) x4) x0) x0) x0))) x4 (e1101 x0 x1 x2 (d9 (d6 (op (op x0 x1) x4) x0) x0))
  have e1111 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (d2 (d9 (op (op x0 x2) x3) x0))) = x3 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op x0 x1) (d2 (d9 h x0)))) (e256 (op (op x0 x2) x3) x0).symm) : (op (op x0 x1) (d2 (d9 (op (op x0 x2) x3) x0))) = (op (op x0 x1) (d2 (d9 (op (d6 (op (op x0 x2) x3) x0) x0) x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (d2 h))) (e399 (d6 (op (op x0 x2) x3) x0) x0).symm) : (op (op x0 x1) (d2 (d9 (op (d6 (op (op x0 x2) x3) x0) x0) x0))) = (op (op x0 x1) (d2 (op (d9 (d6 (op (op x0 x2) x3) x0) x0) x0))))).trans ((e1110 x0 x2 x1 x3) : (op (op x0 x1) (d2 (op (d9 (d6 (op (op x0 x2) x3) x0) x0) x0))) = x3))
  have e1355 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x0 x3) x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e1111 x0 x0 x3 x2).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (op (op x0 x0) (d2 (d9 (op (op x0 x3) x2) x0))))).trans ((e1109 x0 x1 x0 (op (op x0 x3) x2)) : (op (op x0 x1) (op (op x0 x0) (d2 (d9 (op (op x0 x3) x2) x0)))) = (op (op x0 x3) x2)))
  have e1568 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e66 (op x0 x1) x0).symm : (op x0 x1) = (d1 (op (op x0 x1) (d2 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e1355 x0 x2 (d2 x0) x1).symm) : (d1 (op (op x0 x1) (d2 x0)) x0) = (d1 (op (op x0 x2) (d2 x0)) x0))).trans ((e66 (op x0 x2) x0) : (d1 (op (op x0 x2) (d2 x0)) x0) = (op x0 x2)))
  have e1613 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e1568 x0 (i2 x2 x0) x1).symm : (op x0 x1) = (op x0 (i2 x2 x0))).trans ((e11 x0 x2) : (op x0 (i2 x2 x0)) = x2))
  intro ua ub
  exact (e1613 ua ua ua).symm.trans (e1613 ua ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op (op x0 x0) (op x2 x1)) (op x3 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 x3 : M) => hL x0 x1 x3 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op (op x0 x0) (op x2 x1)) (op x3 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

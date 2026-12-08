import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x0 x0))) x2)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x0 x0))) x2)) x2) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x1 x1))) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op x0 (op x1 x1))) x2)) x2) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op c900 (op (op c900 (op c900 (op c900 c900))) c900)) c900)).trans ((congrArg (fun (h : M) => (op (op c900 (op (op c900 (op c900 h)) c900)) c900)) s2_4) : (op (op c900 (op (op c900 (op c900 (op c900 c900))) c900)) c900) = (op (op c900 (op (op c900 (op c900 (op c901 c901))) c900)) c900))).trans ((s2_3 c900 c901 c900) : (op (op c900 (op (op c900 (op c900 (op c901 c901))) c900)) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x1 x1))) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op x0 (op x1 x1))) x2)) x2) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s4_9 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x2)) x2)) (s4_6 x1).symm) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) = (op (op x0 (op (op x0 (op x0 (op (i1 x1) (i1 x1)))) x2)) x2)).trans ((s4_5 x0 (i1 x1) x2) : (op (op x0 (op (op x0 (op x0 (op (i1 x1) (i1 x1)))) x2)) x2) = (i1 x1)))
    have s4_12 : (i1 c900) = (i1 c901) := ((((s4_9 c910 c900 c900).symm : (i1 c900) = (op (op c910 (op (op c910 (op c910 c900)) c900)) c900)).trans ((congrArg (fun (h : M) => (op (op c910 (op (op c910 h) c900)) c900)) s4_8) : (op (op c910 (op (op c910 (op c910 c900)) c900)) c900) = (op (op c910 (op (op c910 (op c910 c901)) c900)) c900))).trans ((s4_9 c910 c901 c900) : (op (op c910 (op (op c910 (op c910 c901)) c900)) c900) = (i1 c901)))
    have s4_14 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_12) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_12) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_14 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x1 x1))) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op x0 (op x1 x1))) x2)) x2) = x1)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s6_9 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_15 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x2)) x2)) (s6_8 x1).symm) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) = (op (op x0 (op (op x0 (op x0 (op (i1 x1) (i1 x1)))) x2)) x2)).trans ((s6_7 x0 (i1 x1) x2) : (op (op x0 (op (op x0 (op x0 (op (i1 x1) (i1 x1)))) x2)) x2) = (i1 x1)))
    have s6_21 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i2 x1 (op x0 (op x0 x2)))) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (i2 x1 (op x0 (op x0 x2))))) (s6_10 (op x0 (op x0 x2)) x1).symm) : (op (op x0 x1) (i2 x1 (op x0 (op x0 x2)))) = (op (op x0 (op (op x0 (op x0 x2)) (i2 x1 (op x0 (op x0 x2))))) (i2 x1 (op x0 (op x0 x2))))).trans ((s6_15 x0 x2 (i2 x1 (op x0 (op x0 x2)))) : (op (op x0 (op (op x0 (op x0 x2)) (i2 x1 (op x0 (op x0 x2))))) (i2 x1 (op x0 (op x0 x2)))) = (i1 x2)))
    have s6_27 : ∀ (x0 x1 : M), (op x0 x1) = (i1 x1) := fun x0 x1 => (((s6_10 (op x0 (op x0 x1)) (op x0 x1)).symm : (op x0 x1) = (op (op x0 (op x0 x1)) (i2 (op x0 x1) (op x0 (op x0 x1))))).trans ((s6_21 x0 (op x0 x1) x1) : (op (op x0 (op x0 x1)) (i2 (op x0 x1) (op x0 (op x0 x1)))) = (i1 x1)))
    have s6_39 : ∀ (x0 : M), (i1 (i1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (s6_27 x0 x0).symm) : (i1 (i1 x0)) = (i1 (op x0 x0))).trans ((s6_9 x0) : (i1 (op x0 x0)) = x0))
    have s6_45 : ∀ (x0 x1 : M), (i1 x0) = (i1 x1) := fun x0 x1 => (((((((((s6_27 x0 x0).symm : (i1 x0) = (op x0 x0)).trans ((congrArg (fun (h : M) => (op h x0)) (s6_39 x0).symm) : (op x0 x0) = (op (i1 (i1 x0)) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (s6_27 x0 (i1 x0)).symm) : (op (i1 (i1 x0)) x0) = (op (op x0 (i1 x0)) x0))).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (s6_27 x1 x0).symm) : (op (op x0 (i1 x0)) x0) = (op (op x0 (op x1 x0)) x0))).trans ((congrArg (fun (h : M) => (op (op x0 (op h x0)) x0)) (s6_39 x1).symm) : (op (op x0 (op x1 x0)) x0) = (op (op x0 (op (i1 (i1 x1)) x0)) x0))).trans ((congrArg (fun (h : M) => (op (op x0 (op h x0)) x0)) (s6_27 x0 (i1 x1)).symm) : (op (op x0 (op (i1 (i1 x1)) x0)) x0) = (op (op x0 (op (op x0 (i1 x1)) x0)) x0))).trans ((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) x0)) x0)) (s6_27 x0 x1).symm) : (op (op x0 (op (op x0 (i1 x1)) x0)) x0) = (op (op x0 (op (op x0 (op x0 x1)) x0)) x0))).trans ((s6_15 x0 x1 x0) : (op (op x0 (op (op x0 (op x0 x1)) x0)) x0) = (i1 x1)))
    have s6_46 : ∀ (x0 x1 : M), (i1 x0) = x1 := fun x0 x1 => (((s6_45 (i1 x1) x0).symm : (i1 x0) = (i1 (i1 x1))).trans ((s6_39 x1) : (i1 (i1 x1)) = x1))
    exact (((s6_46 c900 c900).symm : c900 = (i1 c900)).trans ((s6_46 c900 c901) : (i1 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (i3 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j6 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x1 x1))) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op x0 (op x1 x1))) x2)) x2) = x1)
  have e9 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e13 : ∀ (x0 x1 : M), (op (i3 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (i3 x0 x1) (op x1 x1)) = x0)
  have e18 : ∀ (x0 : M), (i2 x0 (i1 x0)) = (i1 x0) := fun x0 => (((congrArg (fun (h : M) => (i2 h (i1 x0))) (e9 x0).symm) : (i2 x0 (i1 x0)) = (i2 (op (i1 x0) (i1 x0)) (i1 x0))).trans ((e12 (i1 x0) (i1 x0)) : (i2 (op (i1 x0) (i1 x0)) (i1 x0)) = (i1 x0)))
  have e20 : ∀ (x0 x1 : M), (op (i3 x0 (i1 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (i3 x0 (i1 x1)) h)) (e9 x1).symm) : (op (i3 x0 (i1 x1)) x1) = (op (i3 x0 (i1 x1)) (op (i1 x1) (i1 x1)))).trans ((e13 x0 (i1 x1)) : (op (i3 x0 (i1 x1)) (op (i1 x1) (i1 x1))) = x0))
  have e22 : ∀ (x1 x2 : M), (i3 (op x2 x1) (i1 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(i3 h (i1 x1)), (e20 h x1)⟩) (i3 (op x2 x1) (i1 x1)) x2 (e20 (op x2 x1) x1)
  have e23 : ∀ (x0 x1 : M), (i3 (op x0 x1) (i1 x1)) = x0 := fun x0 x1 => ((e22 x1 x0) : (i3 (op x0 x1) (i1 x1)) = x0)
  have e24 : ∀ (x0 x1 : M), (i2 x0 (i3 x0 (i1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i3 x0 (i1 x1)))) (e20 x0 x1).symm) : (i2 x0 (i3 x0 (i1 x1))) = (i2 (op (i3 x0 (i1 x1)) x1) (i3 x0 (i1 x1)))).trans ((e12 (i3 x0 (i1 x1)) x1) : (i2 (op (i3 x0 (i1 x1)) x1) (i3 x0 (i1 x1))) = x1))
  have e29 : ∀ (x0 x2 : M), (i1 (i2 x0 (i3 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 x0 (i3 x0 h))) (fun (h : M) => ⟨(i1 h), (e24 x0 h)⟩) (i1 (i2 x0 (i3 x0 x2))) x2 (e24 x0 (i2 x0 (i3 x0 x2)))
  have e30 : ∀ (x0 x1 : M), (i1 (i2 x0 (i3 x0 x1))) = x1 := fun x0 x1 => ((e29 x0 x1) : (i1 (i2 x0 (i3 x0 x1))) = x1)
  have e31 : ∀ (x0 x2 : M), (i2 x0 (i3 x0 (i1 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(i2 x0 (i3 x0 h)), (e30 x0 h)⟩) (i2 x0 (i3 x0 (i1 x2))) x2 (e30 x0 (i1 x2))
  obtain ⟨d1, e32⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (i2 x0 (i3 x0 x0)) := ⟨fun x0 => (i2 x0 (i3 x0 x0)), fun x0 => rfl⟩
  have e34 : ∀ (x0 : M), (i1 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e32 x0)) : (i1 (d1 x0)) = (i1 (i2 x0 (i3 x0 x0)))).trans ((e30 x0 x0) : (i1 (i2 x0 (i3 x0 x0))) = x0))
  have e35 : ∀ (x0 : M), (d1 (i1 x0)) = x0 := fun x0 => (((e32 (i1 x0)) : (d1 (i1 x0)) = (i2 (i1 x0) (i3 (i1 x0) (i1 x0)))).trans ((e31 (i1 x0) x0) : (i2 (i1 x0) (i3 (i1 x0) (i1 x0))) = x0))
  have e41 : ∀ (x0 : M), (op x0 x0) = (d1 x0) := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e34 x0).symm) : (op x0 x0) = (op x0 (i1 (d1 x0)))).trans ((congrArg (fun (h : M) => (op h (i1 (d1 x0)))) (e34 x0).symm) : (op x0 (i1 (d1 x0))) = (op (i1 (d1 x0)) (i1 (d1 x0))))).trans ((e9 (d1 x0)) : (op (i1 (d1 x0)) (i1 (d1 x0))) = (d1 x0)))
  have e42 : ∀ (x0 : M), (i2 (d1 x0) x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (i2 (d1 x0) h)) (e34 x0).symm) : (i2 (d1 x0) x0) = (i2 (d1 x0) (i1 (d1 x0)))).trans ((e18 (d1 x0)) : (i2 (d1 x0) (i1 (d1 x0))) = (i1 (d1 x0)))).trans ((e34 x0) : (i1 (d1 x0)) = x0))
  have e43 : ∀ (x0 x1 : M), (op (i3 x0 x1) (d1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (i3 x0 h) (d1 x1))) (e34 x1).symm) : (op (i3 x0 x1) (d1 x1)) = (op (i3 x0 (i1 (d1 x1))) (d1 x1))).trans ((e20 x0 (d1 x1)) : (op (i3 x0 (i1 (d1 x1))) (d1 x1)) = x0))
  have e44 : ∀ (x0 x1 : M), (i3 (op x0 (d1 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op x0 (d1 x1)) h)) (e34 x1).symm) : (i3 (op x0 (d1 x1)) x1) = (i3 (op x0 (d1 x1)) (i1 (d1 x1)))).trans ((e23 x0 (d1 x1)) : (i3 (op x0 (d1 x1)) (i1 (d1 x1))) = x0))
  have e45 : ∀ (x0 x1 : M), (i2 x0 (i3 x0 x1)) = (d1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 x0 (i3 x0 h))) (e34 x1).symm) : (i2 x0 (i3 x0 x1)) = (i2 x0 (i3 x0 (i1 (d1 x1))))).trans ((e24 x0 (d1 x1)) : (i2 x0 (i3 x0 (i1 (d1 x1)))) = (d1 x1)))
  have e54 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (d1 x1))) x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x2)) x2)) (e41 x1).symm) : (op (op x0 (op (op x0 (op x0 (d1 x1))) x2)) x2) = (op (op x0 (op (op x0 (op x0 (op x1 x1))) x2)) x2)).trans ((e8 x0 x1 x2) : (op (op x0 (op (op x0 (op x0 (op x1 x1))) x2)) x2) = x1))
  obtain ⟨d2, e56⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op x0 (op x0 (d1 x0))) x1)) := ⟨fun x0 x1 => (op x0 (op (op x0 (op x0 (d1 x0))) x1)), fun x0 x1 => rfl⟩
  have e58 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e56 x0 x1)) : (op (d2 x0 x1) x1) = (op (op x0 (op (op x0 (op x0 (d1 x0))) x1)) x1)).trans ((e54 x0 x0 x1) : (op (op x0 (op (op x0 (op x0 (d1 x0))) x1)) x1) = x0))
  have e61 : ∀ (x0 x2 x3 : M), (op (op x0 (op x0 (d1 (op (op x0 x3) x2)))) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x2)) (fun (h : M) => ⟨(op (op x0 (op x0 (d1 h))) x2), (e54 x0 h x2)⟩) (op (op x0 (op x0 (d1 (op (op x0 x3) x2)))) x2) x3 (e54 x0 (op (op x0 x3) x2) x2)
  obtain ⟨d3, e62⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (op x1 (op x1 (d1 x0))) x2) := ⟨fun x0 x1 x2 => (op (op x1 (op x1 (d1 x0))) x2), fun x0 x1 x2 => rfl⟩
  have e64 : ∀ (x0 x1 x2 : M), (op (op x0 (d3 x1 x0 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x2)) (e62 x1 x0 x2)) : (op (op x0 (d3 x1 x0 x2)) x2) = (op (op x0 (op (op x0 (op x0 (d1 x1))) x2)) x2)).trans ((e54 x0 x1 x2) : (op (op x0 (op (op x0 (op x0 (d1 x1))) x2)) x2) = x1))
  have e65 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x1) x2) x0 x2) = x1 := fun x0 x1 x2 => (((e62 (op (op x0 x1) x2) x0 x2) : (d3 (op (op x0 x1) x2) x0 x2) = (op (op x0 (op x0 (d1 (op (op x0 x1) x2)))) x2)).trans ((e61 x0 x2 x1) : (op (op x0 (op x0 (d1 (op (op x0 x1) x2)))) x2) = x1))
  have e67 : ∀ (x0 x2 x3 : M), (op x0 (op x0 (d1 (op (op x0 (op x3 x2)) x2)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 (op h x2)) x2)) (fun (h : M) => ⟨(op x0 (op x0 (d1 h))), (e54 x0 h x2)⟩) (op x0 (op x0 (d1 (op (op x0 (op x3 x2)) x2)))) x3 (e54 x0 (op (op x0 (op x3 x2)) x2) x2)
  obtain ⟨d4, e68⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (d1 x0))) := ⟨fun x0 x1 => (op x1 (op x1 (d1 x0))), fun x0 x1 => rfl⟩
  have e69 : ∀ (x0 x1 : M), (op x0 (op x0 (d1 x1))) = (d4 x1 x0) := fun x0 x1 => ((e68 x1 x0).symm : (op x0 (op x0 (d1 x1))) = (d4 x1 x0))
  have e70 : ∀ (x0 x1 x2 : M), (op (op x0 (op (d4 x1 x0) x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x2)) x2)) (e68 x1 x0)) : (op (op x0 (op (d4 x1 x0) x2)) x2) = (op (op x0 (op (op x0 (op x0 (d1 x1))) x2)) x2)).trans ((e54 x0 x1 x2) : (op (op x0 (op (op x0 (op x0 (d1 x1))) x2)) x2) = x1))
  have e71 : ∀ (x0 x1 x2 : M), (d4 (op (op x0 (op x1 x2)) x2) x0) = x1 := fun x0 x1 x2 => (((e68 (op (op x0 (op x1 x2)) x2) x0) : (d4 (op (op x0 (op x1 x2)) x2) x0) = (op x0 (op x0 (d1 (op (op x0 (op x1 x2)) x2))))).trans ((e67 x0 x2 x1) : (op x0 (op x0 (d1 (op (op x0 (op x1 x2)) x2)))) = x1))
  have e73 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op (op x0 (op (op x0 x3) x2)) x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 (op (op x0 h) x2)) x2)) (fun (h : M) => ⟨(op x0 (d1 h)), (e54 x0 h x2)⟩) (op x0 (d1 (op (op x0 (op (op x0 x3) x2)) x2))) x3 (e54 x0 (op (op x0 (op (op x0 x3) x2)) x2) x2)
  have e74 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op (op x0 (op (op x0 x1) x2)) x2))) = x1 := fun x0 x1 x2 => ((e73 x0 x2 x1) : (op x0 (d1 (op (op x0 (op (op x0 x1) x2)) x2))) = x1)
  have e87 : ∀ (x0 x1 : M), (i2 x0 (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (d2 x0 x1))) (e58 x0 x1).symm) : (i2 x0 (d2 x0 x1)) = (i2 (op (d2 x0 x1) x1) (d2 x0 x1))).trans ((e12 (d2 x0 x1) x1) : (i2 (op (d2 x0 x1) x1) (d2 x0 x1)) = x1))
  have e88 : ∀ (x0 x1 : M), (i3 x0 (i1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (i1 x1))) (e58 x0 x1).symm) : (i3 x0 (i1 x1)) = (i3 (op (d2 x0 x1) x1) (i1 x1))).trans ((e23 (d2 x0 x1) x1) : (i3 (op (d2 x0 x1) x1) (i1 x1)) = (d2 x0 x1)))
  have e98 : ∀ (x0 x1 x2 : M), (i2 x0 (op x1 (d3 x0 x1 x2))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h (op x1 (d3 x0 x1 x2)))) (e64 x1 x0 x2).symm) : (i2 x0 (op x1 (d3 x0 x1 x2))) = (i2 (op (op x1 (d3 x0 x1 x2)) x2) (op x1 (d3 x0 x1 x2)))).trans ((e12 (op x1 (d3 x0 x1 x2)) x2) : (i2 (op (op x1 (d3 x0 x1 x2)) x2) (op x1 (d3 x0 x1 x2))) = x2))
  have e125 : ∀ (x0 x1 x2 : M), (op (d4 x0 x1) x2) = (d3 x0 x1 x2) := fun x0 x1 x2 => (((e65 x1 (op (d4 x0 x1) x2) x2).symm : (op (d4 x0 x1) x2) = (d3 (op (op x1 (op (d4 x0 x1) x2)) x2) x1 x2)).trans ((congrArg (fun (h : M) => (d3 h x1 x2)) (e70 x1 x0 x2)) : (d3 (op (op x1 (op (d4 x0 x1) x2)) x2) x1 x2) = (d3 x0 x1 x2)))
  have e127 : ∀ (x0 x2 x3 : M), (op (op x0 (op (d4 x3 x0) x2)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d4 h x0)) (fun (h : M) => ⟨(op (op x0 (op h x2)) x2), (e71 x0 h x2)⟩) (op (op x0 (op (d4 x3 x0) x2)) x2) x3 (e71 x0 (d4 x3 x0) x2)
  obtain ⟨d5, e128⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (op x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e129 : ∀ (x0 x1 : M), (op (op x0 (d1 x1)) x1) = (d5 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x1)) (e41 x1).symm) : (op (op x0 (d1 x1)) x1) = (op (op x0 (op x1 x1)) x1)).trans ((e128 x1 x0).symm : (op (op x0 (op x1 x1)) x1) = (d5 x1 x0)))
  have e130 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e128 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (op (op x1 (op x0 x0)) x0) x1)).trans ((e71 x1 x0 x0) : (d4 (op (op x1 (op x0 x0)) x0) x1) = x0))
  have e131 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((e128 (d4 x0 x1) x1) : (d5 (d4 x0 x1) x1) = (op (op x1 (op (d4 x0 x1) (d4 x0 x1))) (d4 x0 x1))).trans ((e127 x1 (d4 x0 x1) x0) : (op (op x1 (op (d4 x0 x1) (d4 x0 x1))) (d4 x0 x1)) = x0))
  have e153 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d4 (i1 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e35 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (d1 (i1 x1))))).trans ((e69 x0 (i1 x1)) : (op x0 (op x0 (d1 (i1 x1)))) = (d4 (i1 x1) x0)))
  have e165 : ∀ (x0 x1 : M), (d5 x0 (i3 x1 x0)) = (op x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (d5 x0 (i3 x1 h))) (e34 x0).symm) : (d5 x0 (i3 x1 x0)) = (d5 x0 (i3 x1 (i1 (d1 x0))))).trans ((e129 (i3 x1 (i1 (d1 x0))) x0).symm : (d5 x0 (i3 x1 (i1 (d1 x0)))) = (op (op (i3 x1 (i1 (d1 x0))) (d1 x0)) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e20 x1 (d1 x0))) : (op (op (i3 x1 (i1 (d1 x0))) (d1 x0)) x0) = (op x1 x0)))
  have e257 : ∀ (x0 x1 : M), (d4 (op x0 x1) (i3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (i3 x0 x1))) (e165 x1 x0).symm) : (d4 (op x0 x1) (i3 x0 x1)) = (d4 (d5 x1 (i3 x0 x1)) (i3 x0 x1))).trans ((e130 x1 (i3 x0 x1)) : (d4 (d5 x1 (i3 x0 x1)) (i3 x0 x1)) = x1))
  have e278 : ∀ (x0 : M), (d4 (d1 x0) (i3 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h (i3 x0 x0))) (e41 x0).symm) : (d4 (d1 x0) (i3 x0 x0)) = (d4 (op x0 x0) (i3 x0 x0))).trans ((e257 x0 x0) : (d4 (op x0 x0) (i3 x0 x0)) = x0))
  have e292 : ∀ (x0 : M), (d4 x0 (d2 (i1 x0) x0)) = (i1 x0) := fun x0 => ((((congrArg (fun (h : M) => (d4 x0 h)) (e88 (i1 x0) x0).symm) : (d4 x0 (d2 (i1 x0) x0)) = (d4 x0 (i3 (i1 x0) (i1 x0)))).trans ((congrArg (fun (h : M) => (d4 h (i3 (i1 x0) (i1 x0)))) (e35 x0).symm) : (d4 x0 (i3 (i1 x0) (i1 x0))) = (d4 (d1 (i1 x0)) (i3 (i1 x0) (i1 x0))))).trans ((e278 (i1 x0)) : (d4 (d1 (i1 x0)) (i3 (i1 x0) (i1 x0))) = (i1 x0)))
  have e305 : ∀ (x0 : M), (d5 (i1 x0) (d2 (i1 x0) x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d5 h (d2 (i1 x0) x0))) (e292 x0).symm) : (d5 (i1 x0) (d2 (i1 x0) x0)) = (d5 (d4 x0 (d2 (i1 x0) x0)) (d2 (i1 x0) x0))).trans ((e131 x0 (d2 (i1 x0) x0)) : (d5 (d4 x0 (d2 (i1 x0) x0)) (d2 (i1 x0) x0)) = x0))
  obtain ⟨d6, e314⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (op x1 (op (op x1 x0) x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op (op x1 x0) x0)) x0), fun x0 x1 => rfl⟩
  have e316 : ∀ (x0 x1 : M), (op x0 (d1 (d6 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d1 h))) (e314 x1 x0)) : (op x0 (d1 (d6 x1 x0))) = (op x0 (d1 (op (op x0 (op (op x0 x1) x1)) x1)))).trans ((e74 x0 x1 x1) : (op x0 (d1 (op (op x0 (op (op x0 x1) x1)) x1))) = x1))
  have e357 : ∀ (x0 x1 : M), (d1 (d6 x0 x1)) = (i2 x0 x1) := fun x0 x1 => (((e12 x1 (d1 (d6 x0 x1))).symm : (d1 (d6 x0 x1)) = (i2 (op x1 (d1 (d6 x0 x1))) x1)).trans ((congrArg (fun (h : M) => (i2 h x1)) (e316 x1 x0)) : (i2 (op x1 (d1 (d6 x0 x1))) x1) = (i2 x0 x1)))
  have e358 : ∀ (x0 x1 : M), (i3 x0 (d6 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (d6 x0 x1))) (e316 x1 x0).symm) : (i3 x0 (d6 x0 x1)) = (i3 (op x1 (d1 (d6 x0 x1))) (d6 x0 x1))).trans ((e44 x1 (d6 x0 x1)) : (i3 (op x1 (d1 (d6 x0 x1))) (d6 x0 x1)) = x1))
  have e363 : ∀ (x0 x1 : M), (d4 (d6 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e69 x1 (d6 x0 x1)).symm : (d4 (d6 x0 x1) x1) = (op x1 (op x1 (d1 (d6 x0 x1))))).trans ((congrArg (fun (h : M) => (op x1 h)) (e316 x1 x0)) : (op x1 (op x1 (d1 (d6 x0 x1)))) = (op x1 x0)))
  have e489 : ∀ (x0 x1 : M), (d5 (op x0 x1) x0) = (d6 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x0)) (e363 x1 x0).symm) : (d5 (op x0 x1) x0) = (d5 (d4 (d6 x1 x0) x0) x0)).trans ((e131 (d6 x1 x0) x0) : (d5 (d4 (d6 x1 x0) x0) x0) = (d6 x1 x0)))
  have e504 : ∀ (x0 x1 : M), (d6 (i2 x0 x1) x1) = (d5 x0 x1) := fun x0 x1 => (((e489 x1 (i2 x0 x1)).symm : (d6 (i2 x0 x1) x1) = (d5 (op x1 (i2 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d5 h x1)) (e11 x1 x0)) : (d5 (op x1 (i2 x0 x1)) x1) = (d5 x0 x1)))
  have e549 : ∀ (x0 x1 : M), (i3 (i2 x0 x1) (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (i2 x0 x1) h)) (e504 x0 x1).symm) : (i3 (i2 x0 x1) (d5 x0 x1)) = (i3 (i2 x0 x1) (d6 (i2 x0 x1) x1))).trans ((e358 (i2 x0 x1) x1) : (i3 (i2 x0 x1) (d6 (i2 x0 x1) x1)) = x1))
  have e562 : ∀ (x0 : M), (d2 (i1 x0) x0) = (i3 x0 x0) := fun x0 => ((((e549 (i1 x0) (d2 (i1 x0) x0)).symm : (d2 (i1 x0) x0) = (i3 (i2 (i1 x0) (d2 (i1 x0) x0)) (d5 (i1 x0) (d2 (i1 x0) x0)))).trans ((congrArg (fun (h : M) => (i3 (i2 (i1 x0) (d2 (i1 x0) x0)) h)) (e305 x0)) : (i3 (i2 (i1 x0) (d2 (i1 x0) x0)) (d5 (i1 x0) (d2 (i1 x0) x0))) = (i3 (i2 (i1 x0) (d2 (i1 x0) x0)) x0))).trans ((congrArg (fun (h : M) => (i3 h x0)) (e87 (i1 x0) x0)) : (i3 (i2 (i1 x0) (d2 (i1 x0) x0)) x0) = (i3 x0 x0)))
  have e565 : ∀ (x0 : M), (i2 (i1 x0) (i3 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 (i1 x0) h)) (e562 x0).symm) : (i2 (i1 x0) (i3 x0 x0)) = (i2 (i1 x0) (d2 (i1 x0) x0))).trans ((e87 (i1 x0) x0) : (i2 (i1 x0) (d2 (i1 x0) x0)) = x0))
  have e657 : ∀ (x0 x1 x3 : M), (op x1 (d3 x0 x1 (i2 x0 x3))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i2 x0 h)) (fun (h : M) => ⟨(op x1 (d3 x0 x1 h)), (e98 x0 x1 h)⟩) (op x1 (d3 x0 x1 (i2 x0 x3))) x3 (e98 x0 x1 (i2 x0 x3))
  obtain ⟨d7, e658⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (op x0 (d3 x1 x0 x0)) := ⟨fun x0 x1 => (op x0 (d3 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e659 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0 x0)) = (d7 x0 x1) := fun x0 x1 => ((e658 x0 x1).symm : (op x0 (d3 x1 x0 x0)) = (d7 x0 x1))
  have e661 : ∀ (x0 x1 : M), (d7 (i2 x0 x1) x0) = x1 := fun x0 x1 => (((e658 (i2 x0 x1) x0) : (d7 (i2 x0 x1) x0) = (op (i2 x0 x1) (d3 x0 (i2 x0 x1) (i2 x0 x1)))).trans ((e657 x0 (i2 x0 x1) x1) : (op (i2 x0 x1) (d3 x0 (i2 x0 x1) (i2 x0 x1))) = x1))
  have e676 : ∀ (x0 : M), (d7 x0 (i1 x0)) = (i3 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d7 h (i1 x0))) (e565 x0).symm) : (d7 x0 (i1 x0)) = (d7 (i2 (i1 x0) (i3 x0 x0)) (i1 x0))).trans ((e661 (i1 x0) (i3 x0 x0)) : (d7 (i2 (i1 x0) (i3 x0 x0)) (i1 x0)) = (i3 x0 x0)))
  have e678 : ∀ (x0 x1 x2 : M), (op x0 (d3 x1 x0 x2)) = (d7 x2 x1) := fun x0 x1 x2 => (((e661 x1 (op x0 (d3 x1 x0 x2))).symm : (op x0 (d3 x1 x0 x2)) = (d7 (i2 x1 (op x0 (d3 x1 x0 x2))) x1)).trans ((congrArg (fun (h : M) => (d7 h x1)) (e98 x1 x0 x2)) : (d7 (i2 x1 (op x0 (d3 x1 x0 x2))) x1) = (d7 x2 x1)))
  have e815 : ∀ (x0 x1 : M), (d4 (d3 (i1 x0) x1 x0) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d4 h x1)) (e125 (i1 x0) x1 x0).symm) : (d4 (d3 (i1 x0) x1 x0) x1) = (d4 (op (d4 (i1 x0) x1) x0) x1)).trans ((congrArg (fun (h : M) => (d4 (op h x0) x1)) (e153 x1 x0).symm) : (d4 (op (d4 (i1 x0) x1) x0) x1) = (d4 (op (op x1 (op x1 x0)) x0) x1))).trans ((e71 x1 x1 x0) : (d4 (op (op x1 (op x1 x0)) x0) x1) = x1))
  have e829 : ∀ (x0 x1 : M), (d5 x0 x0) = (d3 (i1 x1) x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x0)) (e815 x1 x0).symm) : (d5 x0 x0) = (d5 (d4 (d3 (i1 x1) x0 x1) x0) x0)).trans ((e131 (d3 (i1 x1) x0 x1) x0) : (d5 (d4 (d3 (i1 x1) x0 x1) x0) x0) = (d3 (i1 x1) x0 x1)))
  have e841 : ∀ (x0 : M), (op x0 (d5 x0 x0)) = (i3 x0 x0) := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e829 x0 x0)) : (op x0 (d5 x0 x0)) = (op x0 (d3 (i1 x0) x0 x0))).trans ((e659 x0 (i1 x0)) : (op x0 (d3 (i1 x0) x0 x0)) = (d7 x0 (i1 x0)))).trans ((e676 x0) : (d7 x0 (i1 x0)) = (i3 x0 x0)))
  have e1039 : ∀ (x0 x1 : M), (i3 x0 x0) = (i3 x1 x1) := fun x0 x1 => (((((e841 x0).symm : (i3 x0 x0) = (op x0 (d5 x0 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e829 x0 x1)) : (op x0 (d5 x0 x0)) = (op x0 (d3 (i1 x1) x0 x1)))).trans ((e678 x0 (i1 x1) x1) : (op x0 (d3 (i1 x1) x0 x1)) = (d7 x1 (i1 x1)))).trans ((e676 x1) : (d7 x1 (i1 x1)) = (i3 x1 x1)))
  have e1040 : ∀ (x0 x1 : M), (op (i3 x0 x0) (d1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1))) (e1039 x1 x0).symm) : (op (i3 x0 x0) (d1 x1)) = (op (i3 x1 x1) (d1 x1))).trans ((e43 x1 x1) : (op (i3 x1 x1) (d1 x1)) = x1))
  have e1041 : ∀ (x0 x1 : M), (i2 x0 (i3 x1 x1)) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 x0 h)) (e1039 x0 x1).symm) : (i2 x0 (i3 x1 x1)) = (i2 x0 (i3 x0 x0))).trans ((e45 x0 x0) : (i2 x0 (i3 x0 x0)) = (d1 x0)))
  have e1069 : ∀ (x0 x2 : M), (d1 (op (i3 x0 x0) x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (i3 x0 x0) h)) (fun (h : M) => ⟨(d1 h), (e1040 x0 h)⟩) (d1 (op (i3 x0 x0) x2)) x2 (e1040 x0 (op (i3 x0 x0) x2))
  have e1070 : ∀ (x0 x1 : M), (d1 (op (i3 x0 x0) x1)) = x1 := fun x0 x1 => ((e1069 x0 x1) : (d1 (op (i3 x0 x0) x1)) = x1)
  have e1080 : ∀ (x0 x2 : M), (op (i3 x0 x0) (d1 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 h)) (fun (h : M) => ⟨(op (i3 x0 x0) h), (e1070 x0 h)⟩) (op (i3 x0 x0) (d1 x2)) x2 (e1070 x0 (d1 x2))
  obtain ⟨d8, e1081⟩ : ∃ d8 : M → M, ∀ (x0 : M), (d8 x0) = (op (i3 x0 x0) x0) := ⟨fun x0 => (op (i3 x0 x0) x0), fun x0 => rfl⟩
  have e1083 : ∀ (x0 : M), (d1 (d8 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h)) (e1081 x0)) : (d1 (d8 x0)) = (d1 (op (i3 x0 x0) x0))).trans ((e1070 x0 x0) : (d1 (op (i3 x0 x0) x0)) = x0))
  have e1084 : ∀ (x0 : M), (d8 (d1 x0)) = x0 := fun x0 => (((e1081 (d1 x0)) : (d8 (d1 x0)) = (op (i3 (d1 x0) (d1 x0)) (d1 x0))).trans ((e1080 (d1 x0) x0) : (op (i3 (d1 x0) (d1 x0)) (d1 x0)) = x0))
  have e1118 : ∀ (x0 : M), (i2 x0 (d8 x0)) = (d8 x0) := fun x0 => (((congrArg (fun (h : M) => (i2 h (d8 x0))) (e1083 x0).symm) : (i2 x0 (d8 x0)) = (i2 (d1 (d8 x0)) (d8 x0))).trans ((e42 (d8 x0)) : (i2 (d1 (d8 x0)) (d8 x0)) = (d8 x0)))
  have e1142 : ∀ (x0 x1 : M), (op (i3 x0 x0) x1) = (d8 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i3 x0 x0) h)) (e1083 x1).symm) : (op (i3 x0 x0) x1) = (op (i3 x0 x0) (d1 (d8 x1)))).trans ((e1040 x0 (d8 x1)) : (op (i3 x0 x0) (d1 (d8 x1))) = (d8 x1)))
  have e1144 : ∀ (x0 x1 : M), (d8 (i2 x0 x1)) = (d6 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d8 h)) (e357 x0 x1).symm) : (d8 (i2 x0 x1)) = (d8 (d1 (d6 x0 x1)))).trans ((e1084 (d6 x0 x1)) : (d8 (d1 (d6 x0 x1))) = (d6 x0 x1)))
  have e1213 : ∀ (x0 : M), (d1 (i3 x0 x0)) = (d8 (i3 x0 x0)) := fun x0 => (((e41 (i3 x0 x0)).symm : (d1 (i3 x0 x0)) = (op (i3 x0 x0) (i3 x0 x0))).trans ((e1142 x0 (i3 x0 x0)) : (op (i3 x0 x0) (i3 x0 x0)) = (d8 (i3 x0 x0))))
  have e1217 : ∀ (x0 x1 : M), (op (d8 (op (d8 x0) x1)) x1) = x0 := fun x0 x1 => ((((((e1084 (op (d8 (op (d8 x0) x1)) x1)).symm : (op (d8 (op (d8 x0) x1)) x1) = (d8 (d1 (op (d8 (op (d8 x0) x1)) x1)))).trans ((congrArg (fun (h : M) => (d8 (d1 (op h x1)))) (e1142 x0 (op (d8 x0) x1)).symm) : (d8 (d1 (op (d8 (op (d8 x0) x1)) x1))) = (d8 (d1 (op (op (i3 x0 x0) (op (d8 x0) x1)) x1))))).trans ((congrArg (fun (h : M) => (d8 (d1 (op (op (i3 x0 x0) (op h x1)) x1)))) (e1142 x0 x0).symm) : (d8 (d1 (op (op (i3 x0 x0) (op (d8 x0) x1)) x1))) = (d8 (d1 (op (op (i3 x0 x0) (op (op (i3 x0 x0) x0) x1)) x1))))).trans ((e1142 x0 (d1 (op (op (i3 x0 x0) (op (op (i3 x0 x0) x0) x1)) x1))).symm : (d8 (d1 (op (op (i3 x0 x0) (op (op (i3 x0 x0) x0) x1)) x1))) = (op (i3 x0 x0) (d1 (op (op (i3 x0 x0) (op (op (i3 x0 x0) x0) x1)) x1))))).trans ((e74 (i3 x0 x0) x0 x1) : (op (i3 x0 x0) (d1 (op (op (i3 x0 x0) (op (op (i3 x0 x0) x0) x1)) x1))) = x0))
  have e1325 : ∀ (x0 x1 : M), (op (d8 x0) (i2 x0 (d8 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d8 h) (i2 x0 (d8 x1)))) (e11 (d8 x1) x0).symm) : (op (d8 x0) (i2 x0 (d8 x1))) = (op (d8 (op (d8 x1) (i2 x0 (d8 x1)))) (i2 x0 (d8 x1)))).trans ((e1217 x1 (i2 x0 (d8 x1))) : (op (d8 (op (d8 x1) (i2 x0 (d8 x1)))) (i2 x0 (d8 x1))) = x1))
  have e1399 : ∀ (x0 x2 : M), (d8 (op (d8 x0) (i2 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (d8 x0) (i2 x0 h))) (fun (h : M) => ⟨(d8 h), (e1325 x0 h)⟩) (d8 (op (d8 x0) (i2 x0 x2))) x2 (e1325 x0 (op (d8 x0) (i2 x0 x2)))
  have e1400 : ∀ (x0 x1 : M), (d8 (op (d8 x0) (i2 x0 x1))) = x1 := fun x0 x1 => ((e1399 x0 x1) : (d8 (op (d8 x0) (i2 x0 x1))) = x1)
  obtain ⟨d9, e1421⟩ : ∃ d9 : M → M, ∀ (x0 : M), (d9 x0) = (op (d8 x0) (i2 x0 x0)) := ⟨fun x0 => (op (d8 x0) (i2 x0 x0)), fun x0 => rfl⟩
  have e1422 : ∀ (x0 : M), (op (d8 x0) (i2 x0 x0)) = (d9 x0) := fun x0 => ((e1421 x0).symm : (op (d8 x0) (i2 x0 x0)) = (d9 x0))
  have e1423 : ∀ (x0 : M), (d8 (d9 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d8 h)) (e1421 x0)) : (d8 (d9 x0)) = (d8 (op (d8 x0) (i2 x0 x0)))).trans ((e1400 x0 x0) : (d8 (op (d8 x0) (i2 x0 x0))) = x0))
  have e1449 : ∀ (x0 : M), (i2 (d9 x0) x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (i2 (d9 x0) h)) (e1423 x0).symm) : (i2 (d9 x0) x0) = (i2 (d9 x0) (d8 (d9 x0)))).trans ((e1118 (d9 x0)) : (i2 (d9 x0) (d8 (d9 x0))) = (d8 (d9 x0)))).trans ((e1423 x0) : (d8 (d9 x0)) = x0))
  have e1476 : ∀ (x0 : M), (d9 (i3 x0 x0)) = (i3 x0 x0) := fun x0 => ((((((e1422 (i3 x0 x0)).symm : (d9 (i3 x0 x0)) = (op (d8 (i3 x0 x0)) (i2 (i3 x0 x0) (i3 x0 x0)))).trans ((congrArg (fun (h : M) => (op (d8 (i3 x0 x0)) h)) (e1041 (i3 x0 x0) x0)) : (op (d8 (i3 x0 x0)) (i2 (i3 x0 x0) (i3 x0 x0))) = (op (d8 (i3 x0 x0)) (d1 (i3 x0 x0))))).trans ((congrArg (fun (h : M) => (op (d8 (i3 x0 x0)) h)) (e1213 x0)) : (op (d8 (i3 x0 x0)) (d1 (i3 x0 x0))) = (op (d8 (i3 x0 x0)) (d8 (i3 x0 x0))))).trans ((e41 (d8 (i3 x0 x0))) : (op (d8 (i3 x0 x0)) (d8 (i3 x0 x0))) = (d1 (d8 (i3 x0 x0))))).trans ((e1083 (i3 x0 x0)) : (d1 (d8 (i3 x0 x0))) = (i3 x0 x0)))
  have e1482 : ∀ (x0 : M), (d5 (d9 x0) x0) = (d6 x0 x0) := fun x0 => (((e504 (d9 x0) x0).symm : (d5 (d9 x0) x0) = (d6 (i2 (d9 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d6 h x0)) (e1449 x0)) : (d6 (i2 (d9 x0) x0) x0) = (d6 x0 x0)))
  have e1515 : ∀ (x0 : M), (d8 (i3 x0 x0)) = (i3 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d8 h)) (e1476 x0).symm) : (d8 (i3 x0 x0)) = (d8 (d9 (i3 x0 x0)))).trans ((e1423 (i3 x0 x0)) : (d8 (d9 (i3 x0 x0))) = (i3 x0 x0)))
  have e1528 : ∀ (x0 x1 : M), (d6 (i3 x0 x0) (d8 x1)) = x1 := fun x0 x1 => (((((e1144 (i3 x0 x0) (d8 x1)).symm : (d6 (i3 x0 x0) (d8 x1)) = (d8 (i2 (i3 x0 x0) (d8 x1)))).trans ((e1142 x0 (i2 (i3 x0 x0) (d8 x1))).symm : (d8 (i2 (i3 x0 x0) (d8 x1))) = (op (i3 x0 x0) (i2 (i3 x0 x0) (d8 x1))))).trans ((congrArg (fun (h : M) => (op h (i2 (i3 x0 x0) (d8 x1)))) (e1515 x0).symm) : (op (i3 x0 x0) (i2 (i3 x0 x0) (d8 x1))) = (op (d8 (i3 x0 x0)) (i2 (i3 x0 x0) (d8 x1))))).trans ((e1325 (i3 x0 x0) x1) : (op (d8 (i3 x0 x0)) (i2 (i3 x0 x0) (d8 x1))) = x1))
  have e1532 : ∀ (x0 x1 : M), (i3 (i3 x0 x0) x1) = (d8 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (i3 x0 x0) h)) (e1528 x0 x1).symm) : (i3 (i3 x0 x0) x1) = (i3 (i3 x0 x0) (d6 (i3 x0 x0) (d8 x1)))).trans ((e358 (i3 x0 x0) (d8 x1)) : (i3 (i3 x0 x0) (d6 (i3 x0 x0) (d8 x1))) = (d8 x1)))
  have e1554 : ∀ (x0 : M), (d5 x0 (d8 x0)) = (d8 x0) := fun x0 => ((((congrArg (fun (h : M) => (d5 x0 h)) (e1532 x0 x0).symm) : (d5 x0 (d8 x0)) = (d5 x0 (i3 (i3 x0 x0) x0))).trans ((e165 x0 (i3 x0 x0)) : (d5 x0 (i3 (i3 x0 x0) x0)) = (op (i3 x0 x0) x0))).trans ((e1142 x0 x0) : (op (i3 x0 x0) x0) = (d8 x0)))
  have e1560 : ∀ (x0 : M), (d6 x0 x0) = x0 := fun x0 => (((((e1482 x0).symm : (d6 x0 x0) = (d5 (d9 x0) x0)).trans ((congrArg (fun (h : M) => (d5 (d9 x0) h)) (e1423 x0).symm) : (d5 (d9 x0) x0) = (d5 (d9 x0) (d8 (d9 x0))))).trans ((e1554 (d9 x0)) : (d5 (d9 x0) (d8 (d9 x0))) = (d8 (d9 x0)))).trans ((e1423 x0) : (d8 (d9 x0)) = x0))
  have e1562 : ∀ (x0 : M), (i3 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i3 x0 h)) (e1560 x0).symm) : (i3 x0 x0) = (i3 x0 (d6 x0 x0))).trans ((e358 x0 x0) : (i3 x0 (d6 x0 x0)) = x0))
  have e1581 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e1562 x0).symm : x0 = (i3 x0 x0)).trans ((e1039 x0 x1) : (i3 x0 x0) = (i3 x1 x1))).trans ((e1562 x1) : (i3 x1 x1) = x1))
  intro ua ub
  exact (e1581 ua ua).symm.trans (e1581 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x0 x0))) x2)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

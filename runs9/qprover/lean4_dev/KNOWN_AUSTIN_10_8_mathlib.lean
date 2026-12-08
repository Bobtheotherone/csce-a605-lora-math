import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x0 x0)) (op (op x1 x2) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x0 x0)) (op (op x1 x2) x1)) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) (op (op x0 x2) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op x1 x1)) (op (op x0 x2) x0)) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op c900 (op c900 c900)) (op (op c900 c900) c900))).trans ((congrArg (fun (h : M) => (op (op c900 h) (op (op c900 c900) c900))) s2_4) : (op (op c900 (op c900 c900)) (op (op c900 c900) c900)) = (op (op c900 (op c901 c901)) (op (op c900 c900) c900)))).trans ((s2_3 c900 c901 c900) : (op (op c900 (op c901 c901)) (op (op c900 c900) c900)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) (op (op x0 x2) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op x1 x1)) (op (op x0 x2) x0)) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s4_9 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x0 x2) x0)) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op (op x0 x2) x0))) (s4_6 x1).symm) : (op (op x0 x1) (op (op x0 x2) x0)) = (op (op x0 (op (i1 x1) (i1 x1))) (op (op x0 x2) x0))).trans ((s4_5 x0 (i1 x1) x2) : (op (op x0 (op (i1 x1) (i1 x1))) (op (op x0 x2) x0)) = (i1 x1)))
    have s4_14 : (i1 c900) = (i1 c901) := ((((s4_9 c910 c900 c900).symm : (i1 c900) = (op (op c910 c900) (op (op c910 c900) c910))).trans ((congrArg (fun (h : M) => (op h (op (op c910 c900) c910))) s4_8) : (op (op c910 c900) (op (op c910 c900) c910)) = (op (op c910 c901) (op (op c910 c900) c910)))).trans ((s4_9 c910 c901 c900) : (op (op c910 c901) (op (op c910 c900) c910)) = (i1 c901)))
    have s4_17 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_14) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_14) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_17 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) (op (op x0 x2) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op x1 x1)) (op (op x0 x2) x0)) = x1)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s6_9 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_17 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op h x0))) (s6_10 x0 x2).symm) : (op (op x0 (op x1 x1)) (op x2 x0)) = (op (op x0 (op x1 x1)) (op (op x0 (i2 x2 x0)) x0))).trans ((s6_7 x0 x1 (i2 x2 x0)) : (op (op x0 (op x1 x1)) (op (op x0 (i2 x2 x0)) x0)) = x1))
    have s6_22 : ∀ (x0 : M), (op (op x0 x0) (op x0 x0)) = (i1 x0) := fun x0 => (((s6_9 (op (op x0 x0) (op x0 x0))).symm : (op (op x0 x0) (op x0 x0)) = (i1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (i1 h)) (s6_17 (op x0 x0) x0 (op x0 x0))) : (i1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0)))) = (i1 x0)))
    have s6_23 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x0)) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x2 x0))) (s6_8 x1).symm) : (op (op x0 x1) (op x2 x0)) = (op (op x0 (op (i1 x1) (i1 x1))) (op x2 x0))).trans ((s6_17 x0 (i1 x1) x2) : (op (op x0 (op (i1 x1) (i1 x1))) (op x2 x0)) = (i1 x1)))
    have s6_24 : ∀ (x0 x1 : M), (op (op (i1 x0) (op x1 x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (i1 x0) (op x1 x1)) h)) (s6_8 x0).symm) : (op (op (i1 x0) (op x1 x1)) x0) = (op (op (i1 x0) (op x1 x1)) (op (i1 x0) (i1 x0)))).trans ((s6_17 (i1 x0) x1 (i1 x0)) : (op (op (i1 x0) (op x1 x1)) (op (i1 x0) (i1 x0))) = x1))
    have s6_30 : ∀ (x0 : M), (op x0 x0) = (i1 (i1 x0)) := fun x0 => (((s6_9 (op x0 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (i1 h)) (s6_22 x0)) : (i1 (op (op x0 x0) (op x0 x0))) = (i1 (i1 x0))))
    have s6_44 : ∀ (x0 x1 : M), (op (op (i1 x0) (i1 (i1 x1))) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (i1 x0) h) x0)) (s6_30 x1).symm) : (op (op (i1 x0) (i1 (i1 x1))) x0) = (op (op (i1 x0) (op x1 x1)) x0)).trans ((s6_24 x0 x1) : (op (op (i1 x0) (op x1 x1)) x0) = x1))
    have s6_50 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (s6_44 x0 x2).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (op (op (i1 x0) (i1 (i1 x2))) x0))).trans ((s6_23 x0 x1 (op (i1 x0) (i1 (i1 x2)))) : (op (op x0 x1) (op (op (i1 x0) (i1 (i1 x2))) x0)) = (i1 x1)))
    have s6_51 : ∀ (x0 x1 : M), (i1 x0) = x1 := fun x0 x1 => (((s6_50 x0 x0 (i2 x1 (op x0 x0))).symm : (i1 x0) = (op (op x0 x0) (i2 x1 (op x0 x0)))).trans ((s6_10 (op x0 x0) x1) : (op (op x0 x0) (i2 x1 (op x0 x0))) = x1))
    exact (((s6_51 c900 c900).symm : c900 = (i1 c900)).trans ((s6_51 c900 c901) : (i1 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M, ∀ (x1 : M), (op (op (i3 x1) (i3 x1)) (i3 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j6 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j6 a b h) x1)⟩
  have e7 : ∀ (x0 : M), (i3 (op (op x0 x0) x0)) = x0 := fun x0 => j6 (i3 (op (op x0 x0) x0)) x0 (e6 (op (op x0 x0) x0))
  have e8 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) (op (op x0 x2) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op x1 x1)) (op (op x0 x2) x0)) = x1)
  have e9 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e10 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e14 : ∀ (x0 : M), (i3 (op (op x0 x0) x0)) = x0 := fun x0 => ((e7 x0) : (i3 (op (op x0 x0) x0)) = x0)
  have e19 : ∀ (x1 : M), (op (op (i3 x1) (i3 x1)) (i3 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i3 h)) (fun (h : M) => ⟨(op (op h h) h), (e14 h)⟩) (op (op (i3 x1) (i3 x1)) (i3 x1)) x1 (e14 (i3 x1))
  obtain ⟨d1, e20⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e21 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e20 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e22 : ∀ (x0 : M), (i3 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i3 h)) (e20 x0)) : (i3 (d1 x0)) = (i3 (op (op x0 x0) x0))).trans ((e14 x0) : (i3 (op (op x0 x0) x0)) = x0))
  have e23 : ∀ (x0 : M), (d1 (i3 x0)) = x0 := fun x0 => (((e20 (i3 x0)) : (d1 (i3 x0)) = (op (op (i3 x0) (i3 x0)) (i3 x0))).trans ((e19 x0) : (op (op (i3 x0) (i3 x0)) (i3 x0)) = x0))
  have e27 : ∀ (x0 : M), (op x0 (i1 x0)) = (d1 (i1 x0)) := fun x0 => (((congrArg (fun (h : M) => (op h (i1 x0))) (e9 x0).symm) : (op x0 (i1 x0)) = (op (op (i1 x0) (i1 x0)) (i1 x0))).trans ((e21 (i1 x0)) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = (d1 (i1 x0))))
  have e29 : ∀ (x0 : M), (i2 (d1 (i1 x0)) x0) = (i1 x0) := fun x0 => (((congrArg (fun (h : M) => (i2 h x0)) (e27 x0).symm) : (i2 (d1 (i1 x0)) x0) = (i2 (op x0 (i1 x0)) x0)).trans ((e12 x0 (i1 x0)) : (i2 (op x0 (i1 x0)) x0) = (i1 x0)))
  have e37 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op h x0))) (e11 x0 x2).symm) : (op (op x0 (op x1 x1)) (op x2 x0)) = (op (op x0 (op x1 x1)) (op (op x0 (i2 x2 x0)) x0))).trans ((e8 x0 x1 (i2 x2 x0)) : (op (op x0 (op x1 x1)) (op (op x0 (i2 x2 x0)) x0)) = x1))
  have e40 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) (d1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) h)) (e21 x0).symm) : (op (op x0 (op x1 x1)) (d1 x0)) = (op (op x0 (op x1 x1)) (op (op x0 x0) x0))).trans ((e8 x0 x1 x0) : (op (op x0 (op x1 x1)) (op (op x0 x0) x0)) = x1))
  have e48 : ∀ (x0 x1 : M), (op (op x0 x1) (d1 x0)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) (d1 x0))) (e9 x1).symm) : (op (op x0 x1) (d1 x0)) = (op (op x0 (op (i1 x1) (i1 x1))) (d1 x0))).trans ((e40 x0 (i1 x1)) : (op (op x0 (op (i1 x1) (i1 x1))) (d1 x0)) = (i1 x1)))
  have e56 : ∀ (x0 : M), (op x0 (d1 (i1 x0))) = (i1 (i1 x0)) := fun x0 => (((congrArg (fun (h : M) => (op h (d1 (i1 x0)))) (e9 x0).symm) : (op x0 (d1 (i1 x0))) = (op (op (i1 x0) (i1 x0)) (d1 (i1 x0)))).trans ((e48 (i1 x0) (i1 x0)) : (op (op (i1 x0) (i1 x0)) (d1 (i1 x0))) = (i1 (i1 x0))))
  have e57 : ∀ (x0 x1 : M), (op x0 (d1 x1)) = (i1 (i2 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1))) (e11 x1 x0).symm) : (op x0 (d1 x1)) = (op (op x1 (i2 x0 x1)) (d1 x1))).trans ((e48 x1 (i2 x0 x1)) : (op (op x1 (i2 x0 x1)) (d1 x1)) = (i1 (i2 x0 x1))))
  have e58 : ∀ (x0 x1 : M), (i2 (i1 x0) (op x1 x0)) = (d1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (op x1 x0))) (e48 x1 x0).symm) : (i2 (i1 x0) (op x1 x0)) = (i2 (op (op x1 x0) (d1 x1)) (op x1 x0))).trans ((e12 (op x1 x0) (d1 x1)) : (i2 (op (op x1 x0) (d1 x1)) (op x1 x0)) = (d1 x1)))
  have e65 : ∀ (x0 : M), (i2 (i1 (i1 x0)) x0) = (d1 (i1 x0)) := fun x0 => (((congrArg (fun (h : M) => (i2 h x0)) (e56 x0).symm) : (i2 (i1 (i1 x0)) x0) = (i2 (op x0 (d1 (i1 x0))) x0)).trans ((e12 x0 (d1 (i1 x0))) : (i2 (op x0 (d1 (i1 x0))) x0) = (d1 (i1 x0))))
  have e68 : ∀ (x0 : M), (i1 (i1 (i2 (d1 x0) x0))) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e57 (d1 x0) x0).symm) : (i1 (i1 (i2 (d1 x0) x0))) = (i1 (op (d1 x0) (d1 x0)))).trans ((e10 (d1 x0)) : (i1 (op (d1 x0) (d1 x0))) = (d1 x0)))
  have e69 : ∀ (x0 x1 : M), (i2 (i1 (i2 x0 x1)) x0) = (d1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x0)) (e57 x0 x1).symm) : (i2 (i1 (i2 x0 x1)) x0) = (i2 (op x0 (d1 x1)) x0)).trans ((e12 x0 (d1 x1)) : (i2 (op x0 (d1 x1)) x0) = (d1 x1)))
  have e70 : ∀ (x0 x1 : M), (i1 (i2 x0 (i3 x1))) = (op x0 x1) := fun x0 x1 => (((e57 x0 (i3 x1)).symm : (i1 (i2 x0 (i3 x1))) = (op x0 (d1 (i3 x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e23 x1)) : (op x0 (d1 (i3 x1))) = (op x0 x1)))
  have e86 : ∀ (x0 : M), (i1 (i1 (i2 x0 (i3 x0)))) = x0 := fun x0 => ((((congrArg (fun (h : M) => (i1 (i1 (i2 h (i3 x0))))) (e23 x0).symm) : (i1 (i1 (i2 x0 (i3 x0)))) = (i1 (i1 (i2 (d1 (i3 x0)) (i3 x0))))).trans ((e68 (i3 x0)) : (i1 (i1 (i2 (d1 (i3 x0)) (i3 x0)))) = (d1 (i3 x0)))).trans ((e23 x0) : (d1 (i3 x0)) = x0))
  have e90 : ∀ (x1 : M), (i1 (i2 (i1 x1) (i3 (i1 x1)))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(i1 (i2 h (i3 h))), (e86 h)⟩) (i1 (i2 (i1 x1) (i3 (i1 x1)))) x1 (e86 (i1 x1))
  obtain ⟨d2, e91⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (i1 (i2 x0 (i3 x0))) := ⟨fun x0 => (i1 (i2 x0 (i3 x0))), fun x0 => rfl⟩
  have e93 : ∀ (x0 : M), (i1 (d2 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e91 x0)) : (i1 (d2 x0)) = (i1 (i1 (i2 x0 (i3 x0))))).trans ((e86 x0) : (i1 (i1 (i2 x0 (i3 x0)))) = x0))
  have e94 : ∀ (x0 : M), (d2 (i1 x0)) = x0 := fun x0 => (((e91 (i1 x0)) : (d2 (i1 x0)) = (i1 (i2 (i1 x0) (i3 (i1 x0))))).trans ((e90 x0) : (i1 (i2 (i1 x0) (i3 (i1 x0)))) = x0))
  have e106 : ∀ (x0 : M), (op x0 x0) = (d2 x0) := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e93 x0).symm) : (op x0 x0) = (op x0 (i1 (d2 x0)))).trans ((congrArg (fun (h : M) => (op h (i1 (d2 x0)))) (e93 x0).symm) : (op x0 (i1 (d2 x0))) = (op (i1 (d2 x0)) (i1 (d2 x0))))).trans ((e9 (d2 x0)) : (op (i1 (d2 x0)) (i1 (d2 x0))) = (d2 x0)))
  have e109 : ∀ (x0 : M), (i2 (d1 x0) (d2 x0)) = x0 := fun x0 => ((((congrArg (fun (h : M) => (i2 (d1 h) (d2 x0))) (e93 x0).symm) : (i2 (d1 x0) (d2 x0)) = (i2 (d1 (i1 (d2 x0))) (d2 x0))).trans ((e29 (d2 x0)) : (i2 (d1 (i1 (d2 x0))) (d2 x0)) = (i1 (d2 x0)))).trans ((e93 x0) : (i1 (d2 x0)) = x0))
  have e110 : ∀ (x0 x1 : M), (i2 x0 (op x1 (d2 x0))) = (d1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (op x1 (d2 x0)))) (e93 x0).symm) : (i2 x0 (op x1 (d2 x0))) = (i2 (i1 (d2 x0)) (op x1 (d2 x0)))).trans ((e58 (d2 x0) x1) : (i2 (i1 (d2 x0)) (op x1 (d2 x0))) = (d1 x1)))
  have e111 : ∀ (x0 : M), (i2 (i1 x0) (d2 x0)) = (d1 x0) := fun x0 => ((((congrArg (fun (h : M) => (i2 (i1 h) (d2 x0))) (e93 x0).symm) : (i2 (i1 x0) (d2 x0)) = (i2 (i1 (i1 (d2 x0))) (d2 x0))).trans ((e65 (d2 x0)) : (i2 (i1 (i1 (d2 x0))) (d2 x0)) = (d1 (i1 (d2 x0))))).trans ((congrArg (fun (h : M) => (d1 h)) (e93 x0)) : (d1 (i1 (d2 x0))) = (d1 x0)))
  have e128 : ∀ (x0 : M), (i2 x0 (d2 (i3 x0))) = (i3 x0) := fun x0 => (((congrArg (fun (h : M) => (i2 h (d2 (i3 x0)))) (e23 x0).symm) : (i2 x0 (d2 (i3 x0))) = (i2 (d1 (i3 x0)) (d2 (i3 x0)))).trans ((e109 (i3 x0)) : (i2 (d1 (i3 x0)) (d2 (i3 x0))) = (i3 x0)))
  have e138 : ∀ (x0 : M), (i2 (i1 (i3 x0)) x0) = (d1 (d2 (i3 x0))) := fun x0 => (((congrArg (fun (h : M) => (i2 (i1 h) x0)) (e128 x0).symm) : (i2 (i1 (i3 x0)) x0) = (i2 (i1 (i2 x0 (d2 (i3 x0)))) x0)).trans ((e69 x0 (d2 (i3 x0))) : (i2 (i1 (i2 x0 (d2 (i3 x0)))) x0) = (d1 (d2 (i3 x0)))))
  have e145 : ∀ (x0 x1 : M), (i2 x0 (i3 x1)) = (d2 (op x0 x1)) := fun x0 x1 => (((e94 (i2 x0 (i3 x1))).symm : (i2 x0 (i3 x1)) = (d2 (i1 (i2 x0 (i3 x1))))).trans ((congrArg (fun (h : M) => (d2 h)) (e70 x0 x1)) : (d2 (i1 (i2 x0 (i3 x1)))) = (d2 (op x0 x1))))
  have e163 : ∀ (x0 x1 : M), (op (i3 x0) (d2 (op x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (i3 x0) h)) (e145 x1 x0).symm) : (op (i3 x0) (d2 (op x1 x0))) = (op (i3 x0) (i2 x1 (i3 x0)))).trans ((e11 (i3 x0) x1) : (op (i3 x0) (i2 x1 (i3 x0))) = x1))
  have e169 : ∀ (x0 x1 : M), (op (i3 (i2 x0 x1)) (d2 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (i3 (i2 x0 x1)) (d2 h))) (e11 x1 x0).symm) : (op (i3 (i2 x0 x1)) (d2 x0)) = (op (i3 (i2 x0 x1)) (d2 (op x1 (i2 x0 x1))))).trans ((e163 (i2 x0 x1) x1) : (op (i3 (i2 x0 x1)) (d2 (op x1 (i2 x0 x1)))) = x1))
  have e178 : ∀ (x0 x1 : M), (op (i3 (i2 (i1 x0) x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (i3 (i2 (i1 x0) x1)) h)) (e94 x0).symm) : (op (i3 (i2 (i1 x0) x1)) x0) = (op (i3 (i2 (i1 x0) x1)) (d2 (i1 x0)))).trans ((e169 (i1 x0) x1) : (op (i3 (i2 (i1 x0) x1)) (d2 (i1 x0))) = x1))
  have e214 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1)) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x2 x0))) (e106 x1).symm) : (op (op x0 (d2 x1)) (op x2 x0)) = (op (op x0 (op x1 x1)) (op x2 x0))).trans ((e37 x0 x1 x2) : (op (op x0 (op x1 x1)) (op x2 x0)) = x1))
  have e220 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x1) := fun x0 x1 => ((((e12 (op x1 (d2 x0)) (op x0 x1)).symm : (op x0 x1) = (i2 (op (op x1 (d2 x0)) (op x0 x1)) (op x1 (d2 x0)))).trans ((congrArg (fun (h : M) => (i2 h (op x1 (d2 x0)))) (e214 x1 x0 x0)) : (i2 (op (op x1 (d2 x0)) (op x0 x1)) (op x1 (d2 x0))) = (i2 x0 (op x1 (d2 x0))))).trans ((e110 x0 x1) : (i2 x0 (op x1 (d2 x0))) = (d1 x1)))
  have e247 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (d2 x1)) h)) (e178 x0 x2).symm) : (op (op x0 (d2 x1)) x2) = (op (op x0 (d2 x1)) (op (i3 (i2 (i1 x0) x2)) x0))).trans ((e214 x0 x1 (i3 (i2 (i1 x0) x2))) : (op (op x0 (d2 x1)) (op (i3 (i2 (i1 x0) x2)) x0)) = x1))
  have e338 : ∀ (x0 : M), (d1 x0) = (d2 x0) := fun x0 => (((e220 x0 x0).symm : (d1 x0) = (op x0 x0)).trans ((e106 x0) : (op x0 x0) = (d2 x0)))
  have e339 : ∀ (x0 : M), (i3 (d2 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i3 h)) (e338 x0).symm) : (i3 (d2 x0)) = (i3 (d1 x0))).trans ((e22 x0) : (i3 (d1 x0)) = x0))
  have e340 : ∀ (x1 : M), (d2 (i3 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i3 h)) (fun (h : M) => ⟨(d2 h), (e339 h)⟩) (d2 (i3 x1)) x1 (e339 (i3 x1))
  have e341 : ∀ (x0 : M), (d2 (i3 x0)) = x0 := fun x0 => ((e340 x0) : (d2 (i3 x0)) = x0)
  have e348 : ∀ (x0 : M), (d2 x0) = x0 := fun x0 => ((((((((e338 x0).symm : (d2 x0) = (d1 x0)).trans ((congrArg (fun (h : M) => (d1 h)) (e341 x0).symm) : (d1 x0) = (d1 (d2 (i3 x0))))).trans ((e138 x0).symm : (d1 (d2 (i3 x0))) = (i2 (i1 (i3 x0)) x0))).trans ((congrArg (fun (h : M) => (i2 (i1 (i3 x0)) h)) (e341 x0).symm) : (i2 (i1 (i3 x0)) x0) = (i2 (i1 (i3 x0)) (d2 (i3 x0))))).trans ((e111 (i3 x0)) : (i2 (i1 (i3 x0)) (d2 (i3 x0))) = (d1 (i3 x0)))).trans ((e338 (i3 x0)) : (d1 (i3 x0)) = (d2 (i3 x0)))).trans ((e341 x0) : (d2 (i3 x0)) = x0))
  have e354 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((((((e348 x0).symm : x0 = (d2 x0)).trans ((e338 x0).symm : (d2 x0) = (d1 x0))).trans ((e220 x1 x0).symm : (d1 x0) = (op x1 x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e348 x1).symm) : (op x1 x0) = (op (d2 x1) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e338 x1).symm) : (op (d2 x1) x0) = (op (d1 x1) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e220 x0 x1).symm) : (op (d1 x1) x0) = (op (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (e348 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (d2 x1)) x0))).trans ((e247 x0 x1 x0) : (op (op x0 (d2 x1)) x0) = x1))
  intro ua ub
  exact (e354 ua ua).symm.trans (e354 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x0 x0)) (op (op x1 x2) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

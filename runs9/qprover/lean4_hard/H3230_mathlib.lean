import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x0 x2)) (op x0 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x0 x2)) (op x0 x0)) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) (op x1 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 (op x1 x2)) (op x1 x1)) x0) x0) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op c900 (op c900 c900)) (op c900 c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op c900 h) (op c900 c900)) c900) c900)) s2_4) : (op (op (op (op c900 (op c900 c900)) (op c900 c900)) c900) c900) = (op (op (op (op c900 (op c901 c901)) (op c900 c900)) c900) c900))).trans ((congrArg (fun (h : M) => (op (op (op (op c900 (op c901 c901)) h) c900) c900)) s2_4) : (op (op (op (op c900 (op c901 c901)) (op c900 c900)) c900) c900) = (op (op (op (op c900 (op c901 c901)) (op c901 c901)) c900) c900))).trans ((s2_3 c900 c901 c901) : (op (op (op (op c900 (op c901 c901)) (op c901 c901)) c900) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) (op x1 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 (op x1 x2)) (op x1 x1)) x0) x0) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_9 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x1) x0) x0) = (i1 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op (op x0 x1) h) x0) x0)) (s4_6 x1).symm) : (op (op (op (op x0 x1) x1) x0) x0) = (op (op (op (op x0 x1) (op (i1 x1) (i1 x1))) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op (op x0 h) (op (i1 x1) (i1 x1))) x0) x0)) (s4_6 x1).symm) : (op (op (op (op x0 x1) (op (i1 x1) (i1 x1))) x0) x0) = (op (op (op (op x0 (op (i1 x1) (i1 x1))) (op (i1 x1) (i1 x1))) x0) x0))).trans ((s4_5 x0 (i1 x1) (i1 x1)) : (op (op (op (op x0 (op (i1 x1) (i1 x1))) (op (i1 x1) (i1 x1))) x0) x0) = (i1 x1)))
    have s4_21 : ∀ (x0 x1 : M), (op (op (i1 x0) (op (op x1 x0) x0)) (op (op x1 x0) x0)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (op (op x1 x0) x0)) (op (op x1 x0) x0))) (s4_9 x1 x0).symm) : (op (op (i1 x0) (op (op x1 x0) x0)) (op (op x1 x0) x0)) = (op (op (op (op (op (op x1 x0) x0) x1) x1) (op (op x1 x0) x0)) (op (op x1 x0) x0))).trans ((s4_9 (op (op x1 x0) x0) x1) : (op (op (op (op (op (op x1 x0) x0) x1) x1) (op (op x1 x0) x0)) (op (op x1 x0) x0)) = (i1 x1)))
    have s4_45 : (i1 c900) = (i1 c901) := (((((s4_21 c910 c900).symm : (i1 c900) = (op (op (i1 c910) (op (op c900 c910) c910)) (op (op c900 c910) c910))).trans ((congrArg (fun (h : M) => (op (op (i1 c910) (op h c910)) (op (op c900 c910) c910))) s4_8) : (op (op (i1 c910) (op (op c900 c910) c910)) (op (op c900 c910) c910)) = (op (op (i1 c910) (op (op c901 c910) c910)) (op (op c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c910) (op (op c901 c910) c910)) (op h c910))) s4_8) : (op (op (i1 c910) (op (op c901 c910) c910)) (op (op c900 c910) c910)) = (op (op (i1 c910) (op (op c901 c910) c910)) (op (op c901 c910) c910)))).trans ((s4_21 c910 c901) : (op (op (i1 c910) (op (op c901 c910) c910)) (op (op c901 c910) c910)) = (i1 c901)))
    have s4_63 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_45) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_45) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_63 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 x1) x1) x0 (e4 x1 (op x0 x1))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c900) = (op (op c910 c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) (op x1 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 (op x1 x2)) (op x1 x1)) x0) x0) = x1)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s6_12 : (op (op c910 c900) c900) = (op (op c910 c901) c901) := (hyp : (op (op c910 c900) c900) = (op (op c910 c901) c901))
    have s6_15 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x1) x0) x0) = (i1 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op (op x0 x1) h) x0) x0)) (s6_8 x1).symm) : (op (op (op (op x0 x1) x1) x0) x0) = (op (op (op (op x0 x1) (op (i1 x1) (i1 x1))) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op (op x0 h) (op (i1 x1) (i1 x1))) x0) x0)) (s6_8 x1).symm) : (op (op (op (op x0 x1) (op (i1 x1) (i1 x1))) x0) x0) = (op (op (op (op x0 (op (i1 x1) (i1 x1))) (op (i1 x1) (i1 x1))) x0) x0))).trans ((s6_7 x0 (i1 x1) (i1 x1)) : (op (op (op (op x0 (op (i1 x1) (i1 x1))) (op (i1 x1) (i1 x1))) x0) x0) = (i1 x1)))
    have s6_26 : (i1 c900) = (i1 c901) := ((((s6_15 c910 c900).symm : (i1 c900) = (op (op (op (op c910 c900) c900) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s6_12) : (op (op (op (op c910 c900) c900) c910) c910) = (op (op (op (op c910 c901) c901) c910) c910))).trans ((s6_15 c910 c901) : (op (op (op (op c910 c901) c901) c910) c910) = (i1 c901)))
    have s6_35 : c900 = c901 := (((((s6_8 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s6_26) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s6_26) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s6_8 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s6_35 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i3 x2 x1)) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x1 x0) x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x1 x0) x0) x1) x0 (e6 x1 (op (op x1 x0) x0))
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) (op x1 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 (op x1 x2)) (op x1 x1)) x0) x0) = x1)
  have e10 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e11 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 x1) x1) = x0)
  have e13 : ∀ (x0 x1 : M), (op (op x0 (i3 x1 x0)) (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 (i3 x1 x0)) (i3 x1 x0)) = x1)
  have e14 : ∀ (x0 x1 : M), (i3 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op (op x0 x1) x1) x0) = x1)
  have e21 : ∀ (x0 x1 : M), (i3 (op x0 x1) (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op h x1) (i2 x0 x1))) (e11 x0 x1).symm) : (i3 (op x0 x1) (i2 x0 x1)) = (i3 (op (op (i2 x0 x1) x1) x1) (i2 x0 x1))).trans ((e14 (i2 x0 x1) x1) : (i3 (op (op (i2 x0 x1) x1) x1) (i2 x0 x1)) = x1))
  have e23 : ∀ (x0 x1 : M), (i3 x0 (i2 (i2 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (i2 (i2 x0 x1) x1))) (e11 x0 x1).symm) : (i3 x0 (i2 (i2 x0 x1) x1)) = (i3 (op (i2 x0 x1) x1) (i2 (i2 x0 x1) x1))).trans ((e21 (i2 x0 x1) x1) : (i3 (op (i2 x0 x1) x1) (i2 (i2 x0 x1) x1)) = x1))
  have e29 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op (op x3 x0) x2)) (op (op x3 x0) (op x3 x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op h x2)) (op h h)) x0), (e8 x0 h x2)⟩) (op (op (op x0 (op (op x3 x0) x2)) (op (op x3 x0) (op x3 x0))) x0) x3 (e8 x0 (op x3 x0) x2)
  obtain ⟨d1, e30⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x0 x0)) (op x0 x0)) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x0 x0)) (op x0 x0)) x1), fun x0 x1 => rfl⟩
  have e32 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e30 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 (op x0 x0)) (op x0 x0)) x1) x1)).trans ((e8 x1 x0 x0) : (op (op (op (op x1 (op x0 x0)) (op x0 x0)) x1) x1) = x0))
  have e33 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e30 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 (op (op x0 x1) (op x0 x1))) (op (op x0 x1) (op x0 x1))) x1)).trans ((e29 x1 (op x0 x1) x0) : (op (op (op x1 (op (op x0 x1) (op x0 x1))) (op (op x0 x1) (op x0 x1))) x1) = x0))
  have e35 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op (op x3 x0) x0) x2)) (op (op (op x3 x0) x0) (op (op x3 x0) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op x0 (op h x2)) (op h h)), (e8 x0 h x2)⟩) (op (op x0 (op (op (op x3 x0) x0) x2)) (op (op (op x3 x0) x0) (op (op x3 x0) x0))) x3 (e8 x0 (op (op x3 x0) x0) x2)
  obtain ⟨d2, e36⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 x0)) (op x0 x0)) := ⟨fun x0 x1 => (op (op x1 (op x0 x0)) (op x0 x0)), fun x0 x1 => rfl⟩
  have e37 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) (op x1 x1)) = (d2 x1 x0) := fun x0 x1 => ((e36 x1 x0).symm : (op (op x0 (op x1 x1)) (op x1 x1)) = (d2 x1 x0))
  have e38 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e36 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op x1 (op x0 x0)) (op x0 x0)) x1) x1)).trans ((e8 x1 x0 x0) : (op (op (op (op x1 (op x0 x0)) (op x0 x0)) x1) x1) = x0))
  have e39 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e36 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op x1 (op (op (op x0 x1) x1) (op (op x0 x1) x1))) (op (op (op x0 x1) x1) (op (op x0 x1) x1)))).trans ((e35 x1 (op (op x0 x1) x1) x0) : (op (op x1 (op (op (op x0 x1) x1) (op (op x0 x1) x1))) (op (op (op x0 x1) x1) (op (op x0 x1) x1))) = x0))
  have e46 : ∀ (x0 x1 x2 : M), (i3 x0 (op (op x1 (op x0 x2)) (op x0 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (op (op x1 (op x0 x2)) (op x0 x0)))) (e8 x1 x0 x2).symm) : (i3 x0 (op (op x1 (op x0 x2)) (op x0 x0))) = (i3 (op (op (op (op x1 (op x0 x2)) (op x0 x0)) x1) x1) (op (op x1 (op x0 x2)) (op x0 x0)))).trans ((e14 (op (op x1 (op x0 x2)) (op x0 x0)) x1) : (i3 (op (op (op (op x1 (op x0 x2)) (op x0 x0)) x1) x1) (op (op x1 (op x0 x2)) (op x0 x0))) = x1))
  have e53 : ∀ (x0 x1 : M), (i2 x0 x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e32 x0 x1).symm) : (i2 x0 x1) = (i2 (op (d1 x0 x1) x1) x1)).trans ((e12 (d1 x0 x1) x1) : (i2 (op (d1 x0 x1) x1) x1) = (d1 x0 x1)))
  have e67 : ∀ (x0 x1 : M), (i3 x0 (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (d2 x0 x1))) (e38 x0 x1).symm) : (i3 x0 (d2 x0 x1)) = (i3 (op (op (d2 x0 x1) x1) x1) (d2 x0 x1))).trans ((e14 (d2 x0 x1) x1) : (i3 (op (op (d2 x0 x1) x1) x1) (d2 x0 x1)) = x1))
  have e72 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e33 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e38 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e76 : ∀ (x0 x1 : M), (d2 x0 (i3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i3 x0 x1))) (e13 x1 x0).symm) : (d2 x0 (i3 x0 x1)) = (d2 (op (op x1 (i3 x0 x1)) (i3 x0 x1)) (i3 x0 x1))).trans ((e39 x1 (i3 x0 x1)) : (d2 (op (op x1 (i3 x0 x1)) (i3 x0 x1)) (i3 x0 x1)) = x1))
  have e80 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e32 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e39 (d1 x0 x1) x1) : (d2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e93 : ∀ (x0 x1 : M), (op x0 x0) = (i3 (d2 x0 x1) x1) := fun x0 x1 => (((e14 x1 (op x0 x0)).symm : (op x0 x0) = (i3 (op (op x1 (op x0 x0)) (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e37 x1 x0)) : (i3 (op (op x1 (op x0 x0)) (op x0 x0)) x1) = (i3 (d2 x0 x1) x1)))
  have e111 : ∀ (x0 x1 : M), (i3 x0 (d1 (d1 x0 x1) x1)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (i3 x0 h)) (e53 (d1 x0 x1) x1).symm) : (i3 x0 (d1 (d1 x0 x1) x1)) = (i3 x0 (i2 (d1 x0 x1) x1))).trans ((congrArg (fun (h : M) => (i3 x0 (i2 h x1))) (e53 x0 x1).symm) : (i3 x0 (i2 (d1 x0 x1) x1)) = (i3 x0 (i2 (i2 x0 x1) x1)))).trans ((e23 x0 x1) : (i3 x0 (i2 (i2 x0 x1) x1)) = x1))
  have e115 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((e76 x0 (d1 (d1 x0 x1) x1)).symm : (d1 (d1 x0 x1) x1) = (d2 x0 (i3 x0 (d1 (d1 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e111 x0 x1)) : (d2 x0 (i3 x0 (d1 (d1 x0 x1) x1))) = (d2 x0 x1)))
  have e123 : ∀ (x0 x1 : M), (i1 (i3 (d2 x0 x1) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e93 x0 x1).symm) : (i1 (i3 (d2 x0 x1) x1)) = (i1 (op x0 x0))).trans ((e10 x0) : (i1 (op x0 x0)) = x0))
  have e141 : ∀ (x1 x2 : M), (i3 (d2 (i1 x2) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(i3 (d2 h x1) x1), (e123 h x1)⟩) (i3 (d2 (i1 x2) x1) x1) x2 (e123 (i1 x2) x1)
  obtain ⟨d3, e142⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (i3 (d2 x0 x0) x0) := ⟨fun x0 => (i3 (d2 x0 x0) x0), fun x0 => rfl⟩
  have e143 : ∀ (x0 : M), (op x0 x0) = (d3 x0) := fun x0 => (((e93 x0 x0) : (op x0 x0) = (i3 (d2 x0 x0) x0)).trans ((e142 x0).symm : (i3 (d2 x0 x0) x0) = (d3 x0)))
  have e145 : ∀ (x0 : M), (d3 (i1 x0)) = x0 := fun x0 => (((e142 (i1 x0)) : (d3 (i1 x0)) = (i3 (d2 (i1 x0) (i1 x0)) (i1 x0))).trans ((e141 (i1 x0) x0) : (i3 (d2 (i1 x0) (i1 x0)) (i1 x0)) = x0))
  have e148 : ∀ (x0 x1 : M), (i1 (i3 x0 (i3 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (i3 h (i3 x1 x0)))) (e76 x1 x0).symm) : (i1 (i3 x0 (i3 x1 x0))) = (i1 (i3 (d2 x1 (i3 x1 x0)) (i3 x1 x0)))).trans ((e123 x1 (i3 x1 x0)) : (i1 (i3 (d2 x1 (i3 x1 x0)) (i3 x1 x0))) = x1))
  have e154 : ∀ (x0 x1 : M), (i3 (d2 x0 x1) x1) = (d3 x0) := fun x0 x1 => (((e145 (i3 (d2 x0 x1) x1)).symm : (i3 (d2 x0 x1) x1) = (d3 (i1 (i3 (d2 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d3 h)) (e123 x0 x1)) : (d3 (i1 (i3 (d2 x0 x1) x1))) = (d3 x0)))
  have e175 : ∀ (x0 x1 : M), (i3 x0 (i3 x1 x0)) = (d3 x1) := fun x0 x1 => (((e145 (i3 x0 (i3 x1 x0))).symm : (i3 x0 (i3 x1 x0)) = (d3 (i1 (i3 x0 (i3 x1 x0))))).trans ((congrArg (fun (h : M) => (d3 h)) (e148 x0 x1)) : (d3 (i1 (i3 x0 (i3 x1 x0)))) = (d3 x1)))
  have e181 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d3 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (d2 x0 x1) h)) (e154 x0 x1).symm) : (d2 (d2 x0 x1) (d3 x0)) = (d2 (d2 x0 x1) (i3 (d2 x0 x1) x1))).trans ((e76 (d2 x0 x1) x1) : (d2 (d2 x0 x1) (i3 (d2 x0 x1) x1)) = x1))
  have e215 : ∀ (x0 x1 : M), (d2 x0 (d3 x1)) = (i3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e175 x0 x1).symm) : (d2 x0 (d3 x1)) = (d2 x0 (i3 x0 (i3 x1 x0)))).trans ((e76 x0 (i3 x1 x0)) : (d2 x0 (i3 x0 (i3 x1 x0))) = (i3 x1 x0)))
  have e219 : ∀ (x0 x1 : M), (i3 x0 (d3 x1)) = (d3 (d2 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 x0 h)) (e154 x1 x0).symm) : (i3 x0 (d3 x1)) = (i3 x0 (i3 (d2 x1 x0) x0))).trans ((e175 x0 (d2 x1 x0)) : (i3 x0 (i3 (d2 x1 x0) x0)) = (d3 (d2 x1 x0))))
  have e222 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) (d3 x0)) = (op x1 (d3 x0)) := fun x0 x1 => (((e72 (d2 x0 x1) (d3 x0)).symm : (d1 (d2 x0 x1) (d3 x0)) = (op (d2 (d2 x0 x1) (d3 x0)) (d3 x0))).trans ((congrArg (fun (h : M) => (op h (d3 x0))) (e181 x0 x1)) : (op (d2 (d2 x0 x1) (d3 x0)) (d3 x0)) = (op x1 (d3 x0))))
  have e237 : ∀ (x0 x1 : M), (i3 x0 (op x1 (d3 x0))) = (d1 x1 (d3 x0)) := fun x0 x1 => (((e215 (op x1 (d3 x0)) x0).symm : (i3 x0 (op x1 (d3 x0))) = (d2 (op x1 (d3 x0)) (d3 x0))).trans ((e80 x1 (d3 x0)) : (d2 (op x1 (d3 x0)) (d3 x0)) = (d1 x1 (d3 x0))))
  have e814 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 x2)) (d3 x1)) = x0 := fun x0 x1 x2 => ((((e237 x1 (op x0 (op x1 x2))).symm : (d1 (op x0 (op x1 x2)) (d3 x1)) = (i3 x1 (op (op x0 (op x1 x2)) (d3 x1)))).trans ((congrArg (fun (h : M) => (i3 x1 (op (op x0 (op x1 x2)) h))) (e143 x1).symm) : (i3 x1 (op (op x0 (op x1 x2)) (d3 x1))) = (i3 x1 (op (op x0 (op x1 x2)) (op x1 x1))))).trans ((e46 x1 x0 x2) : (i3 x1 (op (op x0 (op x1 x2)) (op x1 x1))) = x0))
  have e817 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x2)) = (d1 x0 (d3 x1)) := fun x0 x1 x2 => (((e814 (d1 x0 (op x1 x2)) x1 x2).symm : (d1 x0 (op x1 x2)) = (d1 (op (d1 x0 (op x1 x2)) (op x1 x2)) (d3 x1))).trans ((congrArg (fun (h : M) => (d1 h (d3 x1))) (e32 x0 (op x1 x2))) : (d1 (op (d1 x0 (op x1 x2)) (op x1 x2)) (d3 x1)) = (d1 x0 (d3 x1))))
  have e896 : ∀ (x0 x1 x2 : M), (d2 x0 (op x1 x2)) = (i3 x1 x0) := fun x0 x1 x2 => ((((((e115 x0 (op x1 x2)).symm : (d2 x0 (op x1 x2)) = (d1 (d1 x0 (op x1 x2)) (op x1 x2))).trans ((e817 (d1 x0 (op x1 x2)) x1 x2) : (d1 (d1 x0 (op x1 x2)) (op x1 x2)) = (d1 (d1 x0 (op x1 x2)) (d3 x1)))).trans ((congrArg (fun (h : M) => (d1 h (d3 x1))) (e817 x0 x1 x2)) : (d1 (d1 x0 (op x1 x2)) (d3 x1)) = (d1 (d1 x0 (d3 x1)) (d3 x1)))).trans ((e115 x0 (d3 x1)) : (d1 (d1 x0 (d3 x1)) (d3 x1)) = (d2 x0 (d3 x1)))).trans ((e215 x0 x1) : (d2 x0 (d3 x1)) = (i3 x1 x0)))
  have e927 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x0) := fun x0 x1 => ((((e67 x0 (op x0 x1)).symm : (op x0 x1) = (i3 x0 (d2 x0 (op x0 x1)))).trans ((congrArg (fun (h : M) => (i3 x0 h)) (e896 x0 x0 x1)) : (i3 x0 (d2 x0 (op x0 x1))) = (i3 x0 (i3 x0 x0)))).trans ((e175 x0 x0) : (i3 x0 (i3 x0 x0)) = (d3 x0)))
  have e956 : ∀ (x0 x1 : M), (d3 (d1 x0 x1)) = x0 := fun x0 x1 => (((e927 (d1 x0 x1) x1).symm : (d3 (d1 x0 x1)) = (op (d1 x0 x1) x1)).trans ((e32 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e975 : ∀ (x0 x1 : M), (d2 x0 x1) = (d3 (d3 x1)) := fun x0 x1 => ((((e956 (d2 x0 x1) (d3 x0)).symm : (d2 x0 x1) = (d3 (d1 (d2 x0 x1) (d3 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e222 x0 x1)) : (d3 (d1 (d2 x0 x1) (d3 x0))) = (d3 (op x1 (d3 x0))))).trans ((congrArg (fun (h : M) => (d3 h)) (e927 x1 (d3 x0))) : (d3 (op x1 (d3 x0))) = (d3 (d3 x1))))
  have e996 : ∀ (x0 x1 : M), (d3 (d3 (d3 x0))) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (d3 h)) (e975 (d3 x1) x0).symm) : (d3 (d3 (d3 x0))) = (d3 (d2 (d3 x1) x0))).trans ((e219 x0 (d3 x1)).symm : (d3 (d2 (d3 x1) x0)) = (i3 x0 (d3 (d3 x1))))).trans ((congrArg (fun (h : M) => (i3 x0 h)) (e975 x0 x1).symm) : (i3 x0 (d3 (d3 x1))) = (i3 x0 (d2 x0 x1)))).trans ((e67 x0 x1) : (i3 x0 (d2 x0 x1)) = x1))
  intro ua ub
  exact (e996 ua ua).symm.trans (e996 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x0 x2)) (op x0 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

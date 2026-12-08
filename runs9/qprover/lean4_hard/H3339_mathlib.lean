import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op x2 (op x3 x0)))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op x2 (op x3 x0)))) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op x2 (op x3 x1)))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op x2 (op x3 x1)))) x0) x0) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := (((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op c900 (op (op c900 c900) (op c900 (op c900 c900)))) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op (op c900 c900) (op c900 h))) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 c900) (op c900 (op c900 c900)))) c900) c900) = (op (op (op c900 (op (op c900 c900) (op c900 (op c901 c901)))) c900) c900))).trans ((congrArg (fun (h : M) => (op (op (op c900 (op h (op c900 (op c901 c901)))) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 c900) (op c900 (op c901 c901)))) c900) c900) = (op (op (op c900 (op (op c901 c901) (op c900 (op c901 c901)))) c900) c900))).trans ((s2_3 c900 c901 c900 c901) : (op (op (op c900 (op (op c901 c901) (op c900 (op c901 c901)))) c900) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op x2 (op x3 x1)))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op x2 (op x3 x1)))) x0) x0) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x1) h)) x0) x0)) (s4_5 (op x0 x1) x2 x0 x0).symm) : (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = (op (op (op x0 (op (op x1 x1) (op (op (op (op x0 x1) (op (op x2 x2) (op x0 (op x0 x2)))) (op x0 x1)) (op x0 x1)))) x0) x0)).trans ((s4_5 x0 x1 (op (op (op x0 x1) (op (op x2 x2) (op x0 (op x0 x2)))) (op x0 x1)) x0) : (op (op (op x0 (op (op x1 x1) (op (op (op (op x0 x1) (op (op x2 x2) (op x0 (op x0 x2)))) (op x0 x1)) (op x0 x1)))) x0) x0) = x1))
    have s4_13 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x0) x0) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op h x2)) x0) x0)) (s4_6 x1).symm) : (op (op (op x0 (op x1 x2)) x0) x0) = (op (op (op x0 (op (op (i1 x1) (i1 x1)) x2)) x0) x0)).trans ((s4_11 x0 (i1 x1) x2) : (op (op (op x0 (op (op (i1 x1) (i1 x1)) x2)) x0) x0) = (i1 x1)))
    have s4_16 : (i1 c900) = (i1 c901) := ((((s4_13 c900 c900 c910).symm : (i1 c900) = (op (op (op c900 (op c900 c910)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 h) c900) c900)) s4_8) : (op (op (op c900 (op c900 c910)) c900) c900) = (op (op (op c900 (op c901 c910)) c900) c900))).trans ((s4_13 c900 c901 c910) : (op (op (op c900 (op c901 c910)) c900) c900) = (i1 c901)))
    have s4_19 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_16) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_16) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_19 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 x1) x1) x0 (e4 x1 (op x0 x1))
  have j6 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op x2 (op x3 x1)))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op x2 (op x3 x1)))) x0) x0) = x1)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
    have s6_12 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s6_18 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x1) h)) x0) x0)) (s6_10 x2 (op x0 x1)).symm) : (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = (op (op (op x0 (op (op x1 x1) (op (i2 x2 (op x0 x1)) (op x0 x1)))) x0) x0)).trans ((s6_7 x0 x1 (i2 x2 (op x0 x1)) x0) : (op (op (op x0 (op (op x1 x1) (op (i2 x2 (op x0 x1)) (op x0 x1)))) x0) x0) = x1))
    have s6_22 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x0) x0) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op h x2)) x0) x0)) (s6_8 x1).symm) : (op (op (op x0 (op x1 x2)) x0) x0) = (op (op (op x0 (op (op (i1 x1) (i1 x1)) x2)) x0) x0)).trans ((s6_18 x0 (i1 x1) x2) : (op (op (op x0 (op (op (i1 x1) (i1 x1)) x2)) x0) x0) = (i1 x1)))
    have s6_26 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (i1 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (s6_8 x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (i1 x1) (i1 x1))) x0) x0)).trans ((s6_22 x0 (i1 x1) (i1 x1)) : (op (op (op x0 (op (i1 x1) (i1 x1))) x0) x0) = (i1 (i1 x1))))
    have s6_35 : (i1 (i1 c900)) = (i1 (i1 c901)) := ((((s6_26 c910 c900).symm : (i1 (i1 c900)) = (op (op (op c910 c900) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s6_12) : (op (op (op c910 c900) c910) c910) = (op (op (op c910 c901) c910) c910))).trans ((s6_26 c910 c901) : (op (op (op c910 c901) c910) c910) = (i1 (i1 c901))))
    have s6_37 : (i1 c900) = (i1 c901) := (((((s6_8 (i1 c900)).symm : (i1 c900) = (op (i1 (i1 c900)) (i1 (i1 c900)))).trans ((congrArg (fun (h : M) => (op h (i1 (i1 c900)))) s6_35) : (op (i1 (i1 c900)) (i1 (i1 c900))) = (op (i1 (i1 c901)) (i1 (i1 c900))))).trans ((congrArg (fun (h : M) => (op (i1 (i1 c901)) h)) s6_35) : (op (i1 (i1 c901)) (i1 (i1 c900))) = (op (i1 (i1 c901)) (i1 (i1 c901))))).trans ((s6_8 (i1 c901)) : (op (i1 (i1 c901)) (i1 (i1 c901))) = (i1 c901)))
    have s6_39 : c900 = c901 := (((((s6_8 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s6_37) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s6_37) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s6_8 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s6_39 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x1 x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x1 x0) x1) x0 (e6 x1 (op x1 x0))
  have e14 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op x2 (op x3 x1)))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op x2 (op x3 x1)))) x0) x0) = x1)
  have e15 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e16 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e17 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  have e18 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 x1) x1) = x0)
  have e19 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
  have e20 : ∀ (x0 x1 : M), (i3 (op x0 x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op x0 x1) x0) = x1)
  have e34 : ∀ (x0 : M), (i3 x0 (i1 x0)) = (i1 x0) := fun x0 => (((congrArg (fun (h : M) => (i3 h (i1 x0))) (e15 x0).symm) : (i3 x0 (i1 x0)) = (i3 (op (i1 x0) (i1 x0)) (i1 x0))).trans ((e20 (i1 x0) (i1 x0)) : (i3 (op (i1 x0) (i1 x0)) (i1 x0)) = (i1 x0)))
  obtain ⟨d1, e39⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x0) (op x1 (op x2 x0))) := ⟨fun x0 x1 x2 => (op (op x0 x0) (op x1 (op x2 x0))), fun x0 x1 x2 => rfl⟩
  have e40 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 (op x2 x0))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e39 x0 x1 x2).symm : (op (op x0 x0) (op x1 (op x2 x0))) = (d1 x0 x1 x2))
  have e51 : ∀ (x0 x1 : M), (d1 (i1 x0) x1 (i1 x0)) = (op x0 (op x1 x0)) := fun x0 x1 => ((((e40 (i1 x0) x1 (i1 x0)).symm : (d1 (i1 x0) x1 (i1 x0)) = (op (op (i1 x0) (i1 x0)) (op x1 (op (i1 x0) (i1 x0))))).trans ((congrArg (fun (h : M) => (op (op (i1 x0) (i1 x0)) (op x1 h))) (e15 x0)) : (op (op (i1 x0) (i1 x0)) (op x1 (op (i1 x0) (i1 x0)))) = (op (op (i1 x0) (i1 x0)) (op x1 x0)))).trans ((congrArg (fun (h : M) => (op h (op x1 x0))) (e15 x0)) : (op (op (i1 x0) (i1 x0)) (op x1 x0)) = (op x0 (op x1 x0))))
  have e53 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 x2)) = (d1 x0 x1 (i2 x2 x0)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x1 h))) (e17 x2 x0).symm) : (op (op x0 x0) (op x1 x2)) = (op (op x0 x0) (op x1 (op (i2 x2 x0) x0)))).trans ((e40 x0 x1 (i2 x2 x0)) : (op (op x0 x0) (op x1 (op (i2 x2 x0) x0))) = (d1 x0 x1 (i2 x2 x0))))
  have e56 : ∀ (x0 x1 x2 : M), (i3 (d1 x0 x1 x2) (op x0 x0)) = (op x1 (op x2 x0)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (op x0 x0))) (e40 x0 x1 x2).symm) : (i3 (d1 x0 x1 x2) (op x0 x0)) = (i3 (op (op x0 x0) (op x1 (op x2 x0))) (op x0 x0))).trans ((e20 (op x0 x0) (op x1 (op x2 x0))) : (i3 (op (op x0 x0) (op x1 (op x2 x0))) (op x0 x0)) = (op x1 (op x2 x0))))
  have e93 : ∀ (x0 : M), (i1 (d1 x0 x0 (i2 x0 x0))) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e53 x0 x0 x0).symm) : (i1 (d1 x0 x0 (i2 x0 x0))) = (i1 (op (op x0 x0) (op x0 x0)))).trans ((e16 (op x0 x0)) : (i1 (op (op x0 x0) (op x0 x0))) = (op x0 x0)))
  have e232 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (d1 x1 x2 x3)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op (op x0 (d1 x1 x2 h)) x0) x0)) (e18 x3 x1).symm) : (op (op (op x0 (d1 x1 x2 x3)) x0) x0) = (op (op (op x0 (d1 x1 x2 (i2 (op x3 x1) x1))) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e53 x1 x2 (op x3 x1)).symm) : (op (op (op x0 (d1 x1 x2 (i2 (op x3 x1) x1))) x0) x0) = (op (op (op x0 (op (op x1 x1) (op x2 (op x3 x1)))) x0) x0))).trans ((e14 x0 x1 x2 x3) : (op (op (op x0 (op (op x1 x1) (op x2 (op x3 x1)))) x0) x0) = x1))
  have e233 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (d1 (op x4 x0) x2 x3)) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (d1 h x2 x3)) x0), (e232 x0 h x2 x3)⟩) (op (op x0 (d1 (op x4 x0) x2 x3)) x0) x4 (e232 x0 (op x4 x0) x2 x3)
  obtain ⟨d2, e234⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (d1 x0 x0 x0)) x1) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x0 x0)) x1), fun x0 x1 => rfl⟩
  have e236 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e234 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (d1 x0 x0 x0)) x1) x1)).trans ((e232 x1 x0 x0 x0) : (op (op (op x1 (d1 x0 x0 x0)) x1) x1) = x0))
  have e237 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e234 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (d1 (op x0 x1) (op x0 x1) (op x0 x1))) x1)).trans ((e233 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (d1 (op x0 x1) (op x0 x1) (op x0 x1))) x1) = x0))
  have e239 : ∀ (x0 x2 x3 x4 : M), (op x0 (d1 (op (op x4 x0) x0) x2 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d1 h x2 x3)), (e232 x0 h x2 x3)⟩) (op x0 (d1 (op (op x4 x0) x0) x2 x3)) x4 (e232 x0 (op (op x4 x0) x0) x2 x3)
  obtain ⟨d3, e240⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (d1 x0 x0 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x0 x0)), fun x0 x1 => rfl⟩
  have e241 : ∀ (x0 x1 : M), (op x0 (d1 x1 x1 x1)) = (d3 x1 x0) := fun x0 x1 => ((e240 x1 x0).symm : (op x0 (d1 x1 x1 x1)) = (d3 x1 x0))
  have e242 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e240 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op x1 (d1 x0 x0 x0)) x1) x1)).trans ((e232 x1 x0 x0 x0) : (op (op (op x1 (d1 x0 x0 x0)) x1) x1) = x0))
  have e243 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e240 (op (op x0 x1) x1) x1) : (d3 (op (op x0 x1) x1) x1) = (op x1 (d1 (op (op x0 x1) x1) (op (op x0 x1) x1) (op (op x0 x1) x1)))).trans ((e239 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op x1 (d1 (op (op x0 x1) x1) (op (op x0 x1) x1) (op (op x0 x1) x1))) = x0))
  have e245 : ∀ (x0 x2 x3 x4 : M), (d1 (op (op (op x0 x4) x0) x0) x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(d1 h x2 x3), (e232 x0 h x2 x3)⟩) (d1 (op (op (op x0 x4) x0) x0) x2 x3) x4 (e232 x0 (op (op (op x0 x4) x0) x0) x2 x3)
  have e246 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 x1) x0) x0) x2 x3) = x1 := fun x0 x1 x2 x3 => ((e245 x0 x2 x3 x1) : (d1 (op (op (op x0 x1) x0) x0) x2 x3) = x1)
  have e277 : ∀ (x0 x1 : M), (i2 x0 x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e236 x0 x1).symm) : (i2 x0 x1) = (i2 (op (d2 x0 x1) x1) x1)).trans ((e18 (d2 x0 x1) x1) : (i2 (op (d2 x0 x1) x1) x1) = (d2 x0 x1)))
  have e278 : ∀ (x0 x1 : M), (i3 x0 (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (d2 x0 x1))) (e236 x0 x1).symm) : (i3 x0 (d2 x0 x1)) = (i3 (op (d2 x0 x1) x1) (d2 x0 x1))).trans ((e20 (d2 x0 x1) x1) : (i3 (op (d2 x0 x1) x1) (d2 x0 x1)) = x1))
  have e334 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((e237 (op (d3 x0 x1) x1) x1).symm : (op (d3 x0 x1) x1) = (d2 (op (op (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e242 x0 x1)) : (d2 (op (op (d3 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e342 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 x1 x2 x3)) = (d3 x1 x0) := fun x0 x1 x2 x3 => (((e243 (op x0 (d1 x1 x2 x3)) x0).symm : (op x0 (d1 x1 x2 x3)) = (d3 (op (op (op x0 (d1 x1 x2 x3)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e232 x0 x1 x2 x3)) : (d3 (op (op (op x0 (d1 x1 x2 x3)) x0) x0) x0) = (d3 x1 x0)))
  have e344 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e236 x0 x1).symm) : (d3 (op x0 x1) x1) = (d3 (op (op (d2 x0 x1) x1) x1) x1)).trans ((e243 (d2 x0 x1) x1) : (d3 (op (op (d2 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e378 : ∀ (x0 x1 : M), (d3 x0 (d2 x1 (d1 x0 x0 x0))) = x1 := fun x0 x1 => (((e241 (d2 x1 (d1 x0 x0 x0)) x0).symm : (d3 x0 (d2 x1 (d1 x0 x0 x0))) = (op (d2 x1 (d1 x0 x0 x0)) (d1 x0 x0 x0))).trans ((e236 x1 (d1 x0 x0 x0)) : (op (d2 x1 (d1 x0 x0 x0)) (d1 x0 x0 x0)) = x1))
  have e452 : ∀ (x0 x1 x2 x3 x4 : M), (d1 x0 x1 x2) = (d1 x0 x3 x4) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e232 x0 x0 x3 x4).symm) : (d1 x0 x1 x2) = (d1 (op (op (op x0 (d1 x0 x3 x4)) x0) x0) x1 x2)).trans ((e246 x0 (d1 x0 x3 x4) x1 x2) : (d1 (op (op (op x0 (d1 x0 x3 x4)) x0) x0) x1 x2) = (d1 x0 x3 x4)))
  have e458 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e246 x0 (d1 x0 x0 x0) x1 x2).symm : (d1 x0 x0 x0) = (d1 (op (op (op x0 (d1 x0 x0 x0)) x0) x0) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op (op h x0) x0) x1 x2)) (e241 x0 x0)) : (d1 (op (op (op x0 (d1 x0 x0 x0)) x0) x0) x1 x2) = (d1 (op (op (d3 x0 x0) x0) x0) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e242 x0 x0)) : (d1 (op (op (d3 x0 x0) x0) x0) x1 x2) = (d1 x0 x1 x2)))
  have e472 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e334 x0 x1).symm) : (d2 (d2 x0 x1) x1) = (d2 (op (d3 x0 x1) x1) x1)).trans ((e237 (d3 x0 x1) x1) : (d2 (op (d3 x0 x1) x1) x1) = (d3 x0 x1)))
  have e486 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x0)) = (d1 (i1 x0) x2 x3) := fun x0 x1 x2 x3 => (((e51 x0 x1).symm : (op x0 (op x1 x0)) = (d1 (i1 x0) x1 (i1 x0))).trans ((e452 (i1 x0) x1 (i1 x0) x2 x3) : (d1 (i1 x0) x1 (i1 x0)) = (d1 (i1 x0) x2 x3)))
  have e531 : ∀ (x0 x2 : M), (d2 (d3 x0 x2) (d1 x0 x0 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 x0 h)) (fun (h : M) => ⟨(d2 h (d1 x0 x0 x0)), (e378 x0 h)⟩) (d2 (d3 x0 x2) (d1 x0 x0 x0)) x2 (e378 x0 (d3 x0 x2))
  obtain ⟨d4, e532⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 x0 (d1 x1 x1 x1)) := ⟨fun x0 x1 => (d2 x0 (d1 x1 x1 x1)), fun x0 x1 => rfl⟩
  have e534 : ∀ (x0 x1 : M), (d3 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 x0 h)) (e532 x1 x0)) : (d3 x0 (d4 x1 x0)) = (d3 x0 (d2 x1 (d1 x0 x0 x0)))).trans ((e378 x0 x1) : (d3 x0 (d2 x1 (d1 x0 x0 x0))) = x1))
  have e535 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x0) = x1 := fun x0 x1 => (((e532 (d3 x0 x1) x0) : (d4 (d3 x0 x1) x0) = (d2 (d3 x0 x1) (d1 x0 x0 x0))).trans ((e531 x0 x1) : (d2 (d3 x0 x1) (d1 x0 x0 x0)) = x1))
  have e640 : ∀ (x0 : M), (i1 (d1 x0 x0 x0)) = (op x0 x0) := fun x0 => ((((congrArg (fun (h : M) => (i1 h)) (e458 x0 x0 (d2 x0 x0))) : (i1 (d1 x0 x0 x0)) = (i1 (d1 x0 x0 (d2 x0 x0)))).trans ((congrArg (fun (h : M) => (i1 (d1 x0 x0 h))) (e277 x0 x0).symm) : (i1 (d1 x0 x0 (d2 x0 x0))) = (i1 (d1 x0 x0 (i2 x0 x0))))).trans ((e93 x0) : (i1 (d1 x0 x0 (i2 x0 x0))) = (op x0 x0)))
  have e641 : ∀ (x0 : M), (op x0 (op x0 x0)) = (op x0 x0) := fun x0 => (((((e56 x0 x0 x0).symm : (op x0 (op x0 x0)) = (i3 (d1 x0 x0 x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (i3 (d1 x0 x0 x0) h)) (e640 x0).symm) : (i3 (d1 x0 x0 x0) (op x0 x0)) = (i3 (d1 x0 x0 x0) (i1 (d1 x0 x0 x0))))).trans ((e34 (d1 x0 x0 x0)) : (i3 (d1 x0 x0 x0) (i1 (d1 x0 x0 x0))) = (i1 (d1 x0 x0 x0)))).trans ((e640 x0) : (i1 (d1 x0 x0 x0)) = (op x0 x0)))
  have e658 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => ((((e20 x0 (op x0 x0)).symm : (op x0 x0) = (i3 (op x0 (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (i3 h x0)) (e641 x0)) : (i3 (op x0 (op x0 x0)) x0) = (i3 (op x0 x0) x0))).trans ((e20 x0 x0) : (i3 (op x0 x0) x0) = x0))
  have e672 : ∀ (x0 : M), (d2 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e658 x0).symm) : (d2 x0 x0) = (d2 (op x0 x0) x0)).trans ((e237 x0 x0) : (d2 (op x0 x0) x0) = x0))
  have e673 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = x0 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d1 h x1 x2)) (e658 x0).symm) : (d1 x0 x1 x2) = (d1 (op x0 x0) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h x0) x1 x2)) (e658 x0).symm) : (d1 (op x0 x0) x1 x2) = (d1 (op (op x0 x0) x0) x1 x2))).trans ((congrArg (fun (h : M) => (d1 (op (op h x0) x0) x1 x2)) (e658 x0).symm) : (d1 (op (op x0 x0) x0) x1 x2) = (d1 (op (op (op x0 x0) x0) x0) x1 x2))).trans ((e246 x0 x0 x1 x2) : (d1 (op (op (op x0 x0) x0) x0) x1 x2) = x0))
  have e679 : ∀ (x0 : M), (d3 x0 x0) = x0 := fun x0 => ((((e472 x0 x0).symm : (d3 x0 x0) = (d2 (d2 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e672 x0)) : (d2 (d2 x0 x0) x0) = (d2 x0 x0))).trans ((e672 x0) : (d2 x0 x0) = x0))
  have e685 : ∀ (x0 : M), (i1 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e658 x0).symm) : (i1 x0) = (i1 (op x0 x0))).trans ((e16 x0) : (i1 (op x0 x0)) = x0))
  have e686 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e673 x1 x0 x0).symm) : (op x0 x1) = (op x0 (d1 x1 x0 x0))).trans ((e342 x0 x1 x0 x0) : (op x0 (d1 x1 x0 x0)) = (d3 x1 x0)))
  have e687 : ∀ (x0 x1 : M), (d3 (i3 x0 x1) x1) = x0 := fun x0 x1 => (((e686 x1 (i3 x0 x1)).symm : (d3 (i3 x0 x1) x1) = (op x1 (i3 x0 x1))).trans ((e19 x1 x0) : (op x1 (i3 x0 x1)) = x0))
  have e690 : ∀ (x0 x1 : M), (d3 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (d2 x1 x0))) (e278 x1 x0).symm) : (d3 x0 (d2 x1 x0)) = (d3 (i3 x1 (d2 x1 x0)) (d2 x1 x0))).trans ((e687 x1 (d2 x1 x0)) : (d3 (i3 x1 (d2 x1 x0)) (d2 x1 x0)) = x1))
  have e699 : ∀ (x0 x1 : M), (d2 x0 x1) = (d4 x0 x1) := fun x0 x1 => (((e535 x1 (d2 x0 x1)).symm : (d2 x0 x1) = (d4 (d3 x1 (d2 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d4 h x1)) (e690 x1 x0)) : (d4 (d3 x1 (d2 x0 x1)) x1) = (d4 x0 x1)))
  have e712 : ∀ (x0 x1 : M), (d3 (d3 x0 x1) x0) = (d4 x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 h x0)) (e686 x1 x0).symm) : (d3 (d3 x0 x1) x0) = (d3 (op x1 x0) x0)).trans ((e344 x1 x0) : (d3 (op x1 x0) x0) = (d2 x1 x0))).trans ((e699 x1 x0) : (d2 x1 x0) = (d4 x1 x0)))
  have e760 : ∀ (x0 x1 : M), (d4 x0 x1) = x1 := fun x0 x1 => (((((((e712 x1 x0).symm : (d4 x0 x1) = (d3 (d3 x1 x0) x1)).trans ((e686 x1 (d3 x1 x0)).symm : (d3 (d3 x1 x0) x1) = (op x1 (d3 x1 x0)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e686 x0 x1).symm) : (op x1 (d3 x1 x0)) = (op x1 (op x0 x1)))).trans ((e486 x1 x0 x0 x0) : (op x1 (op x0 x1)) = (d1 (i1 x1) x0 x0))).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e685 x1)) : (d1 (i1 x1) x0 x0) = (d1 x1 x0 x0))).trans ((e673 x1 x0 x0) : (d1 x1 x0 x0) = x1))
  have e761 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e679 x0).symm : x0 = (d3 x0 x0)).trans ((congrArg (fun (h : M) => (d3 x0 h)) (e760 x1 x0).symm) : (d3 x0 x0) = (d3 x0 (d4 x1 x0)))).trans ((e534 x0 x1) : (d3 x0 (d4 x1 x0)) = x1))
  intro ua ub
  exact (e761 ua ua).symm.trans (e761 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op x2 (op x3 x0)))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

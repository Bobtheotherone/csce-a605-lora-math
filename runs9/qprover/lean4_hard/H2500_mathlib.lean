import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) (op (op x0 x2) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) (op (op x0 x2) x0)) (op x1 x1)) := e0
  have j2 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1)
    have s2_4 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op c900 c900) c900) (op (op c900 c900) c900)) (op c900 c900))).trans ((congrArg (fun (h : M) => (op (op (op (op c900 c900) c900) h) (op c900 c900))) s2_4) : (op (op (op (op c900 c900) c900) (op (op c900 c900) c900)) (op c900 c900)) = (op (op (op (op c900 c900) c900) (op (op c901 c901) c901)) (op c900 c900)))).trans ((s2_3 c900 c901 c901) : (op (op (op (op c900 c900) c900) (op (op c901 c901) c901)) (op c900 c900)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => j2 (i1 (op (op x0 x0) x0)) x0 (e2 (op (op x0 x0) x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1)
    have s4_8 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s4_12 : c900 = c901 := ((((s4_5 c900 c900 c910).symm : c900 = (op (op (op (op c900 c900) c900) (op (op c900 c910) c900)) (op c900 c900))).trans ((congrArg (fun (h : M) => (op (op (op (op c900 c900) c900) h) (op c900 c900))) s4_8) : (op (op (op (op c900 c900) c900) (op (op c900 c910) c900)) (op c900 c900)) = (op (op (op (op c900 c900) c900) (op (op c901 c910) c901)) (op c900 c900)))).trans ((s4_5 c900 c901 c910) : (op (op (op (op c900 c900) c900) (op (op c901 c910) c901)) (op c900 c900)) = c901))
    exact (s4_12 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 x1) x0) x1) x0 (e4 x1 (op (op x0 x1) x0))
  have j6 : ∀ (c910 c900 c901 : M), (op c910 (op c910 c900)) = (op c910 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1)
    have s6_8 : ∀ (x0 : M), (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0)
    have s6_12 : (op c910 (op c910 c900)) = (op c910 (op c910 c901)) := (hyp : (op c910 (op c910 c900)) = (op c910 (op c910 c901)))
    have s6_19 : ∀ (x0 x1 : M), (op (op (op (op x0 x0) x0) x1) (op x0 x0)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) x0) h) (op x0 x0))) (s6_8 x1).symm) : (op (op (op (op x0 x0) x0) x1) (op x0 x0)) = (op (op (op (op x0 x0) x0) (op (op (i1 x1) (i1 x1)) (i1 x1))) (op x0 x0))).trans ((s6_7 x0 (i1 x1) (i1 x1)) : (op (op (op (op x0 x0) x0) (op (op (i1 x1) (i1 x1)) (i1 x1))) (op x0 x0)) = (i1 x1)))
    have s6_25 : ∀ (x0 x1 : M), (op (op x0 x1) (op (i1 x0) (i1 x0))) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op (i1 x0) (i1 x0)))) (s6_8 x0).symm) : (op (op x0 x1) (op (i1 x0) (i1 x0))) = (op (op (op (op (i1 x0) (i1 x0)) (i1 x0)) x1) (op (i1 x0) (i1 x0)))).trans ((s6_19 (i1 x0) x1) : (op (op (op (op (i1 x0) (i1 x0)) (i1 x0)) x1) (op (i1 x0) (i1 x0))) = (i1 x1)))
    have s6_29 : (i1 (op c910 c900)) = (i1 (op c910 c901)) := ((((s6_25 c910 (op c910 c900)).symm : (i1 (op c910 c900)) = (op (op c910 (op c910 c900)) (op (i1 c910) (i1 c910)))).trans ((congrArg (fun (h : M) => (op h (op (i1 c910) (i1 c910)))) s6_12) : (op (op c910 (op c910 c900)) (op (i1 c910) (i1 c910))) = (op (op c910 (op c910 c901)) (op (i1 c910) (i1 c910))))).trans ((s6_25 c910 (op c910 c901)) : (op (op c910 (op c910 c901)) (op (i1 c910) (i1 c910))) = (i1 (op c910 c901))))
    have s6_33 : (op c910 c900) = (op c910 c901) := ((((((s6_8 (op c910 c900)).symm : (op c910 c900) = (op (op (i1 (op c910 c900)) (i1 (op c910 c900))) (i1 (op c910 c900)))).trans ((congrArg (fun (h : M) => (op (op h (i1 (op c910 c900))) (i1 (op c910 c900)))) s6_29) : (op (op (i1 (op c910 c900)) (i1 (op c910 c900))) (i1 (op c910 c900))) = (op (op (i1 (op c910 c901)) (i1 (op c910 c900))) (i1 (op c910 c900))))).trans ((congrArg (fun (h : M) => (op (op (i1 (op c910 c901)) h) (i1 (op c910 c900)))) s6_29) : (op (op (i1 (op c910 c901)) (i1 (op c910 c900))) (i1 (op c910 c900))) = (op (op (i1 (op c910 c901)) (i1 (op c910 c901))) (i1 (op c910 c900))))).trans ((congrArg (fun (h : M) => (op (op (i1 (op c910 c901)) (i1 (op c910 c901))) h)) s6_29) : (op (op (i1 (op c910 c901)) (i1 (op c910 c901))) (i1 (op c910 c900))) = (op (op (i1 (op c910 c901)) (i1 (op c910 c901))) (i1 (op c910 c901))))).trans ((s6_8 (op c910 c901)) : (op (op (i1 (op c910 c901)) (i1 (op c910 c901))) (i1 (op c910 c901))) = (op c910 c901)))
    have s6_38 : (i1 c900) = (i1 c901) := ((((s6_25 c910 c900).symm : (i1 c900) = (op (op c910 c900) (op (i1 c910) (i1 c910)))).trans ((congrArg (fun (h : M) => (op h (op (i1 c910) (i1 c910)))) s6_33) : (op (op c910 c900) (op (i1 c910) (i1 c910))) = (op (op c910 c901) (op (i1 c910) (i1 c910))))).trans ((s6_25 c910 c901) : (op (op c910 c901) (op (i1 c910) (i1 c910))) = (i1 c901)))
    have s6_39 : c900 = c901 := ((((((s6_8 c900).symm : c900 = (op (op (i1 c900) (i1 c900)) (i1 c900))).trans ((congrArg (fun (h : M) => (op (op h (i1 c900)) (i1 c900))) s6_38) : (op (op (i1 c900) (i1 c900)) (i1 c900)) = (op (op (i1 c901) (i1 c900)) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901) h) (i1 c900))) s6_38) : (op (op (i1 c901) (i1 c900)) (i1 c900)) = (op (op (i1 c901) (i1 c901)) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901) (i1 c901)) h)) s6_38) : (op (op (i1 c901) (i1 c901)) (i1 c900)) = (op (op (i1 c901) (i1 c901)) (i1 c901)))).trans ((s6_8 c901) : (op (op (i1 c901) (i1 c901)) (i1 c901)) = c901))
    exact (s6_39 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (op x1 (i3 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op x1 x0))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op x1 x0))) (fun a b h => j6 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1)
  have e10 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op (op x0 x0) x0)) = x0)
  have e11 : ∀ (x0 x1 : M), (op (op (i2 x0 x1) x1) (i2 x0 x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (op (i2 x0 x1) x1) (i2 x0 x1)) = x0)
  have e12 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x0) x1) = x0)
  have e13 : ∀ (x0 x1 : M), (op x0 (op x0 (i3 x1 x0))) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (op x0 (i3 x1 x0))) = x1)
  have e15 : ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(op (op h h) h), (e10 h)⟩) (op (op (i1 x1) (i1 x1)) (i1 x1)) x1 (e10 (i1 x1))
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e16 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e19 : ∀ (x0 : M), (d1 (i1 x0)) = x0 := fun x0 => (((e16 (i1 x0)) : (d1 (i1 x0)) = (op (op (i1 x0) (i1 x0)) (i1 x0))).trans ((e15 x0) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0))
  have e26 : ∀ (x0 x2 : M), (op x0 (i3 (op x0 x2) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (i3 h x0)), (e13 x0 h)⟩) (op x0 (i3 (op x0 x2) x0)) x2 (e13 x0 (op x0 x2))
  have e27 : ∀ (x0 x1 : M), (op x0 (i3 (op x0 x1) x0)) = x1 := fun x0 x1 => ((e26 x0 x1) : (op x0 (i3 (op x0 x1) x0)) = x1)
  have e32 : ∀ (x0 x1 : M), (i2 (op x0 x1) (i3 (op x1 x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1) (i3 (op x1 x0) x1))) (e27 x1 x0).symm) : (i2 (op x0 x1) (i3 (op x1 x0) x1)) = (i2 (op (op x1 (i3 (op x1 x0) x1)) x1) (i3 (op x1 x0) x1))).trans ((e12 x1 (i3 (op x1 x0) x1)) : (i2 (op (op x1 (i3 (op x1 x0) x1)) x1) (i3 (op x1 x0) x1)) = x1))
  have e57 : ∀ (x0 x1 x2 : M), (op (op (d1 x0) (op (op x1 x2) x1)) (op x0 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op (op x1 x2) x1)) (op x0 x0))) (e17 x0).symm) : (op (op (d1 x0) (op (op x1 x2) x1)) (op x0 x0)) = (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 x0))).trans ((e8 x0 x1 x2) : (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1))
  obtain ⟨d2, e59⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x1) (op (op x0 x0) x0)) := ⟨fun x0 x1 => (op (d1 x1) (op (op x0 x0) x0)), fun x0 x1 => rfl⟩
  have e60 : ∀ (x0 x1 : M), (op (d1 x0) (d1 x1)) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0) h)) (e17 x1).symm) : (op (d1 x0) (d1 x1)) = (op (d1 x0) (op (op x1 x1) x1))).trans ((e59 x1 x0).symm : (op (d1 x0) (op (op x1 x1) x1)) = (d2 x1 x0)))
  have e61 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e59 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (d1 x1) (op (op x0 x0) x0)) (op x1 x1))).trans ((e57 x1 x0 x0) : (op (op (d1 x1) (op (op x0 x0) x0)) (op x1 x1)) = x0))
  have e71 : ∀ (x0 x1 x2 : M), (i2 x0 x1) = (op (op (d1 x2) x0) (op x2 x2)) := fun x0 x1 x2 => (((e57 x2 (i2 x0 x1) x1).symm : (i2 x0 x1) = (op (op (d1 x2) (op (op (i2 x0 x1) x1) (i2 x0 x1))) (op x2 x2))).trans ((congrArg (fun (h : M) => (op (op (d1 x2) h) (op x2 x2))) (e11 x0 x1)) : (op (op (d1 x2) (op (op (i2 x0 x1) x1) (i2 x0 x1))) (op x2 x2)) = (op (op (d1 x2) x0) (op x2 x2))))
  have e89 : ∀ (x0 x1 : M), (op x0 (d1 x1)) = (d2 x1 (i1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1))) (e19 x0).symm) : (op x0 (d1 x1)) = (op (d1 (i1 x0)) (d1 x1))).trans ((e60 (i1 x0) x1) : (op (d1 (i1 x0)) (d1 x1)) = (d2 x1 (i1 x0))))
  have e90 : ∀ (x0 x1 : M), (op (d1 x0) x1) = (d2 (i1 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0) h)) (e19 x1).symm) : (op (d1 x0) x1) = (op (d1 x0) (d1 (i1 x1)))).trans ((e60 x0 (i1 x1)) : (op (d1 x0) (d1 (i1 x1))) = (d2 (i1 x1) x0)))
  have e107 : ∀ (x0 x1 : M), (i2 (op (d2 x0 (i1 x1)) x1) (d1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1) (d1 x0))) (e89 x1 x0).symm) : (i2 (op (d2 x0 (i1 x1)) x1) (d1 x0)) = (i2 (op (op x1 (d1 x0)) x1) (d1 x0))).trans ((e12 x1 (d1 x0)) : (i2 (op (op x1 (d1 x0)) x1) (d1 x0)) = x1))
  obtain ⟨d3, e142⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d2 x1 (i1 x0)) x0) := ⟨fun x0 x1 => (op (d2 x1 (i1 x0)) x0), fun x0 x1 => rfl⟩
  have e143 : ∀ (x0 x1 : M), (op (d2 x0 (i1 x1)) x1) = (d3 x1 x0) := fun x0 x1 => ((e142 x1 x0).symm : (op (d2 x0 (i1 x1)) x1) = (d3 x1 x0))
  have e144 : ∀ (x0 x1 : M), (i2 (d3 x0 x1) (d1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (d1 x1))) (e142 x0 x1)) : (i2 (d3 x0 x1) (d1 x1)) = (i2 (op (d2 x1 (i1 x0)) x0) (d1 x1))).trans ((e107 x1 x0) : (i2 (op (d2 x1 (i1 x0)) x0) (d1 x1)) = x0))
  have e197 : ∀ (x0 x1 : M), (i2 x0 x1) = (i1 x0) := fun x0 x1 => ((((e71 x0 x1 x0) : (i2 x0 x1) = (op (op (d1 x0) x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e90 x0 x0)) : (op (op (d1 x0) x0) (op x0 x0)) = (op (d2 (i1 x0) x0) (op x0 x0)))).trans ((e61 (i1 x0) x0) : (op (d2 (i1 x0) x0) (op x0 x0)) = (i1 x0)))
  have e198 : ∀ (x0 x1 : M), (i1 (d3 x0 x1)) = x0 := fun x0 x1 => (((e197 (d3 x0 x1) (d1 x1)).symm : (i1 (d3 x0 x1)) = (i2 (d3 x0 x1) (d1 x1))).trans ((e144 x0 x1) : (i2 (d3 x0 x1) (d1 x1)) = x0))
  have e201 : ∀ (x0 x1 : M), (d3 x0 x1) = (d1 x0) := fun x0 x1 => (((e19 (d3 x0 x1)).symm : (d3 x0 x1) = (d1 (i1 (d3 x0 x1)))).trans ((congrArg (fun (h : M) => (d1 h)) (e198 x0 x1)) : (d1 (i1 (d3 x0 x1))) = (d1 x0)))
  have e210 : ∀ (x0 x1 : M), (i1 (op x0 x1)) = x1 := fun x0 x1 => (((e197 (op x0 x1) (i3 (op x1 x0) x1)).symm : (i1 (op x0 x1)) = (i2 (op x0 x1) (i3 (op x1 x0) x1))).trans ((e32 x0 x1) : (i2 (op x0 x1) (i3 (op x1 x0) x1)) = x1))
  have e211 : ∀ (x0 x2 : M), (op x0 (i1 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(op x0 h), (e210 x0 h)⟩) (op x0 (i1 x2)) x2 (e210 x0 (i1 x2))
  have e212 : ∀ (x0 x1 : M), (op x0 (i1 x1)) = x1 := fun x0 x1 => ((e211 x0 x1) : (op x0 (i1 x1)) = x1)
  have e226 : ∀ (x0 x1 : M), (d1 x0) = x1 := fun x0 x1 => (((((e201 x0 x1).symm : (d1 x0) = (d3 x0 x1)).trans ((e143 x1 x0).symm : (d3 x0 x1) = (op (d2 x1 (i1 x0)) x0))).trans ((congrArg (fun (h : M) => (op (d2 x1 (i1 x0)) h)) (e212 (i1 x0) x0).symm) : (op (d2 x1 (i1 x0)) x0) = (op (d2 x1 (i1 x0)) (op (i1 x0) (i1 x0))))).trans ((e61 x1 (i1 x0)) : (op (d2 x1 (i1 x0)) (op (i1 x0) (i1 x0))) = x1))
  intro ua ub
  exact (e226 ua ua).symm.trans (e226 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) (op (op x0 x2) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

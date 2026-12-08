import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x2) x0)) (op x1 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x2) x0)) (op x1 x1))) := e0
  have j4 : ∀ (c900 c901 : M), (op c900 (op c900 c900)) = (op c901 (op c901 c901)) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x1 x2) x1)) (op x0 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x1 x2) x1)) (op x0 x0))) = x1)
    have s4_8 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)) := (hyp : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))
    have s4_12 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h x1)) (op x0 x0)))) (s4_5 x1 x2 x0).symm) : (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = (op x0 (op (op x1 (op (op x1 (op (op x2 (op (op x2 x0) x2)) (op x1 x1))) x1)) (op x0 x0)))).trans ((s4_5 x0 x1 (op (op x2 (op (op x2 x0) x2)) (op x1 x1))) : (op x0 (op (op x1 (op (op x1 (op (op x2 (op (op x2 x0) x2)) (op x1 x1))) x1)) (op x0 x0))) = x1))
    have s4_14 : c900 = c901 := ((((s4_12 c900 c900 c900).symm : c900 = (op c900 (op (op c900 (op c900 c900)) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op c900 (op h (op c900 c900)))) s4_8) : (op c900 (op (op c900 (op c900 c900)) (op c900 c900))) = (op c900 (op (op c901 (op c901 c901)) (op c900 c900))))).trans ((s4_12 c900 c901 c901) : (op c900 (op (op c901 (op c901 c901)) (op c900 c900))) = c901))
    exact (s4_14 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (i2 x1) (op (i2 x1) (i2 x1))) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => j4 (i2 (op x0 (op x0 x0))) x0 (e4 (op x0 (op x0 x0)))
  have j8 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x1 x2) x1)) (op x0 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x1 x2) x1)) (op x0 x0))) = x1)
    have s8_16 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s8_30 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h x1)) (op x0 x0)))) (s8_9 x1 x2 x0).symm) : (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = (op x0 (op (op x1 (op (op x1 (op (op x2 (op (op x2 x0) x2)) (op x1 x1))) x1)) (op x0 x0)))).trans ((s8_9 x0 x1 (op (op x2 (op (op x2 x0) x2)) (op x1 x1))) : (op x0 (op (op x1 (op (op x1 (op (op x2 (op (op x2 x0) x2)) (op x1 x1))) x1)) (op x0 x0))) = x1))
    have s8_37 : c900 = c901 := ((((s8_30 c900 c900 c910).symm : c900 = (op c900 (op (op c900 (op c910 c900)) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op c900 (op h (op c900 c900)))) s8_16) : (op c900 (op (op c900 (op c910 c900)) (op c900 c900))) = (op c900 (op (op c901 (op c910 c901)) (op c900 c900))))).trans ((s8_30 c900 c901 c910) : (op c900 (op (op c901 (op c910 c901)) (op c900 c900))) = c901))
    exact (s8_37 : c900 = c901)
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (i4 x2 x1) (op x1 (i4 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j8 x1 a b h) x2)⟩
  have e9 : ∀ (x0 x1 : M), (i4 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j8 x1 (i4 (op x0 (op x1 x0)) x1) x0 (e8 x1 (op x0 (op x1 x0)))
  have j10 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s10_11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x1 x2) x1)) (op x0 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x1 x2) x1)) (op x0 x0))) = x1)
    have s10_14 : ∀ (x0 : M), (op (i2 x0) (op (i2 x0) (i2 x0))) = x0 := fun x0 => ((e4 x0) : (op (i2 x0) (op (i2 x0) (i2 x0))) = x0)
    have s10_20 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s10_43 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h x1)) (op x0 x0)))) (s10_11 x1 x2 x0).symm) : (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = (op x0 (op (op x1 (op (op x1 (op (op x2 (op (op x2 x0) x2)) (op x1 x1))) x1)) (op x0 x0)))).trans ((s10_11 x0 x1 (op (op x2 (op (op x2 x0) x2)) (op x1 x1))) : (op x0 (op (op x1 (op (op x1 (op (op x2 (op (op x2 x0) x2)) (op x1 x1))) x1)) (op x0 x0))) = x1))
    have s10_47 : ∀ (x0 x1 : M), (op x0 (op x1 (op x0 x0))) = (i2 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 x0)))) (s10_14 x1).symm) : (op x0 (op x1 (op x0 x0))) = (op x0 (op (op (i2 x1) (op (i2 x1) (i2 x1))) (op x0 x0)))).trans ((s10_43 x0 (i2 x1) (i2 x1)) : (op x0 (op (op (i2 x1) (op (i2 x1) (i2 x1))) (op x0 x0))) = (i2 x1)))
    have s10_59 : (i2 c900) = (i2 c901) := ((((s10_47 c910 c900).symm : (i2 c900) = (op c910 (op c900 (op c910 c910)))).trans ((congrArg (fun (h : M) => (op c910 h)) s10_20) : (op c910 (op c900 (op c910 c910))) = (op c910 (op c901 (op c910 c910))))).trans ((s10_47 c910 c901) : (op c910 (op c901 (op c910 c910))) = (i2 c901)))
    have s10_61 : c900 = c901 := ((((((s10_14 c900).symm : c900 = (op (i2 c900) (op (i2 c900) (i2 c900)))).trans ((congrArg (fun (h : M) => (op h (op (i2 c900) (i2 c900)))) s10_59) : (op (i2 c900) (op (i2 c900) (i2 c900))) = (op (i2 c901) (op (i2 c900) (i2 c900))))).trans ((congrArg (fun (h : M) => (op (i2 c901) (op h (i2 c900)))) s10_59) : (op (i2 c901) (op (i2 c900) (i2 c900))) = (op (i2 c901) (op (i2 c901) (i2 c900))))).trans ((congrArg (fun (h : M) => (op (i2 c901) (op (i2 c901) h))) s10_59) : (op (i2 c901) (op (i2 c901) (i2 c900))) = (op (i2 c901) (op (i2 c901) (i2 c901))))).trans ((s10_14 c901) : (op (i2 c901) (op (i2 c901) (i2 c901))) = c901))
    exact (s10_61 : c900 = c901)
  obtain ⟨i5, e10⟩ : ∃ i5 : M → M → M, ∀ (x1 x2 : M), (op (i5 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j10 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j10 x1 a b h) x2)⟩
  have e12 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x1 x2) x1)) (op x0 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x1 x2) x1)) (op x0 x0))) = x1)
  have e16 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => ((e5 x0) : (i2 (op x0 (op x0 x0))) = x0)
  have e20 : ∀ (x0 x1 : M), (i4 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e9 x0 x1) : (i4 (op x0 (op x1 x0)) x1) = x0)
  have e21 : ∀ (x0 x1 : M), (op (i5 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e10 x1 x0) : (op (i5 x0 x1) (op x1 x1)) = x0)
  have e23 : ∀ (x1 : M), (op (i2 x1) (op (i2 x1) (i2 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i2 h)) (fun (h : M) => ⟨(op h (op h h)), (e16 h)⟩) (op (i2 x1) (op (i2 x1) (i2 x1))) x1 (e16 (i2 x1))
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e25 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e24 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e27 : ∀ (x0 : M), (d1 (i2 x0)) = x0 := fun x0 => (((e24 (i2 x0)) : (d1 (i2 x0)) = (op (i2 x0) (op (i2 x0) (i2 x0)))).trans ((e23 x0) : (op (i2 x0) (op (i2 x0) (i2 x0))) = x0))
  have e35 : ∀ (x0 : M), (i4 (d1 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i4 h x0)) (e25 x0).symm) : (i4 (d1 x0) x0) = (i4 (op x0 (op x0 x0)) x0)).trans ((e20 x0 x0) : (i4 (op x0 (op x0 x0)) x0) = x0))
  have e37 : ∀ (x0 : M), (i4 x0 (i2 x0)) = (i2 x0) := fun x0 => (((congrArg (fun (h : M) => (i4 h (i2 x0))) (e27 x0).symm) : (i4 x0 (i2 x0)) = (i4 (d1 (i2 x0)) (i2 x0))).trans ((e35 (i2 x0)) : (i4 (d1 (i2 x0)) (i2 x0)) = (i2 x0)))
  obtain ⟨d2, e46⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op x0 x1) x0)) := ⟨fun x0 x1 => (op x0 (op (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e47 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) x0)) = (d2 x0 x1) := fun x0 x1 => ((e46 x0 x1).symm : (op x0 (op (op x0 x1) x0)) = (d2 x0 x1))
  have e56 : ∀ (x0 x1 : M), (i4 (d2 x0 x1) (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h (op x0 x1))) (e47 x0 x1).symm) : (i4 (d2 x0 x1) (op x0 x1)) = (i4 (op x0 (op (op x0 x1) x0)) (op x0 x1))).trans ((e20 x0 (op x0 x1)) : (i4 (op x0 (op (op x0 x1) x0)) (op x0 x1)) = x0))
  have e95 : ∀ (x0 x1 x2 : M), (op x0 (op (d2 x1 x2) (op x0 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 x0)))) (e47 x1 x2).symm) : (op x0 (op (d2 x1 x2) (op x0 x0))) = (op x0 (op (op x1 (op (op x1 x2) x1)) (op x0 x0)))).trans ((e12 x0 x1 x2) : (op x0 (op (op x1 (op (op x1 x2) x1)) (op x0 x0))) = x1))
  have e96 : ∀ (x0 x2 x3 : M), (op (d2 (op x0 x3) x2) (op x0 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d2 h x2) (op x0 x0)), (e95 x0 h x2)⟩) (op (d2 (op x0 x3) x2) (op x0 x0)) x3 (e95 x0 (op x0 x3) x2)
  obtain ⟨d3, e97⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d2 x0 x0) (op x1 x1)) := ⟨fun x0 x1 => (op (d2 x0 x0) (op x1 x1)), fun x0 x1 => rfl⟩
  have e98 : ∀ (x0 x1 : M), (op (d2 x0 x0) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e97 x0 x1).symm : (op (d2 x0 x0) (op x1 x1)) = (d3 x0 x1))
  have e99 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e97 x1 x0)) : (op x0 (d3 x1 x0)) = (op x0 (op (d2 x1 x1) (op x0 x0)))).trans ((e95 x0 x1 x1) : (op x0 (op (d2 x1 x1) (op x0 x0))) = x1))
  have e100 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = x1 := fun x0 x1 => (((e97 (op x0 x1) x0) : (d3 (op x0 x1) x0) = (op (d2 (op x0 x1) (op x0 x1)) (op x0 x0))).trans ((e96 x0 (op x0 x1) x1) : (op (d2 (op x0 x1) (op x0 x1)) (op x0 x0)) = x1))
  have e102 : ∀ (x0 x2 x3 : M), (d2 (op x0 (op x3 (op x0 x0))) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op x0 x0)))) (fun (h : M) => ⟨(d2 h x2), (e95 x0 h x2)⟩) (d2 (op x0 (op x3 (op x0 x0))) x2) x3 (e95 x0 (op x0 (op x3 (op x0 x0))) x2)
  have e103 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 (op x0 x0))) x2) = x1 := fun x0 x1 x2 => ((e102 x0 x2 x1) : (d2 (op x0 (op x1 (op x0 x0))) x2) = x1)
  have e118 : ∀ (x0 x1 : M), (i4 (d2 x0 (d3 x1 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 (d2 x0 (d3 x1 x0)) h)) (e99 x0 x1).symm) : (i4 (d2 x0 (d3 x1 x0)) x1) = (i4 (d2 x0 (d3 x1 x0)) (op x0 (d3 x1 x0)))).trans ((e56 x0 (d3 x1 x0)) : (i4 (d2 x0 (d3 x1 x0)) (op x0 (d3 x1 x0))) = x0))
  have e123 : ∀ (x0 : M), (d3 (d1 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e25 x0).symm) : (d3 (d1 x0) x0) = (d3 (op x0 (op x0 x0)) x0)).trans ((e100 x0 (op x0 x0)) : (d3 (op x0 (op x0 x0)) x0) = (op x0 x0)))
  have e168 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x0 x1) := fun x0 x1 => ((((e103 x0 (d2 x0 x0) x1).symm : (d2 x0 x0) = (d2 (op x0 (op (d2 x0 x0) (op x0 x0))) x1)).trans ((congrArg (fun (h : M) => (d2 (op x0 h) x1)) (e98 x0 x0)) : (d2 (op x0 (op (d2 x0 x0) (op x0 x0))) x1) = (d2 (op x0 (d3 x0 x0)) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e99 x0 x0)) : (d2 (op x0 (d3 x0 x0)) x1) = (d2 x0 x1)))
  have e247 : ∀ (x0 x1 : M), (i4 (d2 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h x1)) (e168 x0 (d3 x1 x0))) : (i4 (d2 x0 x0) x1) = (i4 (d2 x0 (d3 x1 x0)) x1)).trans ((e118 x0 x1) : (i4 (d2 x0 (d3 x1 x0)) x1) = x0))
  have e248 : ∀ (x1 x2 : M), (d2 (i4 x2 x1) (i4 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i4 h x1)) (fun (h : M) => ⟨(d2 h h), (e247 h x1)⟩) (d2 (i4 x2 x1) (i4 x2 x1)) x2 (e247 (i4 x2 x1) x1)
  have e249 : ∀ (x0 x1 : M), (d2 (i4 x0 x1) (i4 x0 x1)) = x0 := fun x0 x1 => ((e248 x1 x0) : (d2 (i4 x0 x1) (i4 x0 x1)) = x0)
  have e250 : ∀ (x0 : M), (i2 (d2 x0 x0)) = x0 := fun x0 => (((e37 (d2 x0 x0)).symm : (i2 (d2 x0 x0)) = (i4 (d2 x0 x0) (i2 (d2 x0 x0)))).trans ((e247 x0 (i2 (d2 x0 x0))) : (i4 (d2 x0 x0) (i2 (d2 x0 x0))) = x0))
  have e275 : ∀ (x0 x1 : M), (i4 x0 x1) = (i2 x0) := fun x0 x1 => (((e250 (i4 x0 x1)).symm : (i4 x0 x1) = (i2 (d2 (i4 x0 x1) (i4 x0 x1)))).trans ((congrArg (fun (h : M) => (i2 h)) (e249 x0 x1)) : (i2 (d2 (i4 x0 x1) (i4 x0 x1))) = (i2 x0)))
  have e302 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0))) = x0 := fun x0 x1 => (((e275 (op x0 (op x1 x0)) x1).symm : (i2 (op x0 (op x1 x0))) = (i4 (op x0 (op x1 x0)) x1)).trans ((e20 x0 x1) : (i4 (op x0 (op x1 x0)) x1) = x0))
  have e305 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 x0) := fun x0 x1 => (((e27 (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (d1 (i2 (op x0 (op x1 x0))))).trans ((congrArg (fun (h : M) => (d1 h)) (e302 x0 x1)) : (d1 (i2 (op x0 (op x1 x0)))) = (d1 x0)))
  have e326 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => ((((e123 x0).symm : (op x0 x0) = (d3 (d1 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e305 x0 x1).symm) : (d3 (d1 x0) x0) = (d3 (op x0 (op x1 x0)) x0))).trans ((e100 x0 (op x1 x0)) : (d3 (op x0 (op x1 x0)) x0) = (op x1 x0)))
  have e331 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x0)) = x1 := fun x0 x1 => (((e326 (op x0 x0) (i5 x1 x0)) : (op (op x0 x0) (op x0 x0)) = (op (i5 x1 x0) (op x0 x0))).trans ((e21 x1 x0) : (op (i5 x1 x0) (op x0 x0)) = x1))
  intro ua ub
  exact (e331 ua ua).symm.trans (e331 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x2) x0)) (op x1 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

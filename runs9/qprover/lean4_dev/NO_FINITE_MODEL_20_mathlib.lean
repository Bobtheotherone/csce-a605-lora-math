import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op (op x2 x0) x0) (op x3 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op (op x2 x0) x0) (op x3 x0)) x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op (op x1 x2) x2) (op x3 x2)) x0))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op x0 (op x0 (op (op (op (op x1 x2) x2) (op x3 x2)) x0))) = x2)
    have s2_4 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s2_5 : ∀ (x0 x1 : M), (op x0 (op x0 (op (op (op (op c901 c901) c901) (op x1 c900)) x0))) = c900 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op h (op x1 c900)) x0)))) s2_4.symm) : (op x0 (op x0 (op (op (op (op c901 c901) c901) (op x1 c900)) x0))) = (op x0 (op x0 (op (op (op (op c900 c900) c900) (op x1 c900)) x0)))).trans ((s2_3 x0 c900 c900 x1) : (op x0 (op x0 (op (op (op (op c900 c900) c900) (op x1 c900)) x0))) = c900))
    have s2_8 : c900 = c901 := ((((s2_5 c900 (op c900 c900)).symm : c900 = (op c900 (op c900 (op (op (op (op c901 c901) c901) (op (op c900 c900) c900)) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op (op (op (op c901 c901) c901) h) c900)))) s2_4) : (op c900 (op c900 (op (op (op (op c901 c901) c901) (op (op c900 c900) c900)) c900))) = (op c900 (op c900 (op (op (op (op c901 c901) c901) (op (op c901 c901) c901)) c900))))).trans ((s2_3 c900 c901 c901 (op c901 c901)) : (op c900 (op c900 (op (op (op (op c901 c901) c901) (op (op c901 c901) c901)) c900))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c900) c910) = (op (op c901 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op (op x1 x2) x2) (op x3 x2)) x0))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op x0 (op x0 (op (op (op (op x1 x2) x2) (op x3 x2)) x0))) = x2)
    have s4_6 : ∀ (x0 : M), (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0)
    have s4_8 : (op (op c900 c900) c910) = (op (op c901 c901) c910) := (hyp : (op (op c900 c900) c910) = (op (op c901 c901) c910))
    have s4_9 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x2 (i1 x1))) x0))) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op h (op x2 (i1 x1))) x0)))) (s4_6 x1).symm) : (op x0 (op x0 (op (op x1 (op x2 (i1 x1))) x0))) = (op x0 (op x0 (op (op (op (op (i1 x1) (i1 x1)) (i1 x1)) (op x2 (i1 x1))) x0)))).trans ((s4_5 x0 (i1 x1) (i1 x1) x2) : (op x0 (op x0 (op (op (op (op (i1 x1) (i1 x1)) (i1 x1)) (op x2 (i1 x1))) x0))) = (i1 x1)))
    have s4_12 : ∀ (x0 x1 : M), (op x0 (op x0 (op (op x1 x1) x0))) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 h) x0)))) (s4_6 x1).symm) : (op x0 (op x0 (op (op x1 x1) x0))) = (op x0 (op x0 (op (op x1 (op (op (i1 x1) (i1 x1)) (i1 x1))) x0)))).trans ((s4_9 x0 x1 (op (i1 x1) (i1 x1))) : (op x0 (op x0 (op (op x1 (op (op (i1 x1) (i1 x1)) (i1 x1))) x0))) = (i1 x1)))
    have s4_14 : (i1 c900) = (i1 c901) := ((((s4_12 c910 c900).symm : (i1 c900) = (op c910 (op c910 (op (op c900 c900) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op c910 h))) s4_8) : (op c910 (op c910 (op (op c900 c900) c910))) = (op c910 (op c910 (op (op c901 c901) c910))))).trans ((s4_12 c910 c901) : (op c910 (op c910 (op (op c901 c901) c910))) = (i1 c901)))
    have s4_22 : c900 = c901 := ((((((s4_6 c900).symm : c900 = (op (op (i1 c900) (i1 c900)) (i1 c900))).trans ((congrArg (fun (h : M) => (op (op h (i1 c900)) (i1 c900))) s4_14) : (op (op (i1 c900) (i1 c900)) (i1 c900)) = (op (op (i1 c901) (i1 c900)) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901) h) (i1 c900))) s4_14) : (op (op (i1 c901) (i1 c900)) (i1 c900)) = (op (op (i1 c901) (i1 c901)) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901) (i1 c901)) h)) s4_14) : (op (op (i1 c901) (i1 c901)) (i1 c900)) = (op (op (i1 c901) (i1 c901)) (i1 c901)))).trans ((s4_6 c901) : (op (op (i1 c901) (i1 c901)) (i1 c901)) = c901))
    exact (s4_22 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) (i2 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op (op x1 x2) x2) (op x3 x2)) x0))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op x0 (op x0 (op (op (op (op x1 x2) x2) (op x3 x2)) x0))) = x2)
    have s6_8 : ∀ (x0 : M), (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op (op (i2 x0 x1) (i2 x0 x1)) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (op (i2 x0 x1) (i2 x0 x1)) x1) = x0)
    have s6_15 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x2 (i1 x1))) x0))) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op h (op x2 (i1 x1))) x0)))) (s6_8 x1).symm) : (op x0 (op x0 (op (op x1 (op x2 (i1 x1))) x0))) = (op x0 (op x0 (op (op (op (op (i1 x1) (i1 x1)) (i1 x1)) (op x2 (i1 x1))) x0)))).trans ((s6_7 x0 (i1 x1) (i1 x1) x2) : (op x0 (op x0 (op (op (op (op (i1 x1) (i1 x1)) (i1 x1)) (op x2 (i1 x1))) x0))) = (i1 x1)))
    have s6_23 : ∀ (x0 x1 : M), (op x0 (op x0 (op (op x1 x1) x0))) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 h) x0)))) (s6_8 x1).symm) : (op x0 (op x0 (op (op x1 x1) x0))) = (op x0 (op x0 (op (op x1 (op (op (i1 x1) (i1 x1)) (i1 x1))) x0)))).trans ((s6_15 x0 x1 (op (i1 x1) (i1 x1))) : (op x0 (op x0 (op (op x1 (op (op (i1 x1) (i1 x1)) (i1 x1))) x0))) = (i1 x1)))
    have s6_28 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x1)) = x1 := fun x0 x1 => (((s6_23 x0 (op (op x0 x1) x1)).symm : (i1 (op (op x0 x1) x1)) = (op x0 (op x0 (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) x0)))).trans ((s6_7 x0 x0 x1 (op x0 x1)) : (op x0 (op x0 (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) x0))) = x1))
    have s6_38 : ∀ (x0 x1 : M), (i1 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op h x1))) (s6_10 x0 x1).symm) : (i1 (op x0 x1)) = (i1 (op (op (op (i2 x0 x1) (i2 x0 x1)) x1) x1))).trans ((s6_28 (op (i2 x0 x1) (i2 x0 x1)) x1) : (i1 (op (op (op (i2 x0 x1) (i2 x0 x1)) x1) x1)) = x1))
    have s6_45 : ∀ (x0 x1 : M), (i1 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (s6_10 x0 x1).symm) : (i1 x0) = (i1 (op (op (i2 x0 x1) (i2 x0 x1)) x1))).trans ((s6_38 (op (i2 x0 x1) (i2 x0 x1)) x1) : (i1 (op (op (i2 x0 x1) (i2 x0 x1)) x1)) = x1))
    exact (((s6_45 c900 c900).symm : c900 = (i1 c900)).trans ((s6_45 c900 c901) : (i1 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op (i3 x2 x1) x1) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x0 x1) x0) x1) x0 (e6 x1 (op (op x0 x1) x0))
  have e10 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op (op x1 x2) x2) (op x3 x2)) x0))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op x0 (op x0 (op (op (op (op x1 x2) x2) (op x3 x2)) x0))) = x2)
  have e16 : ∀ (x0 x1 : M), (i3 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op (op x0 x1) x0) x1) = x0)
  obtain ⟨d1, e20⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e21 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e20 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e238 : ∀ (x0 x1 x3 x4 : M), (op x0 (op (op (op (op x1 (op x0 x4)) (op x0 x4)) (op x3 (op x0 x4))) x0)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op (op (op x1 h) h) (op x3 h)) x0)), (e10 x0 x1 h x3)⟩) (op x0 (op (op (op (op x1 (op x0 x4)) (op x0 x4)) (op x3 (op x0 x4))) x0)) x4 (e10 x0 x1 (op x0 x4) x3)
  obtain ⟨d2, e239⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (op (op (op x0 x0) x0) (op x0 x0)) x1)) := ⟨fun x0 x1 => (op x1 (op (op (op (op x0 x0) x0) (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e241 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e239 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op (op (op (op x1 x1) x1) (op x1 x1)) x0)))).trans ((e10 x0 x1 x1 x1) : (op x0 (op x0 (op (op (op (op x1 x1) x1) (op x1 x1)) x0))) = x1))
  have e242 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e239 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (op (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) (op (op x0 x1) (op x0 x1))) x0))).trans ((e238 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) (op (op x0 x1) (op x0 x1))) x0)) = x1))
  have e250 : ∀ (x0 x1 x3 x4 : M), (op (op (op x1 (op x0 (op x0 (op x4 x0)))) (op x0 (op x0 (op x4 x0)))) (op x3 (op x0 (op x0 (op x4 x0))))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(op (op (op x1 h) h) (op x3 h)), (e10 x0 x1 h x3)⟩) (op (op (op x1 (op x0 (op x0 (op x4 x0)))) (op x0 (op x0 (op x4 x0)))) (op x3 (op x0 (op x0 (op x4 x0))))) x4 (e10 x0 x1 (op x0 (op x0 (op x4 x0))) x3)
  obtain ⟨d4, e251⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (op (op x0 x0) x0) (op x0 x0)) := ⟨fun x0 => (op (op (op x0 x0) x0) (op x0 x0)), fun x0 => rfl⟩
  have e252 : ∀ (x0 : M), (op (d1 x0) (op x0 x0)) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (op h (op x0 x0))) (e21 x0).symm) : (op (d1 x0) (op x0 x0)) = (op (op (op x0 x0) x0) (op x0 x0))).trans ((e251 x0).symm : (op (op (op x0 x0) x0) (op x0 x0)) = (d4 x0)))
  have e253 : ∀ (x0 x1 : M), (op x0 (op x0 (op (d4 x1) x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e251 x1)) : (op x0 (op x0 (op (d4 x1) x0))) = (op x0 (op x0 (op (op (op (op x1 x1) x1) (op x1 x1)) x0)))).trans ((e10 x0 x1 x1 x1) : (op x0 (op x0 (op (op (op (op x1 x1) x1) (op x1 x1)) x0))) = x1))
  have e254 : ∀ (x0 x1 : M), (d4 (op x0 (op x0 (op x1 x0)))) = x1 := fun x0 x1 => (((e251 (op x0 (op x0 (op x1 x0)))) : (d4 (op x0 (op x0 (op x1 x0)))) = (op (op (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))) (op x0 (op x0 (op x1 x0)))) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))))).trans ((e250 x0 (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))) x1) : (op (op (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))) (op x0 (op x0 (op x1 x0)))) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) = x1))
  have e300 : ∀ (x0 x1 : M), (i3 (op x0 x1) (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op h x1) (d2 x0 x1))) (e241 x1 x0).symm) : (i3 (op x0 x1) (d2 x0 x1)) = (i3 (op (op x1 (d2 x0 x1)) x1) (d2 x0 x1))).trans ((e16 x1 (d2 x0 x1)) : (i3 (op (op x1 (d2 x0 x1)) x1) (d2 x0 x1)) = x1))
  have e333 : ∀ (x0 : M), (d2 (d1 x0) (op x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h (op x0 x0))) (e21 x0).symm) : (d2 (d1 x0) (op x0 x0)) = (d2 (op (op x0 x0) x0) (op x0 x0))).trans ((e242 (op x0 x0) x0) : (d2 (op (op x0 x0) x0) (op x0 x0)) = x0))
  have e391 : ∀ (x0 x2 : M), (op (d4 (op x0 (op x0 x2))) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d4 h) x0), (e253 x0 h)⟩) (op (d4 (op x0 (op x0 x2))) x0) x2 (e253 x0 (op x0 (op x0 x2)))
  have e392 : ∀ (x0 x1 : M), (op (d4 (op x0 (op x0 x1))) x0) = x1 := fun x0 x1 => ((e391 x0 x1) : (op (d4 (op x0 (op x0 x1))) x0) = x1)
  have e446 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) (op x2 x1)) = (d4 x1) := fun x0 x1 x2 => (((e254 x0 (op (op (op x0 x1) x1) (op x2 x1))).symm : (op (op (op x0 x1) x1) (op x2 x1)) = (d4 (op x0 (op x0 (op (op (op (op x0 x1) x1) (op x2 x1)) x0))))).trans ((congrArg (fun (h : M) => (d4 h)) (e10 x0 x0 x1 x2)) : (d4 (op x0 (op x0 (op (op (op (op x0 x1) x1) (op x2 x1)) x0)))) = (d4 x1)))
  have e648 : ∀ (x0 x1 : M), (d2 x0 (d4 (op x1 (op x1 x0)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d4 (op x1 (op x1 x0))))) (e392 x1 x0).symm) : (d2 x0 (d4 (op x1 (op x1 x0)))) = (d2 (op (d4 (op x1 (op x1 x0))) x1) (d4 (op x1 (op x1 x0))))).trans ((e242 (d4 (op x1 (op x1 x0))) x1) : (d2 (op (d4 (op x1 (op x1 x0))) x1) (d4 (op x1 (op x1 x0)))) = x1))
  have e731 : ∀ (x0 : M), (i3 (d4 x0) x0) = (op x0 x0) := fun x0 => ((((congrArg (fun (h : M) => (i3 (d4 x0) h)) (e333 x0).symm) : (i3 (d4 x0) x0) = (i3 (d4 x0) (d2 (d1 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (i3 h (d2 (d1 x0) (op x0 x0)))) (e252 x0).symm) : (i3 (d4 x0) (d2 (d1 x0) (op x0 x0))) = (i3 (op (d1 x0) (op x0 x0)) (d2 (d1 x0) (op x0 x0))))).trans ((e300 (d1 x0) (op x0 x0)) : (i3 (op (d1 x0) (op x0 x0)) (d2 (d1 x0) (op x0 x0))) = (op x0 x0)))
  obtain ⟨d6, e892⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d4 (op x0 (op x0 x1))) := ⟨fun x0 x1 => (d4 (op x0 (op x0 x1))), fun x0 x1 => rfl⟩
  have e894 : ∀ (x0 x1 : M), (d2 x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e892 x1 x0)) : (d2 x0 (d6 x1 x0)) = (d2 x0 (d4 (op x1 (op x1 x0))))).trans ((e648 x0 x1) : (d2 x0 (d4 (op x1 (op x1 x0)))) = x1))
  have e909 : ∀ (x0 x1 : M), (op (d6 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d6 x0 x1) h)) (e894 x1 x0).symm) : (op (d6 x0 x1) x0) = (op (d6 x0 x1) (d2 x1 (d6 x0 x1)))).trans ((e241 (d6 x0 x1) x1) : (op (d6 x0 x1) (d2 x1 (d6 x0 x1))) = x1))
  have e4751 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => ((((e731 x0).symm : (op x0 x0) = (i3 (d4 x0) x0)).trans ((congrArg (fun (h : M) => (i3 h x0)) (e446 x1 x0 x1).symm) : (i3 (d4 x0) x0) = (i3 (op (op (op x1 x0) x0) (op x1 x0)) x0))).trans ((e16 (op x1 x0) x0) : (i3 (op (op (op x1 x0) x0) (op x1 x0)) x0) = (op x1 x0)))
  have e4864 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((e4751 x0 (d6 x0 x1)) : (op x0 x0) = (op (d6 x0 x1) x0)).trans ((e909 x0 x1) : (op (d6 x0 x1) x0) = x1))
  intro ua ub
  exact (e4864 ua ua).symm.trans (e4864 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op (op x2 x0) x0) (op x3 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

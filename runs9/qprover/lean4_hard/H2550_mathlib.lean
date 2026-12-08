import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op (op x0 x0) (op x1 x1))) (op x2 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op (op x0 x0) (op x1 x1))) (op x2 x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op x2 x0))) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op c900 (op (op c900 (op (op c900 c900) (op c900 c900))) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op c900 (op (op c900 (op h (op c900 c900))) (op c900 c900)))) s2_4) : (op c900 (op (op c900 (op (op c900 c900) (op c900 c900))) (op c900 c900))) = (op c900 (op (op c900 (op (op c901 c901) (op c900 c900))) (op c900 c900))))).trans ((s2_3 c900 c901 c900) : (op c900 (op (op c900 (op (op c901 c901) (op c900 c900))) (op c900 c900))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op x2 x0))) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_11 : ∀ (x0 x1 : M), (op (i1 x0) (op (op (i1 x0) (op (op x1 x1) x0)) x0)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (i1 x0) (op (op (i1 x0) (op (op x1 x1) h)) x0))) (s4_6 x0).symm) : (op (i1 x0) (op (op (i1 x0) (op (op x1 x1) x0)) x0)) = (op (i1 x0) (op (op (i1 x0) (op (op x1 x1) (op (i1 x0) (i1 x0)))) x0))).trans ((congrArg (fun (h : M) => (op (i1 x0) (op (op (i1 x0) (op (op x1 x1) (op (i1 x0) (i1 x0)))) h))) (s4_6 x0).symm) : (op (i1 x0) (op (op (i1 x0) (op (op x1 x1) (op (i1 x0) (i1 x0)))) x0)) = (op (i1 x0) (op (op (i1 x0) (op (op x1 x1) (op (i1 x0) (i1 x0)))) (op (i1 x0) (i1 x0)))))).trans ((s4_5 (i1 x0) x1 (i1 x0)) : (op (i1 x0) (op (op (i1 x0) (op (op x1 x1) (op (i1 x0) (i1 x0)))) (op (i1 x0) (i1 x0)))) = x1))
    have s4_12 : ∀ (x0 x1 : M), (op (i1 x0) (op (op (i1 x0) (op x1 x0)) x0)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i1 x0) (op (op (i1 x0) (op h x0)) x0))) (s4_6 x1).symm) : (op (i1 x0) (op (op (i1 x0) (op x1 x0)) x0)) = (op (i1 x0) (op (op (i1 x0) (op (op (i1 x1) (i1 x1)) x0)) x0))).trans ((s4_11 x0 (i1 x1)) : (op (i1 x0) (op (op (i1 x0) (op (op (i1 x1) (i1 x1)) x0)) x0)) = (i1 x1)))
    have s4_15 : (i1 c900) = (i1 c901) := ((((s4_12 c910 c900).symm : (i1 c900) = (op (i1 c910) (op (op (i1 c910) (op c900 c910)) c910))).trans ((congrArg (fun (h : M) => (op (i1 c910) (op (op (i1 c910) h) c910))) s4_8) : (op (i1 c910) (op (op (i1 c910) (op c900 c910)) c910)) = (op (i1 c910) (op (op (i1 c910) (op c901 c910)) c910)))).trans ((s4_12 c910 c901) : (op (i1 c910) (op (op (i1 c910) (op c901 c910)) c910)) = (i1 c901)))
    have s4_18 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_15) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_15) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_18 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op x2 x0))) = x1)
    have s6_10 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
    have s6_18 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) h))) (s6_10 x2 x0).symm) : (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) x2)) = (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op (i2 x2 x0) x0)))).trans ((s6_7 x0 x1 (i2 x2 x0)) : (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op (i2 x2 x0) x0))) = x1))
    have s6_88 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_18 (op x0 (op (op x2 x2) (op x0 x0))) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x0 (op (op x2 x2) (op x0 x0))) (op (op (op x0 (op (op x2 x2) (op x0 x0))) (op (op x1 x1) (op (op x0 (op (op x2 x2) (op x0 x0))) (op x0 (op (op x2 x2) (op x0 x0)))))) x0)))).trans ((s6_18 x0 x2 (op (op (op x0 (op (op x2 x2) (op x0 x0))) (op (op x1 x1) (op (op x0 (op (op x2 x2) (op x0 x0))) (op x0 (op (op x2 x2) (op x0 x0)))))) x0)) : (op x0 (op (op x0 (op (op x2 x2) (op x0 x0))) (op (op (op x0 (op (op x2 x2) (op x0 x0))) (op (op x1 x1) (op (op x0 (op (op x2 x2) (op x0 x0))) (op x0 (op (op x2 x2) (op x0 x0)))))) x0))) = x2))
    exact (((s6_88 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_88 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x1 x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x1 x0) x1) x0 (e6 x1 (op x1 x0))
  have j8 : ∀ (c910 c900 c901 : M), (op c900 (op (op c910 c910) (op c900 c900))) = (op c901 (op (op c910 c910) (op c901 c901))) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op x2 x0))) = x1)
    have s8_12 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
    have s8_14 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
    have s8_24 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) h))) (s8_12 x2 x0).symm) : (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) x2)) = (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op (i2 x2 x0) x0)))).trans ((s8_9 x0 x1 (i2 x2 x0)) : (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op (i2 x2 x0) x0))) = x1))
    have s8_178 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s8_14 (op x0 (op (op x2 x2) (op x0 x0))) x1).symm) : (op x0 x1) = (op x0 (op (op x0 (op (op x2 x2) (op x0 x0))) (i3 x1 (op x0 (op (op x2 x2) (op x0 x0))))))).trans ((s8_24 x0 x2 (i3 x1 (op x0 (op (op x2 x2) (op x0 x0))))) : (op x0 (op (op x0 (op (op x2 x2) (op x0 x0))) (i3 x1 (op x0 (op (op x2 x2) (op x0 x0)))))) = x2))
    exact (((s8_178 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s8_178 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (i4 x2 x1) (op (op x1 x1) (op (i4 x2 x1) (i4 x2 x1)))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x1 x1) (op x0 x0)))) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x1 x1) (op x0 x0)))) (fun a b h => j8 x1 a b h) x2)⟩
  have e9 : ∀ (x0 x1 : M), (i4 (op x0 (op (op x1 x1) (op x0 x0))) x1) = x0 := fun x0 x1 => j8 x1 (i4 (op x0 (op (op x1 x1) (op x0 x0))) x1) x0 (e8 x1 (op x0 (op (op x1 x1) (op x0 x0))))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op x2 x0))) = x1)
  have e15 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e16 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e17 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  have e20 : ∀ (x0 x1 : M), (i3 (op x0 x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op x0 x1) x0) = x1)
  have e22 : ∀ (x0 x1 : M), (i4 (op x0 (op (op x1 x1) (op x0 x0))) x1) = x0 := fun x0 x1 => ((e9 x0 x1) : (i4 (op x0 (op (op x1 x1) (op x0 x0))) x1) = x0)
  have e38 : ∀ (x1 x2 : M), (op (i4 x2 x1) (op (op x1 x1) (op (i4 x2 x1) (i4 x2 x1)))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i4 h x1)) (fun (h : M) => ⟨(op h (op (op x1 x1) (op h h))), (e22 h x1)⟩) (op (i4 x2 x1) (op (op x1 x1) (op (i4 x2 x1) (i4 x2 x1)))) x2 (e22 (i4 x2 x1) x1)
  obtain ⟨d1, e39⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x1 x1) (op x0 x0))) := ⟨fun x0 x1 => (op x0 (op (op x1 x1) (op x0 x0))), fun x0 x1 => rfl⟩
  have e42 : ∀ (x0 x1 : M), (d1 (i4 x0 x1) x1) = x0 := fun x0 x1 => (((e39 (i4 x0 x1) x1) : (d1 (i4 x0 x1) x1) = (op (i4 x0 x1) (op (op x1 x1) (op (i4 x0 x1) (i4 x0 x1))))).trans ((e38 x1 x0) : (op (i4 x0 x1) (op (op x1 x1) (op (i4 x0 x1) (i4 x0 x1)))) = x0))
  have e43 : ∀ (x0 x1 : M), (i4 (op x0 (op x1 (op x0 x0))) (i1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 (op x0 (op h (op x0 x0))) (i1 x1))) (e15 x1).symm) : (i4 (op x0 (op x1 (op x0 x0))) (i1 x1)) = (i4 (op x0 (op (op (i1 x1) (i1 x1)) (op x0 x0))) (i1 x1))).trans ((e22 x0 (i1 x1)) : (i4 (op x0 (op (op (i1 x1) (i1 x1)) (op x0 x0))) (i1 x1)) = x0))
  have e52 : ∀ (x1 x2 : M), (op (i4 x2 (i1 x1)) (op x1 (op (i4 x2 (i1 x1)) (i4 x2 (i1 x1))))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i4 h (i1 x1))) (fun (h : M) => ⟨(op h (op x1 (op h h))), (e43 h x1)⟩) (op (i4 x2 (i1 x1)) (op x1 (op (i4 x2 (i1 x1)) (i4 x2 (i1 x1))))) x2 (e43 (i4 x2 (i1 x1)) x1)
  obtain ⟨d2, e53⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op x1 (op x0 x0))) := ⟨fun x0 x1 => (op x0 (op x1 (op x0 x0))), fun x0 x1 => rfl⟩
  have e54 : ∀ (x0 x1 : M), (op x0 (op x1 (op x0 x0))) = (d2 x0 x1) := fun x0 x1 => ((e53 x0 x1).symm : (op x0 (op x1 (op x0 x0))) = (d2 x0 x1))
  have e55 : ∀ (x0 x1 : M), (i4 (d2 x0 x1) (i1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h (i1 x1))) (e53 x0 x1)) : (i4 (d2 x0 x1) (i1 x1)) = (i4 (op x0 (op x1 (op x0 x0))) (i1 x1))).trans ((e43 x0 x1) : (i4 (op x0 (op x1 (op x0 x0))) (i1 x1)) = x0))
  have e56 : ∀ (x0 x1 : M), (d2 (i4 x0 (i1 x1)) x1) = x0 := fun x0 x1 => (((e53 (i4 x0 (i1 x1)) x1) : (d2 (i4 x0 (i1 x1)) x1) = (op (i4 x0 (i1 x1)) (op x1 (op (i4 x0 (i1 x1)) (i4 x0 (i1 x1)))))).trans ((e52 x1 x0) : (op (i4 x0 (i1 x1)) (op x1 (op (i4 x0 (i1 x1)) (i4 x0 (i1 x1))))) = x0))
  have e63 : ∀ (x0 x1 : M), (d1 x0 (i1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (i1 x1))) (e55 x0 x1).symm) : (d1 x0 (i1 x1)) = (d1 (i4 (d2 x0 x1) (i1 x1)) (i1 x1))).trans ((e42 (d2 x0 x1) (i1 x1)) : (d1 (i4 (d2 x0 x1) (i1 x1)) (i1 x1)) = (d2 x0 x1)))
  have e66 : ∀ (x0 x1 : M), (op (i1 x0) (op x1 x0)) = (d2 (i1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i1 x0) (op x1 h))) (e15 x0).symm) : (op (i1 x0) (op x1 x0)) = (op (i1 x0) (op x1 (op (i1 x0) (i1 x0))))).trans ((e54 (i1 x0) x1) : (op (i1 x0) (op x1 (op (i1 x0) (i1 x0)))) = (d2 (i1 x0) x1)))
  have e69 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (i3 (d2 x1 x0) x1) := fun x0 x1 => (((e20 x1 (op x0 (op x1 x1))).symm : (op x0 (op x1 x1)) = (i3 (op x1 (op x0 (op x1 x1))) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e54 x1 x0)) : (i3 (op x1 (op x0 (op x1 x1))) x1) = (i3 (d2 x1 x0) x1)))
  have e71 : ∀ (x0 x1 : M), (d2 x0 (op x1 x1)) = (d1 x0 x1) := fun x0 x1 => (((e63 x0 (op x1 x1)).symm : (d2 x0 (op x1 x1)) = (d1 x0 (i1 (op x1 x1)))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e16 x1)) : (d1 x0 (i1 (op x1 x1))) = (d1 x0 x1)))
  have e86 : ∀ (x0 : M), (i1 (i3 (d1 x0 x0) x0)) = (op x0 x0) := fun x0 => ((((congrArg (fun (h : M) => (i1 (i3 h x0))) (e71 x0 x0).symm) : (i1 (i3 (d1 x0 x0) x0)) = (i1 (i3 (d2 x0 (op x0 x0)) x0))).trans ((congrArg (fun (h : M) => (i1 h)) (e69 (op x0 x0) x0).symm) : (i1 (i3 (d2 x0 (op x0 x0)) x0)) = (i1 (op (op x0 x0) (op x0 x0))))).trans ((e16 (op x0 x0)) : (i1 (op (op x0 x0) (op x0 x0))) = (op x0 x0)))
  have e97 : ∀ (x0 : M), (i1 (i3 (d2 (i1 x0) x0) (i1 x0))) = x0 := fun x0 => ((((congrArg (fun (h : M) => (i1 (i3 h (i1 x0)))) (e63 (i1 x0) x0).symm) : (i1 (i3 (d2 (i1 x0) x0) (i1 x0))) = (i1 (i3 (d1 (i1 x0) (i1 x0)) (i1 x0)))).trans ((e86 (i1 x0)) : (i1 (i3 (d1 (i1 x0) (i1 x0)) (i1 x0))) = (op (i1 x0) (i1 x0)))).trans ((e15 x0) : (op (i1 x0) (i1 x0)) = x0))
  obtain ⟨d3, e100⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (i3 (d2 (i1 x0) x0) (i1 x0)) := ⟨fun x0 => (i3 (d2 (i1 x0) x0) (i1 x0)), fun x0 => rfl⟩
  have e102 : ∀ (x0 : M), (i1 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e100 x0)) : (i1 (d3 x0)) = (i1 (i3 (d2 (i1 x0) x0) (i1 x0)))).trans ((e97 x0) : (i1 (i3 (d2 (i1 x0) x0) (i1 x0))) = x0))
  have e115 : ∀ (x0 : M), (op x0 x0) = (d3 x0) := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e102 x0).symm) : (op x0 x0) = (op x0 (i1 (d3 x0)))).trans ((congrArg (fun (h : M) => (op h (i1 (d3 x0)))) (e102 x0).symm) : (op x0 (i1 (d3 x0))) = (op (i1 (d3 x0)) (i1 (d3 x0))))).trans ((e15 (d3 x0)) : (op (i1 (d3 x0)) (i1 (d3 x0))) = (d3 x0)))
  have e120 : ∀ (x0 x1 : M), (d2 x0 (d3 x1)) = (d1 x0 x1) := fun x0 x1 => (((e63 x0 (d3 x1)).symm : (d2 x0 (d3 x1)) = (d1 x0 (i1 (d3 x1)))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e102 x1)) : (d1 x0 (i1 (d3 x1))) = (d1 x0 x1)))
  have e121 : ∀ (x0 x1 : M), (op x0 (op x1 (d3 x0))) = (d2 x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (op x1 (d3 x0)))) (e102 x0).symm) : (op x0 (op x1 (d3 x0))) = (op (i1 (d3 x0)) (op x1 (d3 x0)))).trans ((e66 (d3 x0) x1) : (op (i1 (d3 x0)) (op x1 (d3 x0))) = (d2 (i1 (d3 x0)) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e102 x0)) : (d2 (i1 (d3 x0)) x1) = (d2 x0 x1)))
  have e245 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x0 x1) (op x2 x0))) = x1 := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (e120 x0 x1).symm) : (op x0 (op (d1 x0 x1) (op x2 x0))) = (op x0 (op (d2 x0 (d3 x1)) (op x2 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (e121 x0 (d3 x1)).symm) : (op x0 (op (d2 x0 (d3 x1)) (op x2 x0))) = (op x0 (op (op x0 (op (d3 x1) (d3 x0))) (op x2 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x0 (op (d3 x1) h)) (op x2 x0)))) (e115 x0).symm) : (op x0 (op (op x0 (op (d3 x1) (d3 x0))) (op x2 x0))) = (op x0 (op (op x0 (op (d3 x1) (op x0 x0))) (op x2 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x0 (op h (op x0 x0))) (op x2 x0)))) (e115 x1).symm) : (op x0 (op (op x0 (op (d3 x1) (op x0 x0))) (op x2 x0))) = (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op x2 x0))))).trans ((e14 x0 x1 x2) : (op x0 (op (op x0 (op (op x1 x1) (op x0 x0))) (op x2 x0))) = x1))
  obtain ⟨d4, e247⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (d1 x1 x0) (op x0 x1)) := ⟨fun x0 x1 => (op (d1 x1 x0) (op x0 x1)), fun x0 x1 => rfl⟩
  have e249 : ∀ (x0 x1 : M), (op x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e247 x1 x0)) : (op x0 (d4 x1 x0)) = (op x0 (op (d1 x0 x1) (op x1 x0)))).trans ((e245 x0 x1 x1) : (op x0 (op (d1 x0 x1) (op x1 x0))) = x1))
  have e254 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x0 x1) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (d1 x0 x1) h))) (e17 x2 x0).symm) : (op x0 (op (d1 x0 x1) x2)) = (op x0 (op (d1 x0 x1) (op (i2 x2 x0) x0)))).trans ((e245 x0 x1 (i2 x2 x0)) : (op x0 (op (d1 x0 x1) (op (i2 x2 x0) x0))) = x1))
  have e262 : ∀ (x0 x1 : M), (d2 x0 (d1 x0 x1)) = x1 := fun x0 x1 => ((((e121 x0 (d1 x0 x1)).symm : (d2 x0 (d1 x0 x1)) = (op x0 (op (d1 x0 x1) (d3 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op (d1 x0 x1) h))) (e115 x0).symm) : (op x0 (op (d1 x0 x1) (d3 x0))) = (op x0 (op (d1 x0 x1) (op x0 x0))))).trans ((e245 x0 x1 x0) : (op x0 (op (d1 x0 x1) (op x0 x0))) = x1))
  have e415 : ∀ (x0 x1 : M), (d2 (i4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (i4 x0 x1) h)) (e42 x0 x1).symm) : (d2 (i4 x0 x1) x0) = (d2 (i4 x0 x1) (d1 (i4 x0 x1) x1))).trans ((e262 (i4 x0 x1) x1) : (d2 (i4 x0 x1) (d1 (i4 x0 x1) x1)) = x1))
  have e443 : ∀ (x0 : M), (i1 x0) = x0 := fun x0 => (((e415 x0 (i1 x0)).symm : (i1 x0) = (d2 (i4 x0 (i1 x0)) x0)).trans ((e56 x0 x0) : (d2 (i4 x0 (i1 x0)) x0) = x0))
  have e456 : ∀ (x0 x1 : M), (i4 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 (d2 x0 x1) h)) (e443 x1).symm) : (i4 (d2 x0 x1) x1) = (i4 (d2 x0 x1) (i1 x1))).trans ((e55 x0 x1) : (i4 (d2 x0 x1) (i1 x1)) = x0))
  have e459 : ∀ (x0 x1 : M), (d1 x0 x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e456 x0 x1).symm) : (d1 x0 x1) = (d1 (i4 (d2 x0 x1) x1) x1)).trans ((e42 (d2 x0 x1) x1) : (d1 (i4 (d2 x0 x1) x1) x1) = (d2 x0 x1)))
  have e470 : ∀ (x0 x1 x2 : M), (op x0 (op (d2 x0 x1) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x2))) (e459 x0 x1).symm) : (op x0 (op (d2 x0 x1) x2)) = (op x0 (op (d1 x0 x1) x2))).trans ((e254 x0 x1 x2) : (op x0 (op (d1 x0 x1) x2)) = x1))
  have e477 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e249 (d2 x0 x2) x1).symm) : (op x0 x1) = (op x0 (op (d2 x0 x2) (d4 x1 (d2 x0 x2))))).trans ((e470 x0 x2 (d4 x1 (d2 x0 x2))) : (op x0 (op (d2 x0 x2) (d4 x1 (d2 x0 x2)))) = x2))
  intro ua ub
  exact (e477 ua ua ua).symm.trans (e477 ua ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op (op x1 x1) (op x0 x0)) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op (op x1 x1) (op x0 x0)) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

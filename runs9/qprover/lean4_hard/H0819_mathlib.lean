import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 (op x2 x3)) x1) x1)) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 (op x2 x3)) x1) x1)) x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op (op x2 (op x2 x3)) x0) x0)) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op (op x2 (op x2 x3)) x0) x0)) x0)) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_6 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op (op x2 x3) x0) x0)) x0)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op (op (op x2 h) x0) x0)) x0))) (s2_3 x2 x3 x0 x0).symm) : (op x0 (op (op x1 (op (op (op x2 x3) x0) x0)) x0)) = (op x0 (op (op x1 (op (op (op x2 (op x2 (op (op x3 (op (op (op x0 (op x0 x0)) x2) x2)) x2))) x0) x0)) x0))).trans ((s2_3 x0 x1 x2 (op (op x3 (op (op (op x0 (op x0 x0)) x2) x2)) x2)) : (op x0 (op (op x1 (op (op (op x2 (op x2 (op (op x3 (op (op (op x0 (op x0 x0)) x2) x2)) x2))) x0) x0)) x0)) = x1))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op (op h x0) x0)) x0))) (s2_6 x0 x2 x0 x0).symm) : (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = (op x0 (op (op x1 (op (op (op x0 (op (op x2 (op (op (op x0 x0) x0) x0)) x0)) x0) x0)) x0))).trans ((s2_6 x0 x1 x0 (op (op x2 (op (op (op x0 x0) x0) x0)) x0)) : (op x0 (op (op x1 (op (op (op x0 (op (op x2 (op (op (op x0 x0) x0) x0)) x0)) x0) x0)) x0)) = x1))
    have s2_8 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op x0 (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op h (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2)))) (s2_7 x2 x0 x1).symm) : (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op x0 (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2))) = (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op (op x2 (op (op x0 (op (op x1 x2) x2)) x2)) (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2)))).trans ((s2_7 (op (op x0 (op (op x1 x2) x2)) x2) x3 x2) : (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op (op x2 (op (op x0 (op (op x1 x2) x2)) x2)) (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2))) = x3))
    have s2_9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 x0) (op (op x0 (op (op x1 x0) x0)) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 h) (op (op x0 (op (op x1 x0) x0)) x0)))) (s2_7 x0 x0 x1).symm) : (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 x0) (op (op x0 (op (op x1 x0) x0)) x0))) = (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 (op x0 (op (op x0 (op (op x1 x0) x0)) x0))) (op (op x0 (op (op x1 x0) x0)) x0)))).trans ((s2_8 x0 x1 x0 x2) : (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 (op x0 (op (op x0 (op (op x1 x0) x0)) x0))) (op (op x0 (op (op x1 x0) x0)) x0))) = x2))
    have s2_10 : c900 = c901 := ((((s2_9 c910 c900 c900).symm : c900 = (op (op (op c910 (op (op c900 c910) c910)) c910) (op (op c900 c910) (op (op c910 (op (op c900 c910) c910)) c910)))).trans ((congrArg (fun (h : M) => (op (op (op c910 (op (op c900 c910) c910)) c910) (op h (op (op c910 (op (op c900 c910) c910)) c910)))) s2_4) : (op (op (op c910 (op (op c900 c910) c910)) c910) (op (op c900 c910) (op (op c910 (op (op c900 c910) c910)) c910))) = (op (op (op c910 (op (op c900 c910) c910)) c910) (op (op c901 c910) (op (op c910 (op (op c900 c910) c910)) c910))))).trans ((s2_9 c910 c900 c901) : (op (op (op c910 (op (op c900 c910) c910)) c910) (op (op c901 c910) (op (op c910 (op (op c900 c910) c910)) c910))) = c901))
    exact (s2_10 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op (op x2 (op x2 x3)) x0) x0)) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op (op x2 (op x2 x3)) x0) x0)) x0)) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_13 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op (op x2 x3) x0) x0)) x0)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op (op (op x2 h) x0) x0)) x0))) (s4_5 x2 x3 x0 x0).symm) : (op x0 (op (op x1 (op (op (op x2 x3) x0) x0)) x0)) = (op x0 (op (op x1 (op (op (op x2 (op x2 (op (op x3 (op (op (op x0 (op x0 x0)) x2) x2)) x2))) x0) x0)) x0))).trans ((s4_5 x0 x1 x2 (op (op x3 (op (op (op x0 (op x0 x0)) x2) x2)) x2)) : (op x0 (op (op x1 (op (op (op x2 (op x2 (op (op x3 (op (op (op x0 (op x0 x0)) x2) x2)) x2))) x0) x0)) x0)) = x1))
    have s4_15 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op (op h x0) x0)) x0))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = (op x0 (op (op x1 (op (op (op (i1 x2 x0) x0) x0) x0)) x0))).trans ((s4_13 x0 x1 (i1 x2 x0) x0) : (op x0 (op (op x1 (op (op (op (i1 x2 x0) x0) x0) x0)) x0)) = x1))
    have s4_18 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x0)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h x0)) x0))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 (op x2 x0)) x0)) = (op x0 (op (op x1 (op (op (i1 x2 x0) x0) x0)) x0))).trans ((s4_15 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 (op (op (i1 x2 x0) x0) x0)) x0)) = x1))
    have s4_23 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 h) x0))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x2) x0)) = (op x0 (op (op x1 (op (i1 x2 x0) x0)) x0))).trans ((s4_18 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 (op (i1 x2 x0) x0)) x0)) = x1))
    have s4_26 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (s4_18 x0 x1 x0).symm) : (op x0 (op x1 x0)) = (op x0 (op (op x0 (op (op x1 (op x0 x0)) x0)) x0))).trans ((s4_18 x0 x0 (op x1 (op x0 x0))) : (op x0 (op (op x0 (op (op x1 (op x0 x0)) x0)) x0)) = x0))
    have s4_28 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (s4_6 x1 x0).symm) : (op x0 x1) = (op x0 (op (i1 x1 x0) x0))).trans ((s4_26 x0 (i1 x1 x0)) : (op x0 (op (i1 x1 x0) x0)) = x0))
    have s4_33 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((s4_28 x0 x1).symm : x0 = (op x0 x1)).trans ((congrArg (fun (h : M) => (op x0 h)) (s4_28 x1 x0).symm) : (op x0 x1) = (op x0 (op x1 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op h x0))) (s4_28 x1 x0).symm) : (op x0 (op x1 x0)) = (op x0 (op (op x1 x0) x0)))).trans ((s4_23 x0 x1 x0) : (op x0 (op (op x1 x0) x0)) = x1))
    exact (((s4_33 c900 c900).symm : c900 = c900).trans ((s4_33 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op (op x2 (op x2 x3)) x0) x0)) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op (op x2 (op x2 x3)) x0) x0)) x0)) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_12 : (op c900 (op c900 c910)) = (op c901 (op c901 c910)) := (hyp : (op c900 (op c900 c910)) = (op c901 (op c901 c910)))
    have s6_21 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op (op x2 x3) x0) x0)) x0)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op (op (op x2 h) x0) x0)) x0))) (s6_10 x2 x3).symm) : (op x0 (op (op x1 (op (op (op x2 x3) x0) x0)) x0)) = (op x0 (op (op x1 (op (op (op x2 (op x2 (i2 x3 x2))) x0) x0)) x0))).trans ((s6_7 x0 x1 x2 (i2 x3 x2)) : (op x0 (op (op x1 (op (op (op x2 (op x2 (i2 x3 x2))) x0) x0)) x0)) = x1))
    have s6_25 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op (op h x0) x0)) x0))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = (op x0 (op (op x1 (op (op (op (i1 x2 x0) x0) x0) x0)) x0))).trans ((s6_21 x0 x1 (i1 x2 x0) x0) : (op x0 (op (op x1 (op (op (op (i1 x2 x0) x0) x0) x0)) x0)) = x1))
    have s6_30 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x0)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h x0)) x0))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 (op x2 x0)) x0)) = (op x0 (op (op x1 (op (op (i1 x2 x0) x0) x0)) x0))).trans ((s6_25 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 (op (op (i1 x2 x0) x0) x0)) x0)) = x1))
    have s6_41 : c900 = c901 := ((((s6_30 c910 c900 c900).symm : c900 = (op c910 (op (op c900 (op c900 c910)) c910))).trans ((congrArg (fun (h : M) => (op c910 (op h c910))) s6_12) : (op c910 (op (op c900 (op c900 c910)) c910)) = (op c910 (op (op c901 (op c901 c910)) c910)))).trans ((s6_30 c910 c901 c901) : (op c910 (op (op c901 (op c901 c910)) c910)) = c901))
    exact (s6_41 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (i3 x2 x1) (op (i3 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j6 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op (op x2 (op x2 x3)) x0) x0)) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op (op x2 (op x2 x3)) x0) x0)) x0)) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e13 : ∀ (x0 x1 : M), (op (i3 x0 x1) (op (i3 x0 x1) x1)) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (i3 x0 x1) (op (i3 x0 x1) x1)) = x0)
  have e40 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 x4) (op (op (op x2 (op x2 x3)) x0) x0)) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op (op (op x2 (op x2 x3)) x0) x0)) x0), (e8 x0 h x2 x3)⟩) (op (op (op x0 x4) (op (op (op x2 (op x2 x3)) x0) x0)) x0) x4 (e8 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e41⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op (op (op x0 (op x0 x0)) x1) x1)) x1) := ⟨fun x0 x1 => (op (op x0 (op (op (op x0 (op x0 x0)) x1) x1)) x1), fun x0 x1 => rfl⟩
  have e43 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e41 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op (op (op x1 (op x1 x1)) x0) x0)) x0))).trans ((e8 x0 x1 x1 x1) : (op x0 (op (op x1 (op (op (op x1 (op x1 x1)) x0) x0)) x0)) = x1))
  have e44 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e41 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0) x0)) x0)).trans ((e40 x0 (op x0 x1) (op x0 x1) x1) : (op (op (op x0 x1) (op (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0) x0)) x0) = x1))
  obtain ⟨d2, e47⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op (op x0 (op x0 x0)) x1) x1)) := ⟨fun x0 x1 => (op x0 (op (op (op x0 (op x0 x0)) x1) x1)), fun x0 x1 => rfl⟩
  have e49 : ∀ (x0 x1 : M), (op x0 (op (d2 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e47 x1 x0)) : (op x0 (op (d2 x1 x0) x0)) = (op x0 (op (op x1 (op (op (op x1 (op x1 x1)) x0) x0)) x0))).trans ((e8 x0 x1 x1 x1) : (op x0 (op (op x1 (op (op (op x1 (op x1 x1)) x0) x0)) x0)) = x1))
  have e60 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op (op h x0) x0)) x0))) (e13 x2 x0).symm) : (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = (op x0 (op (op x1 (op (op (op (i3 x2 x0) (op (i3 x2 x0) x0)) x0) x0)) x0))).trans ((e8 x0 x1 (i3 x2 x0) x0) : (op x0 (op (op x1 (op (op (op (i3 x2 x0) (op (i3 x2 x0) x0)) x0) x0)) x0)) = x1))
  have e83 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e44 x1 (op (d2 x0 x1) x1)).symm : (op (d2 x0 x1) x1) = (d1 (op x1 (op (d2 x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e49 x1 x0)) : (d1 (op x1 (op (d2 x0 x1) x1)) x1) = (d1 x0 x1)))
  have e215 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x0)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h x0)) x0))) (e9 x2 x0).symm) : (op x0 (op (op x1 (op x2 x0)) x0)) = (op x0 (op (op x1 (op (op (i1 x2 x0) x0) x0)) x0))).trans ((e60 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 (op (op (i1 x2 x0) x0) x0)) x0)) = x1))
  have e264 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e215 x0 x1 x0).symm) : (op x0 (op x1 x0)) = (op x0 (op (op x0 (op (op x1 (op x0 x0)) x0)) x0))).trans ((e215 x0 x0 (op x1 (op x0 x0))) : (op x0 (op (op x0 (op (op x1 (op x0 x0)) x0)) x0)) = x0))
  have e329 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e43 x1 x0).symm : x0 = (op x1 (d1 x0 x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e83 x0 x1).symm) : (op x1 (d1 x0 x1)) = (op x1 (op (d2 x0 x1) x1)))).trans ((e264 x1 (d2 x0 x1)) : (op x1 (op (d2 x0 x1) x1)) = x1))
  intro ua ub
  exact (e329 ua ua).symm.trans (e329 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op x1 (op x1 (op (op x2 x3) x3))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 x3 : M) => hL x0 x1 x3 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op x1 (op x1 (op (op x2 x3) x3))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

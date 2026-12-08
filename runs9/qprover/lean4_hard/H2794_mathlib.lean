import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 x2) (op x0 x0))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 x2) (op x0 x0))) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) (op x1 x1))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 x2) (op x1 x1))) x0) x0) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c900 c900 c900).symm : c900 = (op (op (op c900 (op (op c900 c900) (op c900 c900))) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op h (op c900 c900))) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 c900) (op c900 c900))) c900) c900) = (op (op (op c900 (op (op c901 c901) (op c900 c900))) c900) c900))).trans ((congrArg (fun (h : M) => (op (op (op c900 (op (op c901 c901) h)) c900) c900)) s2_4) : (op (op (op c900 (op (op c901 c901) (op c900 c900))) c900) c900) = (op (op (op c900 (op (op c901 c901) (op c901 c901))) c900) c900))).trans ((s2_3 c900 c901 c901) : (op (op (op c900 (op (op c901 c901) (op c901 c901))) c900) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) (op x1 x1))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 x2) (op x1 x1))) x0) x0) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s4_9 : ∀ (x0 x1 : M), (op (op (op x0 (op x1 x1)) x0) x0) = (i1 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op x0 (op x1 h)) x0) x0)) (s4_6 x1).symm) : (op (op (op x0 (op x1 x1)) x0) x0) = (op (op (op x0 (op x1 (op (i1 x1) (i1 x1)))) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 (op h (op (i1 x1) (i1 x1)))) x0) x0)) (s4_6 x1).symm) : (op (op (op x0 (op x1 (op (i1 x1) (i1 x1)))) x0) x0) = (op (op (op x0 (op (op (i1 x1) (i1 x1)) (op (i1 x1) (i1 x1)))) x0) x0))).trans ((s4_5 x0 (i1 x1) (i1 x1)) : (op (op (op x0 (op (op (i1 x1) (i1 x1)) (op (i1 x1) (i1 x1)))) x0) x0) = (i1 x1)))
    have s4_11 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (i1 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (s4_6 x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (i1 x1) (i1 x1))) x0) x0)).trans ((s4_9 x0 (i1 x1)) : (op (op (op x0 (op (i1 x1) (i1 x1))) x0) x0) = (i1 (i1 x1))))
    have s4_16 : (i1 (i1 c900)) = (i1 (i1 c901)) := ((((s4_11 c910 c900).symm : (i1 (i1 c900)) = (op (op (op c910 c900) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s4_8) : (op (op (op c910 c900) c910) c910) = (op (op (op c910 c901) c910) c910))).trans ((s4_11 c910 c901) : (op (op (op c910 c901) c910) c910) = (i1 (i1 c901))))
    have s4_18 : (i1 c900) = (i1 c901) := (((((s4_6 (i1 c900)).symm : (i1 c900) = (op (i1 (i1 c900)) (i1 (i1 c900)))).trans ((congrArg (fun (h : M) => (op h (i1 (i1 c900)))) s4_16) : (op (i1 (i1 c900)) (i1 (i1 c900))) = (op (i1 (i1 c901)) (i1 (i1 c900))))).trans ((congrArg (fun (h : M) => (op (i1 (i1 c901)) h)) s4_16) : (op (i1 (i1 c901)) (i1 (i1 c900))) = (op (i1 (i1 c901)) (i1 (i1 c901))))).trans ((s4_6 (i1 c901)) : (op (i1 (i1 c901)) (i1 (i1 c901))) = (i1 c901)))
    have s4_19 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_18) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_18) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_19 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j8 : ∀ (c910 c900 c901 : M), (op (op c910 c900) (op c910 c910)) = (op (op c910 c901) (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) (op x1 x1))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 x2) (op x1 x1))) x0) x0) = x1)
    have s8_10 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s8_11 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
    have s8_12 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s8_13 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
    have s8_24 : ∀ (x0 x1 : M), (op (op (op x0 (op x1 x1)) x0) x0) = (i1 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op x0 (op x1 h)) x0) x0)) (s8_10 x1).symm) : (op (op (op x0 (op x1 x1)) x0) x0) = (op (op (op x0 (op x1 (op (i1 x1) (i1 x1)))) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 (op h (op (i1 x1) (i1 x1)))) x0) x0)) (s8_10 x1).symm) : (op (op (op x0 (op x1 (op (i1 x1) (i1 x1)))) x0) x0) = (op (op (op x0 (op (op (i1 x1) (i1 x1)) (op (i1 x1) (i1 x1)))) x0) x0))).trans ((s8_9 x0 (i1 x1) (i1 x1)) : (op (op (op x0 (op (op (i1 x1) (i1 x1)) (op (i1 x1) (i1 x1)))) x0) x0) = (i1 x1)))
    have s8_26 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (op x2 x2))) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op h (op x2 x2))) x0) x0)) (s8_12 x2 x1).symm) : (op (op (op x0 (op x1 (op x2 x2))) x0) x0) = (op (op (op x0 (op (op x2 (i2 x1 x2)) (op x2 x2))) x0) x0)).trans ((s8_9 x0 x2 (i2 x1 x2)) : (op (op (op x0 (op (op x2 (i2 x1 x2)) (op x2 x2))) x0) x0) = x2))
    have s8_31 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (i1 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (s8_10 x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (i1 x1) (i1 x1))) x0) x0)).trans ((s8_24 x0 (i1 x1)) : (op (op (op x0 (op (i1 x1) (i1 x1))) x0) x0) = (i1 (i1 x1))))
    have s8_40 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (i1 (i1 (i2 x0 x1))) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s8_12 x1 x0).symm) : (op (op x0 x1) x1) = (op (op (op x1 (i2 x0 x1)) x1) x1)).trans ((s8_31 x1 (i2 x0 x1)) : (op (op (op x1 (i2 x0 x1)) x1) x1) = (i1 (i1 (i2 x0 x1)))))
    have s8_41 : ∀ (x0 x1 : M), (i2 (i1 (i1 x0)) (op (op x1 x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (op (op x1 x0) x1))) (s8_31 x1 x0).symm) : (i2 (i1 (i1 x0)) (op (op x1 x0) x1)) = (i2 (op (op (op x1 x0) x1) x1) (op (op x1 x0) x1))).trans ((s8_13 (op (op x1 x0) x1) x1) : (i2 (op (op (op x1 x0) x1) x1) (op (op x1 x0) x1)) = x1))
    have s8_56 : ∀ (x0 : M), (i2 (i1 (i1 x0)) (i1 (i1 (i2 x0 x0)))) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 (i1 (i1 x0)) h)) (s8_40 x0 x0).symm) : (i2 (i1 (i1 x0)) (i1 (i1 (i2 x0 x0)))) = (i2 (i1 (i1 x0)) (op (op x0 x0) x0))).trans ((s8_41 x0 x0) : (i2 (i1 (i1 x0)) (op (op x0 x0) x0)) = x0))
    have s8_63 : ∀ (x0 : M), (op (i1 (i1 (i2 x0 x0))) x0) = (i1 (i1 x0)) := fun x0 => (((congrArg (fun (h : M) => (op (i1 (i1 (i2 x0 x0))) h)) (s8_56 x0).symm) : (op (i1 (i1 (i2 x0 x0))) x0) = (op (i1 (i1 (i2 x0 x0))) (i2 (i1 (i1 x0)) (i1 (i1 (i2 x0 x0)))))).trans ((s8_12 (i1 (i1 (i2 x0 x0))) (i1 (i1 x0))) : (op (i1 (i1 (i2 x0 x0))) (i2 (i1 (i1 x0)) (i1 (i1 (i2 x0 x0))))) = (i1 (i1 x0))))
    have s8_90 : ∀ (x0 x1 : M), (i1 (i1 (op x0 (op x1 x1)))) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 (i1 h))) (s8_13 x0 (op x0 (op x1 x1))).symm) : (i1 (i1 (op x0 (op x1 x1)))) = (i1 (i1 (i2 (op x0 (op x0 (op x1 x1))) x0)))).trans ((s8_40 (op x0 (op x0 (op x1 x1))) x0).symm : (i1 (i1 (i2 (op x0 (op x0 (op x1 x1))) x0))) = (op (op (op x0 (op x0 (op x1 x1))) x0) x0))).trans ((s8_26 x0 x0 x1) : (op (op (op x0 (op x0 (op x1 x1))) x0) x0) = x1))
    have s8_91 : ∀ (x0 x1 : M), (i1 (i1 (op x0 x1))) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (i1 (op x0 h)))) (s8_10 x1).symm) : (i1 (i1 (op x0 x1))) = (i1 (i1 (op x0 (op (i1 x1) (i1 x1)))))).trans ((s8_90 x0 (i1 x1)) : (i1 (i1 (op x0 (op (i1 x1) (i1 x1))))) = (i1 x1)))
    have s8_104 : ∀ (x0 : M), (i1 (i1 (i1 x0))) = x0 := fun x0 => ((((congrArg (fun (h : M) => (i1 (i1 (i1 h)))) (s8_11 x0).symm) : (i1 (i1 (i1 x0))) = (i1 (i1 (i1 (i1 (op x0 x0)))))).trans ((congrArg (fun (h : M) => (i1 (i1 h))) (s8_63 (op x0 x0)).symm) : (i1 (i1 (i1 (i1 (op x0 x0))))) = (i1 (i1 (op (i1 (i1 (i2 (op x0 x0) (op x0 x0)))) (op x0 x0)))))).trans ((s8_90 (i1 (i1 (i2 (op x0 x0) (op x0 x0)))) x0) : (i1 (i1 (op (i1 (i1 (i2 (op x0 x0) (op x0 x0)))) (op x0 x0)))) = x0))
    have s8_144 : ∀ (x0 x1 : M), (i1 (op x0 x1)) = x1 := fun x0 x1 => ((((s8_104 (i1 (op x0 x1))).symm : (i1 (op x0 x1)) = (i1 (i1 (i1 (i1 (op x0 x1)))))).trans ((congrArg (fun (h : M) => (i1 (i1 h))) (s8_91 x0 x1)) : (i1 (i1 (i1 (i1 (op x0 x1))))) = (i1 (i1 (i1 x1))))).trans ((s8_104 x1) : (i1 (i1 (i1 x1))) = x1))
    have s8_148 : ∀ (x0 x1 : M), (i2 x0 x1) = (i1 x0) := fun x0 x1 => (((s8_144 x1 (i2 x0 x1)).symm : (i2 x0 x1) = (i1 (op x1 (i2 x0 x1)))).trans ((congrArg (fun (h : M) => (i1 h)) (s8_12 x1 x0)) : (i1 (op x1 (i2 x0 x1))) = (i1 x0)))
    have s8_152 : ∀ (x0 x1 : M), (i2 x0 x1) = x1 := fun x0 x1 => ((((s8_104 (i2 x0 x1)).symm : (i2 x0 x1) = (i1 (i1 (i1 (i2 x0 x1))))).trans ((congrArg (fun (h : M) => (i1 h)) (s8_40 x0 x1).symm) : (i1 (i1 (i1 (i2 x0 x1)))) = (i1 (op (op x0 x1) x1)))).trans ((s8_144 (op x0 x1) x1) : (i1 (op (op x0 x1) x1)) = x1))
    have s8_156 : ∀ (x0 x1 : M), (i1 x0) = x1 := fun x0 x1 => (((s8_148 x0 x1).symm : (i1 x0) = (i2 x0 x1)).trans ((s8_152 x0 x1) : (i2 x0 x1) = x1))
    exact (((s8_156 c900 c900).symm : c900 = (i1 c900)).trans ((s8_156 c900 c901) : (i1 c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i4 x2 x1)) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) (op x1 x1))) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) (op x1 x1))) (fun a b h => j8 x1 a b h) x2)⟩
  have e10 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) (op x1 x1))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 x2) (op x1 x1))) x0) x0) = x1)
  have e13 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e14 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e17 : ∀ (x0 x1 : M), (op (op x0 (i4 x1 x0)) (op x0 x0)) = x1 := fun x0 x1 => ((e8 x0 x1) : (op (op x0 (i4 x1 x0)) (op x0 x0)) = x1)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op x0 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = (d1 x0 x1) := fun x0 x1 => ((e24 x0 x1).symm : (op (op x0 x1) (op x0 x0)) = (d1 x0 x1))
  have e36 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 x1 (i2 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e13 x1 x0).symm) : (op x0 (op x1 x1)) = (op (op x1 (i2 x0 x1)) (op x1 x1))).trans ((e25 x1 (i2 x0 x1)) : (op (op x1 (i2 x0 x1)) (op x1 x1)) = (d1 x1 (i2 x0 x1))))
  have e44 : ∀ (x0 x1 : M), (d1 x0 (i4 x1 x0)) = x1 := fun x0 x1 => (((e25 x0 (i4 x1 x0)).symm : (d1 x0 (i4 x1 x0)) = (op (op x0 (i4 x1 x0)) (op x0 x0))).trans ((e17 x0 x1) : (op (op x0 (i4 x1 x0)) (op x0 x0)) = x1))
  have e84 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d1 x1 x2)) x0) x0) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op x0 (d1 x1 h)) x0) x0)) (e14 x1 x2).symm) : (op (op (op x0 (d1 x1 x2)) x0) x0) = (op (op (op x0 (d1 x1 (i2 (op x1 x2) x1))) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e36 (op x1 x2) x1).symm) : (op (op (op x0 (d1 x1 (i2 (op x1 x2) x1))) x0) x0) = (op (op (op x0 (op (op x1 x2) (op x1 x1))) x0) x0))).trans ((e10 x0 x1 x2) : (op (op (op x0 (op (op x1 x2) (op x1 x1))) x0) x0) = x1))
  have e98 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e44 x2 x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (d1 x2 (i4 x1 x2))) x0) x0)).trans ((e84 x0 x2 (i4 x1 x2)) : (op (op (op x0 (d1 x2 (i4 x1 x2))) x0) x0) = x2))
  intro ua ub
  exact (e98 ua ua ua).symm.trans (e98 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 x2) (op x0 x0))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x2) (op x1 x0)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x2) (op x1 x0)) x2) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) x1) (op x0 x2)) x1) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := (((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op c900 c900) c900) (op c900 c900)) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op c900 c900) c900) h) c900)) s2_4) : (op (op (op (op c900 c900) c900) (op c900 c900)) c900) = (op (op (op (op c900 c900) c900) (op c901 c901)) c900))).trans ((congrArg (fun (h : M) => (op (op (op h c900) (op c901 c901)) c900)) s2_4) : (op (op (op (op c900 c900) c900) (op c901 c901)) c900) = (op (op (op (op c901 c901) c900) (op c901 c901)) c900))).trans ((s2_3 c901 c900 c901) : (op (op (op (op c901 c901) c900) (op c901 c901)) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) x1) (op x0 x2)) x1) = x2)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_7 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (i1 x0) x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) (op (i1 x0) x2)) x1)) (s4_6 x0).symm) : (op (op (op x0 x1) (op (i1 x0) x2)) x1) = (op (op (op (op (i1 x0) (i1 x0)) x1) (op (i1 x0) x2)) x1)).trans ((s4_5 (i1 x0) x1 x2) : (op (op (op (op (i1 x0) (i1 x0)) x1) (op (i1 x0) x2)) x1) = x2))
    have s4_10 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x1) = (i1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op h x1) x0) x1)) (s4_6 x0).symm) : (op (op (op x0 x1) x0) x1) = (op (op (op (op (i1 x0) (i1 x0)) x1) x0) x1)).trans ((congrArg (fun (h : M) => (op (op (op (op (i1 x0) (i1 x0)) x1) h) x1)) (s4_6 x0).symm) : (op (op (op (op (i1 x0) (i1 x0)) x1) x0) x1) = (op (op (op (op (i1 x0) (i1 x0)) x1) (op (i1 x0) (i1 x0))) x1))).trans ((s4_5 (i1 x0) x1 (i1 x0)) : (op (op (op (op (i1 x0) (i1 x0)) x1) (op (i1 x0) (i1 x0))) x1) = (i1 x0)))
    have s4_26 : ∀ (x0 x1 x2 : M), (op (op (i1 x0) (op (i1 (op (op x0 x1) x0)) x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op (i1 (op (op x0 x1) x0)) x2)) x1)) (s4_10 x0 x1).symm) : (op (op (i1 x0) (op (i1 (op (op x0 x1) x0)) x2)) x1) = (op (op (op (op (op x0 x1) x0) x1) (op (i1 (op (op x0 x1) x0)) x2)) x1)).trans ((s4_9 (op (op x0 x1) x0) x1 x2) : (op (op (op (op (op x0 x1) x0) x1) (op (i1 (op (op x0 x1) x0)) x2)) x1) = x2))
    have s4_44 : ∀ (x0 x1 : M), (op x0 (op (i1 (op (op x1 (i1 x1)) x1)) x0)) = (i1 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op (i1 (op (op x1 (i1 x1)) x1)) x0))) (s4_26 x1 (i1 x1) x0).symm) : (op x0 (op (i1 (op (op x1 (i1 x1)) x1)) x0)) = (op (op (op (i1 x1) (op (i1 (op (op x1 (i1 x1)) x1)) x0)) (i1 x1)) (op (i1 (op (op x1 (i1 x1)) x1)) x0))).trans ((s4_10 (i1 x1) (op (i1 (op (op x1 (i1 x1)) x1)) x0)) : (op (op (op (i1 x1) (op (i1 (op (op x1 (i1 x1)) x1)) x0)) (i1 x1)) (op (i1 (op (op x1 (i1 x1)) x1)) x0)) = (i1 (i1 x1))))
    have s4_70 : ∀ (x0 : M), (op (i1 (i1 x0)) (i1 x0)) = (i1 x0) := fun x0 => (((congrArg (fun (h : M) => (op h (i1 x0))) (s4_44 (i1 x0) x0).symm) : (op (i1 (i1 x0)) (i1 x0)) = (op (op (i1 x0) (op (i1 (op (op x0 (i1 x0)) x0)) (i1 x0))) (i1 x0))).trans ((s4_26 x0 (i1 x0) (i1 x0)) : (op (op (i1 x0) (op (i1 (op (op x0 (i1 x0)) x0)) (i1 x0))) (i1 x0)) = (i1 x0)))
    have s4_75 : ∀ (x0 : M), (op (i1 x0) x0) = x0 := fun x0 => (((((congrArg (fun (h : M) => (op (i1 x0) h)) (s4_7 x0).symm) : (op (i1 x0) x0) = (op (i1 x0) (i1 (op x0 x0)))).trans ((congrArg (fun (h : M) => (op (i1 h) (i1 (op x0 x0)))) (s4_7 x0).symm) : (op (i1 x0) (i1 (op x0 x0))) = (op (i1 (i1 (op x0 x0))) (i1 (op x0 x0))))).trans ((s4_70 (op x0 x0)) : (op (i1 (i1 (op x0 x0))) (i1 (op x0 x0))) = (i1 (op x0 x0)))).trans ((s4_7 x0) : (i1 (op x0 x0)) = x0))
    have s4_81 : ∀ (x0 : M), (i1 x0) = x0 := fun x0 => (((((s4_10 x0 x0).symm : (i1 x0) = (op (op (op x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op h x0) x0) x0)) (s4_6 x0).symm) : (op (op (op x0 x0) x0) x0) = (op (op (op (op (i1 x0) (i1 x0)) x0) x0) x0))).trans ((congrArg (fun (h : M) => (op (op (op (op (i1 x0) (i1 x0)) x0) h) x0)) (s4_75 x0).symm) : (op (op (op (op (i1 x0) (i1 x0)) x0) x0) x0) = (op (op (op (op (i1 x0) (i1 x0)) x0) (op (i1 x0) x0)) x0))).trans ((s4_5 (i1 x0) x0 x0) : (op (op (op (op (i1 x0) (i1 x0)) x0) (op (i1 x0) x0)) x0) = x0))
    have s4_83 : ∀ (x0 x1 : M), (op (op x0 (op (i1 (i1 x0)) x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (op (i1 (i1 x0)) x1)) x0)) (s4_75 x0).symm) : (op (op x0 (op (i1 (i1 x0)) x1)) x0) = (op (op (op (i1 x0) x0) (op (i1 (i1 x0)) x1)) x0)).trans ((s4_9 (i1 x0) x0 x1) : (op (op (op (i1 x0) x0) (op (i1 (i1 x0)) x1)) x0) = x1))
    have s4_90 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 (op h x1)) x0)) (s4_81 x0).symm) : (op (op x0 (op x0 x1)) x0) = (op (op x0 (op (i1 x0) x1)) x0)).trans ((congrArg (fun (h : M) => (op (op x0 (op (i1 h) x1)) x0)) (s4_81 x0).symm) : (op (op x0 (op (i1 x0) x1)) x0) = (op (op x0 (op (i1 (i1 x0)) x1)) x0))).trans ((s4_83 x0 x1) : (op (op x0 (op (i1 (i1 x0)) x1)) x0) = x1))
    have s4_93 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (op x1 x0))) (s4_90 x1 x0).symm) : (op x0 (op x1 x0)) = (op (op (op x1 (op x1 x0)) x1) (op x1 x0))).trans ((s4_10 x1 (op x1 x0)) : (op (op (op x1 (op x1 x0)) x1) (op x1 x0)) = (i1 x1))).trans ((s4_81 x1) : (i1 x1) = x1))
    have s4_97 : c900 = c901 := ((((s4_93 c910 c900).symm : c900 = (op c910 (op c900 c910))).trans ((congrArg (fun (h : M) => (op c910 h)) s4_8) : (op c910 (op c900 c910)) = (op c910 (op c901 c910)))).trans ((s4_93 c910 c901) : (op c910 (op c901 c910)) = c901))
    exact (s4_97 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 x1) x1) x0 (e4 x1 (op x0 x1))
  have j6 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) x1) (op x0 x2)) x1) = x2)
    have s6_12 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s6_19 : c900 = c901 := ((((s6_7 c910 c900 c900).symm : c900 = (op (op (op (op c910 c910) c900) (op c910 c900)) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c910) c900) h) c900)) s6_12) : (op (op (op (op c910 c910) c900) (op c910 c900)) c900) = (op (op (op (op c910 c910) c900) (op c910 c901)) c900))).trans ((s6_7 c910 c900 c901) : (op (op (op (op c910 c910) c900) (op c910 c901)) c900) = c901))
    exact (s6_19 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x1 x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x1 x0) x1) x0 (e6 x1 (op x1 x0))
  have j12 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s12_13 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) x1) (op x0 x2)) x1) = x2)
    have s12_14 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s12_15 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
    have s12_17 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 x1) x1) = x0)
    have s12_18 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
    have s12_19 : ∀ (x0 x1 : M), (i3 (op x0 x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op x0 x1) x0) = x1)
    have s12_24 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s12_26 : ∀ (x0 x1 : M), (i2 x0 (i3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i3 x0 x1))) (s12_18 x1 x0).symm) : (i2 x0 (i3 x0 x1)) = (i2 (op x1 (i3 x0 x1)) (i3 x0 x1))).trans ((s12_17 x1 (i3 x0 x1)) : (i2 (op x1 (i3 x0 x1)) (i3 x0 x1)) = x1))
    have s12_27 : ∀ (x0 : M), (i3 x0 (i1 x0)) = (i1 x0) := fun x0 => (((congrArg (fun (h : M) => (i3 h (i1 x0))) (s12_14 x0).symm) : (i3 x0 (i1 x0)) = (i3 (op (i1 x0) (i1 x0)) (i1 x0))).trans ((s12_19 (i1 x0) (i1 x0)) : (i3 (op (i1 x0) (i1 x0)) (i1 x0)) = (i1 x0)))
    have s12_32 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x1) = (i1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op h x1) x0) x1)) (s12_14 x0).symm) : (op (op (op x0 x1) x0) x1) = (op (op (op (op (i1 x0) (i1 x0)) x1) x0) x1)).trans ((congrArg (fun (h : M) => (op (op (op (op (i1 x0) (i1 x0)) x1) h) x1)) (s12_14 x0).symm) : (op (op (op (op (i1 x0) (i1 x0)) x1) x0) x1) = (op (op (op (op (i1 x0) (i1 x0)) x1) (op (i1 x0) (i1 x0))) x1))).trans ((s12_13 (i1 x0) x1 (i1 x0)) : (op (op (op (op (i1 x0) (i1 x0)) x1) (op (i1 x0) (i1 x0))) x1) = (i1 x0)))
    have s12_43 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (i2 (i1 x0) x1) := fun x0 x1 => (((s12_17 (op (op x0 x1) x0) x1).symm : (op (op x0 x1) x0) = (i2 (op (op (op x0 x1) x0) x1) x1)).trans ((congrArg (fun (h : M) => (i2 h x1)) (s12_32 x0 x1)) : (i2 (op (op (op x0 x1) x0) x1) x1) = (i2 (i1 x0) x1)))
    have s12_46 : (op (op (op c901 c901) c901) c900) = (i1 c900) := (((congrArg (fun (h : M) => (op h c900)) s12_24.symm) : (op (op (op c901 c901) c901) c900) = (op (op (op c900 c900) c900) c900)).trans ((s12_32 c900 c900) : (op (op (op c900 c900) c900) c900) = (i1 c900)))
    have s12_54 : ∀ (x0 x1 : M), (i2 (i1 x0) (i3 x1 x0)) = (op x1 x0) := fun x0 x1 => (((s12_43 x0 (i3 x1 x0)).symm : (i2 (i1 x0) (i3 x1 x0)) = (op (op x0 (i3 x1 x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (s12_18 x0 x1)) : (op (op x0 (i3 x1 x0)) x0) = (op x1 x0)))
    have s12_69 : (op (i2 (i1 c901) c901) c900) = (i1 c900) := (((congrArg (fun (h : M) => (op h c900)) (s12_43 c901 c901).symm) : (op (i2 (i1 c901) c901) c900) = (op (op (op c901 c901) c901) c900)).trans (s12_46 : (op (op (op c901 c901) c901) c900) = (i1 c900)))
    have s12_81 : ∀ (x0 : M), (op (i1 x0) x0) = x0 := fun x0 => (((s12_54 x0 (i1 x0)).symm : (op (i1 x0) x0) = (i2 (i1 x0) (i3 (i1 x0) x0))).trans ((s12_26 (i1 x0) x0) : (i2 (i1 x0) (i3 (i1 x0) x0)) = x0))
    have s12_84 : ∀ (x0 : M), (i1 x0) = x0 := fun x0 => ((((s12_27 x0).symm : (i1 x0) = (i3 x0 (i1 x0))).trans ((congrArg (fun (h : M) => (i3 h (i1 x0))) (s12_81 x0).symm) : (i3 x0 (i1 x0)) = (i3 (op (i1 x0) x0) (i1 x0)))).trans ((s12_19 (i1 x0) x0) : (i3 (op (i1 x0) x0) (i1 x0)) = x0))
    have s12_86 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((s12_84 (op x0 x0)).symm : (op x0 x0) = (i1 (op x0 x0))).trans ((s12_15 x0) : (i1 (op x0 x0)) = x0))
    have s12_87 : ∀ (x0 : M), (i2 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h x0)) (s12_86 x0).symm) : (i2 x0 x0) = (i2 (op x0 x0) x0)).trans ((s12_17 x0 x0) : (i2 (op x0 x0) x0) = x0))
    have s12_89 : (op c901 c900) = c900 := (((((congrArg (fun (h : M) => (op h c900)) (s12_87 c901).symm) : (op c901 c900) = (op (i2 c901 c901) c900)).trans ((congrArg (fun (h : M) => (op (i2 h c901) c900)) (s12_84 c901).symm) : (op (i2 c901 c901) c900) = (op (i2 (i1 c901) c901) c900))).trans (s12_69 : (op (i2 (i1 c901) c901) c900) = (i1 c900))).trans ((s12_84 c900) : (i1 c900) = c900))
    have s12_90 : c900 = c901 := ((((s12_87 c900).symm : c900 = (i2 c900 c900)).trans ((congrArg (fun (h : M) => (i2 h c900)) s12_89.symm) : (i2 c900 c900) = (i2 (op c901 c900) c900))).trans ((s12_17 c901 c900) : (i2 (op c901 c900) c900) = c901))
    exact (s12_90 : c900 = c901)
  obtain ⟨i6, e12⟩ : ∃ i6 : M → M, ∀ (x1 : M), (op (op (i6 x1) (i6 x1)) (i6 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j12 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j12 a b h) x1)⟩
  have e13 : ∀ (x0 : M), (i6 (op (op x0 x0) x0)) = x0 := fun x0 => j12 (i6 (op (op x0 x0) x0)) x0 (e12 (op (op x0 x0) x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) x1) (op x0 x2)) x1) = x2)
  have e15 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e19 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
  have e20 : ∀ (x0 x1 : M), (i3 (op x0 x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op x0 x1) x0) = x1)
  have e26 : ∀ (x0 : M), (i6 (op (op x0 x0) x0)) = x0 := fun x0 => ((e13 x0) : (i6 (op (op x0 x0) x0)) = x0)
  have e34 : ∀ (x0 : M), (i3 x0 (i1 x0)) = (i1 x0) := fun x0 => (((congrArg (fun (h : M) => (i3 h (i1 x0))) (e15 x0).symm) : (i3 x0 (i1 x0)) = (i3 (op (i1 x0) (i1 x0)) (i1 x0))).trans ((e20 (i1 x0) (i1 x0)) : (i3 (op (i1 x0) (i1 x0)) (i1 x0)) = (i1 x0)))
  obtain ⟨d1, e39⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e40 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e39 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e41 : ∀ (x0 : M), (i6 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i6 h)) (e39 x0)) : (i6 (d1 x0)) = (i6 (op (op x0 x0) x0))).trans ((e26 x0) : (i6 (op (op x0 x0) x0)) = x0))
  have e48 : ∀ (x0 : M), (i3 (d1 x0) (op x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i3 h (op x0 x0))) (e40 x0).symm) : (i3 (d1 x0) (op x0 x0)) = (i3 (op (op x0 x0) x0) (op x0 x0))).trans ((e20 (op x0 x0) x0) : (i3 (op (op x0 x0) x0) (op x0 x0)) = x0))
  have e56 : ∀ (x0 x1 x3 : M), (op (op (op x0 x0) x1) (op x0 (op x3 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (op x0 x0) x1) (op x0 h)), (e14 x0 x1 h)⟩) (op (op (op x0 x0) x1) (op x0 (op x3 x1))) x3 (e14 x0 x1 (op x3 x1))
  obtain ⟨d2, e57⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 x0) x1) (op x0 x0)) := ⟨fun x0 x1 => (op (op (op x0 x0) x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e58 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) (op x0 x0)) = (d2 x0 x1) := fun x0 x1 => ((e57 x0 x1).symm : (op (op (op x0 x0) x1) (op x0 x0)) = (d2 x0 x1))
  have e60 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e57 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (op (op x0 x1) (op x0 x1)) x1) (op (op x0 x1) (op x0 x1)))).trans ((e56 (op x0 x1) x1 x0) : (op (op (op (op x0 x1) (op x0 x1)) x1) (op (op x0 x1) (op x0 x1))) = x0))
  have e61 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x1) (op x0 (op x2 x1))) = x2 := fun x0 x1 x2 => ((e56 x0 x1 x2) : (op (op (op x0 x0) x1) (op x0 (op x2 x1))) = x2)
  have e65 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x1) = (i1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op h x1) x0) x1)) (e15 x0).symm) : (op (op (op x0 x1) x0) x1) = (op (op (op (op (i1 x0) (i1 x0)) x1) x0) x1)).trans ((congrArg (fun (h : M) => (op (op (op (op (i1 x0) (i1 x0)) x1) h) x1)) (e15 x0).symm) : (op (op (op (op (i1 x0) (i1 x0)) x1) x0) x1) = (op (op (op (op (i1 x0) (i1 x0)) x1) (op (i1 x0) (i1 x0))) x1))).trans ((e14 (i1 x0) x1 (i1 x0)) : (op (op (op (op (i1 x0) (i1 x0)) x1) (op (i1 x0) (i1 x0))) x1) = (i1 x0)))
  have e72 : ∀ (x0 x1 : M), (op (op (d1 x0) (op x0 x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (op x0 x1)) x0)) (e40 x0).symm) : (op (op (d1 x0) (op x0 x1)) x0) = (op (op (op (op x0 x0) x0) (op x0 x1)) x0)).trans ((e14 x0 x0 x1) : (op (op (op (op x0 x0) x0) (op x0 x1)) x0) = x1))
  have e84 : ∀ (x0 x1 : M), (d2 x0 (i3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i3 x0 x1))) (e19 x1 x0).symm) : (d2 x0 (i3 x0 x1)) = (d2 (op x1 (i3 x0 x1)) (i3 x0 x1))).trans ((e60 x1 (i3 x0 x1)) : (d2 (op x1 (i3 x0 x1)) (i3 x0 x1)) = x1))
  have e89 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d2 (i1 x0) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e15 x0).symm) : (op (op x0 x1) x0) = (op (op x0 x1) (op (i1 x0) (i1 x0)))).trans ((congrArg (fun (h : M) => (op (op h x1) (op (i1 x0) (i1 x0)))) (e15 x0).symm) : (op (op x0 x1) (op (i1 x0) (i1 x0))) = (op (op (op (i1 x0) (i1 x0)) x1) (op (i1 x0) (i1 x0))))).trans ((e58 (i1 x0) x1) : (op (op (op (i1 x0) (i1 x0)) x1) (op (i1 x0) (i1 x0))) = (d2 (i1 x0) x1)))
  have e115 : ∀ (x0 x1 : M), (op (d1 x0) (op x0 (op x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x0 (op x1 x0)))) (e40 x0).symm) : (op (d1 x0) (op x0 (op x1 x0))) = (op (op (op x0 x0) x0) (op x0 (op x1 x0)))).trans ((e61 x0 x0 x1) : (op (op (op x0 x0) x0) (op x0 (op x1 x0))) = x1))
  have e153 : ∀ (x0 : M), (op (d1 x0) x0) = (i1 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e40 x0).symm) : (op (d1 x0) x0) = (op (op (op x0 x0) x0) x0)).trans ((e65 x0 x0) : (op (op (op x0 x0) x0) x0) = (i1 x0)))
  have e167 : ∀ (x0 : M), (i3 (i1 x0) (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i3 h (d1 x0))) (e153 x0).symm) : (i3 (i1 x0) (d1 x0)) = (i3 (op (d1 x0) x0) (d1 x0))).trans ((e20 (d1 x0) x0) : (i3 (op (d1 x0) x0) (d1 x0)) = x0))
  have e209 : ∀ (x0 x1 : M), (op (op (d1 x0) x1) x0) = (i3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (d1 x0) h) x0)) (e19 x0 x1).symm) : (op (op (d1 x0) x1) x0) = (op (op (d1 x0) (op x0 (i3 x1 x0))) x0)).trans ((e72 x0 (i3 x1 x0)) : (op (op (d1 x0) (op x0 (i3 x1 x0))) x0) = (i3 x1 x0)))
  have e210 : ∀ (x0 x1 : M), (i3 x0 (op (d1 x1) (op x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (op (d1 x1) (op x1 x0)))) (e72 x1 x0).symm) : (i3 x0 (op (d1 x1) (op x1 x0))) = (i3 (op (op (d1 x1) (op x1 x0)) x1) (op (d1 x1) (op x1 x0)))).trans ((e20 (op (d1 x1) (op x1 x0)) x1) : (i3 (op (op (d1 x1) (op x1 x0)) x1) (op (d1 x1) (op x1 x0))) = x1))
  have e258 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (i3 x1 (d1 x0)) := fun x0 x1 => (((e20 (d1 x0) (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (i3 (op (d1 x0) (op x0 (op x1 x0))) (d1 x0))).trans ((congrArg (fun (h : M) => (i3 h (d1 x0))) (e115 x0 x1)) : (i3 (op (d1 x0) (op x0 (op x1 x0))) (d1 x0)) = (i3 x1 (d1 x0))))
  have e372 : ∀ (x0 x2 : M), (op (d1 (i3 x0 x2)) (op (i3 x0 x2) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i3 x0 h)) (fun (h : M) => ⟨(op (d1 h) (op h x0)), (e210 x0 h)⟩) (op (d1 (i3 x0 x2)) (op (i3 x0 x2) x0)) x2 (e210 x0 (i3 x0 x2))
  obtain ⟨d3, e373⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0) (op x0 x1)) := ⟨fun x0 x1 => (op (d1 x0) (op x0 x1)), fun x0 x1 => rfl⟩
  have e374 : ∀ (x0 x1 : M), (op (d1 x0) (op x0 x1)) = (d3 x0 x1) := fun x0 x1 => ((e373 x0 x1).symm : (op (d1 x0) (op x0 x1)) = (d3 x0 x1))
  have e375 : ∀ (x0 x1 : M), (i3 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 x0 h)) (e373 x1 x0)) : (i3 x0 (d3 x1 x0)) = (i3 x0 (op (d1 x1) (op x1 x0)))).trans ((e210 x0 x1) : (i3 x0 (op (d1 x1) (op x1 x0))) = x1))
  have e376 : ∀ (x0 x1 : M), (d3 (i3 x0 x1) x0) = x1 := fun x0 x1 => (((e373 (i3 x0 x1) x0) : (d3 (i3 x0 x1) x0) = (op (d1 (i3 x0 x1)) (op (i3 x0 x1) x0))).trans ((e372 x0 x1) : (op (d1 (i3 x0 x1)) (op (i3 x0 x1) x0)) = x1))
  have e395 : ∀ (x0 x1 : M), (d2 x0 x1) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e375 x0 x1).symm) : (d2 x0 x1) = (d2 x0 (i3 x0 (d3 x1 x0)))).trans ((e84 x0 (d3 x1 x0)) : (d2 x0 (i3 x0 (d3 x1 x0))) = (d3 x1 x0)))
  have e398 : ∀ (x0 x1 : M), (d3 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x1 x0))) (e20 x1 x0).symm) : (d3 x0 (op x1 x0)) = (d3 (i3 (op x1 x0) x1) (op x1 x0))).trans ((e376 (op x1 x0) x1) : (d3 (i3 (op x1 x0) x1) (op x1 x0)) = x1))
  have e399 : ∀ (x0 : M), (d3 (i1 x0) x0) = (i1 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e34 x0).symm) : (d3 (i1 x0) x0) = (d3 (i3 x0 (i1 x0)) x0)).trans ((e376 x0 (i1 x0)) : (d3 (i3 x0 (i1 x0)) x0) = (i1 x0)))
  have e400 : ∀ (x0 : M), (d3 x0 (d1 x0)) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h (d1 x0))) (e48 x0).symm) : (d3 x0 (d1 x0)) = (d3 (i3 (d1 x0) (op x0 x0)) (d1 x0))).trans ((e376 (d1 x0) (op x0 x0)) : (d3 (i3 (d1 x0) (op x0 x0)) (d1 x0)) = (op x0 x0)))
  have e402 : ∀ (x0 : M), (d3 x0 (i1 x0)) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h (i1 x0))) (e167 x0).symm) : (d3 x0 (i1 x0)) = (d3 (i3 (i1 x0) (d1 x0)) (i1 x0))).trans ((e376 (i1 x0) (d1 x0)) : (d3 (i3 (i1 x0) (d1 x0)) (i1 x0)) = (d1 x0)))
  have e531 : ∀ (x0 : M), (i3 x0 (d1 (d1 x0))) = (op x0 x0) := fun x0 => ((((e258 (d1 x0) x0).symm : (i3 x0 (d1 (d1 x0))) = (op (d1 x0) (op x0 (d1 x0)))).trans ((e374 x0 (d1 x0)) : (op (d1 x0) (op x0 (d1 x0))) = (d3 x0 (d1 x0)))).trans ((e400 x0) : (d3 x0 (d1 x0)) = (op x0 x0)))
  have e541 : ∀ (x0 : M), (d3 (op x0 x0) x0) = (d1 (d1 x0)) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e531 x0).symm) : (d3 (op x0 x0) x0) = (d3 (i3 x0 (d1 (d1 x0))) x0)).trans ((e376 x0 (d1 (d1 x0))) : (d3 (i3 x0 (d1 (d1 x0))) x0) = (d1 (d1 x0))))
  have e554 : ∀ (x0 : M), (d1 (d1 (i1 x0))) = (d1 x0) := fun x0 => ((((e541 (i1 x0)).symm : (d1 (d1 (i1 x0))) = (d3 (op (i1 x0) (i1 x0)) (i1 x0))).trans ((congrArg (fun (h : M) => (d3 h (i1 x0))) (e15 x0)) : (d3 (op (i1 x0) (i1 x0)) (i1 x0)) = (d3 x0 (i1 x0)))).trans ((e402 x0) : (d3 x0 (i1 x0)) = (d1 x0)))
  have e558 : ∀ (x0 : M), (d1 (i1 x0)) = x0 := fun x0 => ((((e41 (d1 (i1 x0))).symm : (d1 (i1 x0)) = (i6 (d1 (d1 (i1 x0))))).trans ((congrArg (fun (h : M) => (i6 h)) (e554 x0)) : (i6 (d1 (d1 (i1 x0)))) = (i6 (d1 x0)))).trans ((e41 x0) : (i6 (d1 x0)) = x0))
  have e582 : ∀ (x0 : M), (i1 x0) = x0 := fun x0 => (((((e399 x0).symm : (i1 x0) = (d3 (i1 x0) x0)).trans ((congrArg (fun (h : M) => (d3 (i1 x0) h)) (e558 x0).symm) : (d3 (i1 x0) x0) = (d3 (i1 x0) (d1 (i1 x0))))).trans ((e400 (i1 x0)) : (d3 (i1 x0) (d1 (i1 x0))) = (op (i1 x0) (i1 x0)))).trans ((e15 x0) : (op (i1 x0) (i1 x0)) = x0))
  have e592 : ∀ (x0 : M), (d1 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h)) (e582 x0).symm) : (d1 x0) = (d1 (i1 x0))).trans ((e558 x0) : (d1 (i1 x0)) = x0))
  have e596 : ∀ (x0 x1 : M), (i3 x0 x1) = (d3 x0 x1) := fun x0 x1 => ((((((e209 x1 x0).symm : (i3 x0 x1) = (op (op (d1 x1) x0) x1)).trans ((congrArg (fun (h : M) => (op (op h x0) x1)) (e592 x1)) : (op (op (d1 x1) x0) x1) = (op (op x1 x0) x1))).trans ((e89 x1 x0) : (op (op x1 x0) x1) = (d2 (i1 x1) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e582 x1)) : (d2 (i1 x1) x0) = (d2 x1 x0))).trans ((e395 x1 x0) : (d2 x1 x0) = (d3 x0 x1)))
  have e597 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e596 x1 x0).symm) : (op x0 (d3 x1 x0)) = (op x0 (i3 x1 x0))).trans ((e19 x0 x1) : (op x0 (i3 x1 x0)) = x1))
  have e601 : ∀ (x0 x1 : M), (d3 x0 x1) = x0 := fun x0 x1 => ((((((e395 x1 x0).symm : (d3 x0 x1) = (d2 x1 x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e582 x1).symm) : (d2 x1 x0) = (d2 (i1 x1) x0))).trans ((e89 x1 x0).symm : (d2 (i1 x1) x0) = (op (op x1 x0) x1))).trans ((congrArg (fun (h : M) => (op (op x1 x0) h)) (e398 x0 x1).symm) : (op (op x1 x0) x1) = (op (op x1 x0) (d3 x0 (op x1 x0))))).trans ((e597 (op x1 x0) x0) : (op (op x1 x0) (d3 x0 (op x1 x0))) = x0))
  have e608 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e601 x0 x1).symm : x0 = (d3 x0 x1)).trans ((e596 x0 x1).symm : (d3 x0 x1) = (i3 x0 x1))).trans ((congrArg (fun (h : M) => (i3 x0 h)) (e601 x1 x0).symm) : (i3 x0 x1) = (i3 x0 (d3 x1 x0)))).trans ((e375 x0 x1) : (i3 x0 (d3 x1 x0)) = x1))
  intro ua ub
  exact (e608 ua ua).symm.trans (e608 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x2) (op x1 x0)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

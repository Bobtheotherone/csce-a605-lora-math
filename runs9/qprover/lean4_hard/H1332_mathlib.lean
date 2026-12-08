import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op x2 (op x0 x1))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op x2 (op x0 x1))) x0)) x1) := e0
  have j4 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 (op x2 (op x1 x0))) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 (op x2 (op x1 x0))) x1)) x0) = x1)
    have s4_8 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 x2) x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (op (op x1 h) x1)) x0)) (s4_5 (op x1 x0) x2 x0).symm) : (op (op (op x0 x0) (op (op x1 x2) x1)) x0) = (op (op (op x0 x0) (op (op x1 (op (op (op (op x1 x0) (op x1 x0)) (op (op x2 (op x0 (op x2 (op x1 x0)))) x2)) (op x1 x0))) x1)) x0)).trans ((s4_5 x0 x1 (op (op (op x1 x0) (op x1 x0)) (op (op x2 (op x0 (op x2 (op x1 x0)))) x2))) : (op (op (op x0 x0) (op (op x1 (op (op (op (op x1 x0) (op x1 x0)) (op (op x2 (op x0 (op x2 (op x1 x0)))) x2)) (op x1 x0))) x1)) x0) = x1))
    have s4_13 : c900 = c901 := ((((s4_12 c900 c900 c900).symm : c900 = (op (op (op c900 c900) (op (op c900 c900) c900)) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 c900) h) c900)) s4_8) : (op (op (op c900 c900) (op (op c900 c900) c900)) c900) = (op (op (op c900 c900) (op (op c901 c901) c901)) c900))).trans ((s4_12 c900 c901 c901) : (op (op (op c900 c900) (op (op c901 c901) c901)) c900) = c901))
    exact (s4_13 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (op (i2 x1) (i2 x1)) (i2 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op (op x0 x0) x0)) = x0 := fun x0 => j4 (i2 (op (op x0 x0) x0)) x0 (e4 (op (op x0 x0) x0))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c900 c900) c910) = (op (op c901 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 (op x2 (op x1 x0))) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 (op x2 (op x1 x0))) x1)) x0) = x1)
    have s6_10 : ∀ (x0 : M), (op (op (i2 x0) (i2 x0)) (i2 x0)) = x0 := fun x0 => ((e4 x0) : (op (op (i2 x0) (i2 x0)) (i2 x0)) = x0)
    have s6_18 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 x2) x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (op (op x1 h) x1)) x0)) (s6_7 (op x1 x0) x2 x0).symm) : (op (op (op x0 x0) (op (op x1 x2) x1)) x0) = (op (op (op x0 x0) (op (op x1 (op (op (op (op x1 x0) (op x1 x0)) (op (op x2 (op x0 (op x2 (op x1 x0)))) x2)) (op x1 x0))) x1)) x0)).trans ((s6_7 x0 x1 (op (op (op x1 x0) (op x1 x0)) (op (op x2 (op x0 (op x2 (op x1 x0)))) x2))) : (op (op (op x0 x0) (op (op x1 (op (op (op (op x1 x0) (op x1 x0)) (op (op x2 (op x0 (op x2 (op x1 x0)))) x2)) (op x1 x0))) x1)) x0) = x1))
    have s6_19 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x0) = (i2 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (s6_10 x1).symm) : (op (op (op x0 x0) x1) x0) = (op (op (op x0 x0) (op (op (i2 x1) (i2 x1)) (i2 x1))) x0)).trans ((s6_18 x0 (i2 x1) (i2 x1)) : (op (op (op x0 x0) (op (op (i2 x1) (i2 x1)) (i2 x1))) x0) = (i2 x1)))
    have s6_25 : ∀ (x0 : M), (op x0 (i2 x0)) = (i2 (i2 x0)) := fun x0 => (((congrArg (fun (h : M) => (op h (i2 x0))) (s6_10 x0).symm) : (op x0 (i2 x0)) = (op (op (op (i2 x0) (i2 x0)) (i2 x0)) (i2 x0))).trans ((s6_19 (i2 x0) (i2 x0)) : (op (op (op (i2 x0) (i2 x0)) (i2 x0)) (i2 x0)) = (i2 (i2 x0))))
    have s6_29 : ∀ (x0 : M), (op (i2 (op x0 x0)) (op x0 x0)) = (i2 x0) := fun x0 => (((congrArg (fun (h : M) => (op h (op x0 x0))) (s6_19 x0 (op x0 x0)).symm) : (op (i2 (op x0 x0)) (op x0 x0)) = (op (op (op (op x0 x0) (op x0 x0)) x0) (op x0 x0))).trans ((s6_19 (op x0 x0) x0) : (op (op (op (op x0 x0) (op x0 x0)) x0) (op x0 x0)) = (i2 x0)))
    have s6_35 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0)) = x0 := fun x0 x1 => (((s6_19 x0 (op (op x0 x1) x0)).symm : (i2 (op (op x0 x1) x0)) = (op (op (op x0 x0) (op (op x0 x1) x0)) x0)).trans ((s6_18 x0 x0 x1) : (op (op (op x0 x0) (op (op x0 x1) x0)) x0) = x0))
    have s6_37 : ∀ (x0 x1 : M), (op (op x0 x0) x0) = (op (op x0 x1) x0) := fun x0 x1 => (((((congrArg (fun (h : M) => (op (op x0 x0) h)) (s6_35 x0 x1).symm) : (op (op x0 x0) x0) = (op (op x0 x0) (i2 (op (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op (op x0 h) (i2 (op (op x0 x1) x0)))) (s6_35 x0 x1).symm) : (op (op x0 x0) (i2 (op (op x0 x1) x0))) = (op (op x0 (i2 (op (op x0 x1) x0))) (i2 (op (op x0 x1) x0))))).trans ((congrArg (fun (h : M) => (op (op h (i2 (op (op x0 x1) x0))) (i2 (op (op x0 x1) x0)))) (s6_35 x0 x1).symm) : (op (op x0 (i2 (op (op x0 x1) x0))) (i2 (op (op x0 x1) x0))) = (op (op (i2 (op (op x0 x1) x0)) (i2 (op (op x0 x1) x0))) (i2 (op (op x0 x1) x0))))).trans ((s6_10 (op (op x0 x1) x0)) : (op (op (i2 (op (op x0 x1) x0)) (i2 (op (op x0 x1) x0))) (i2 (op (op x0 x1) x0))) = (op (op x0 x1) x0)))
    have s6_59 : ∀ (x0 x1 : M), (op (op (i2 x0) x1) (i2 x0)) = x0 := fun x0 x1 => (((s6_37 (i2 x0) x1).symm : (op (op (i2 x0) x1) (i2 x0)) = (op (op (i2 x0) (i2 x0)) (i2 x0))).trans ((s6_10 x0) : (op (op (i2 x0) (i2 x0)) (i2 x0)) = x0))
    have s6_72 : ∀ (x0 : M), (op (i2 x0) (i2 (op x0 x0))) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op h (i2 (op x0 x0)))) (s6_29 x0).symm) : (op (i2 x0) (i2 (op x0 x0))) = (op (op (i2 (op x0 x0)) (op x0 x0)) (i2 (op x0 x0)))).trans ((s6_59 (op x0 x0) (op x0 x0)) : (op (op (i2 (op x0 x0)) (op x0 x0)) (i2 (op x0 x0))) = (op x0 x0)))
    have s6_88 : ∀ (x0 : M), (op (op x0 x0) (i2 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h (i2 x0))) (s6_72 x0).symm) : (op (op x0 x0) (i2 x0)) = (op (op (i2 x0) (i2 (op x0 x0))) (i2 x0))).trans ((s6_59 x0 (i2 (op x0 x0))) : (op (op (i2 x0) (i2 (op x0 x0))) (i2 x0)) = x0))
    have s6_89 : ∀ (x0 : M), (op x0 x0) = (i2 (i2 x0)) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (s6_88 x0).symm) : (op x0 x0) = (op (op (op x0 x0) (i2 x0)) x0)).trans ((s6_19 x0 (i2 x0)) : (op (op (op x0 x0) (i2 x0)) x0) = (i2 (i2 x0))))
    have s6_94 : ∀ (x0 : M), (op (i2 (i2 x0)) (i2 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h (i2 x0))) (s6_89 x0).symm) : (op (i2 (i2 x0)) (i2 x0)) = (op (op x0 x0) (i2 x0))).trans ((s6_88 x0) : (op (op x0 x0) (i2 x0)) = x0))
    have s6_95 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (op (i2 x0) x0) := fun x0 x1 => ((((s6_94 (op (op x0 x1) x0)).symm : (op (op x0 x1) x0) = (op (i2 (i2 (op (op x0 x1) x0))) (i2 (op (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op (i2 h) (i2 (op (op x0 x1) x0)))) (s6_35 x0 x1)) : (op (i2 (i2 (op (op x0 x1) x0))) (i2 (op (op x0 x1) x0))) = (op (i2 x0) (i2 (op (op x0 x1) x0))))).trans ((congrArg (fun (h : M) => (op (i2 x0) h)) (s6_35 x0 x1)) : (op (i2 x0) (i2 (op (op x0 x1) x0))) = (op (i2 x0) x0)))
    have s6_99 : ∀ (x0 : M), (op x0 (i2 (i2 x0))) = (i2 x0) := fun x0 => (((congrArg (fun (h : M) => (op h (i2 (i2 x0)))) (s6_94 x0).symm) : (op x0 (i2 (i2 x0))) = (op (op (i2 (i2 x0)) (i2 x0)) (i2 (i2 x0)))).trans ((s6_59 (i2 x0) (i2 x0)) : (op (op (i2 (i2 x0)) (i2 x0)) (i2 (i2 x0))) = (i2 x0)))
    have s6_101 : ∀ (x0 : M), (i2 (op (i2 x0) x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 (op h x0))) (s6_99 x0).symm) : (i2 (op (i2 x0) x0)) = (i2 (op (op x0 (i2 (i2 x0))) x0))).trans ((s6_35 x0 (i2 (i2 x0))) : (i2 (op (op x0 (i2 (i2 x0))) x0)) = x0))
    have s6_113 : ∀ (x0 x1 : M), (op (op (i2 (i2 x0)) x1) x0) = (i2 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x0)) (s6_89 x0).symm) : (op (op (i2 (i2 x0)) x1) x0) = (op (op (op x0 x0) x1) x0)).trans ((s6_19 x0 x1) : (op (op (op x0 x0) x1) x0) = (i2 x1)))
    have s6_120 : ∀ (x0 : M), (op (i2 (i2 (i2 (i2 x0)))) x0) = (i2 (i2 (i2 x0))) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (s6_89 (i2 (i2 x0))).symm) : (op (i2 (i2 (i2 (i2 x0)))) x0) = (op (op (i2 (i2 x0)) (i2 (i2 x0))) x0)).trans ((s6_113 x0 (i2 (i2 x0))) : (op (op (i2 (i2 x0)) (i2 (i2 x0))) x0) = (i2 (i2 (i2 x0)))))
    have s6_148 : ∀ (x0 : M), (i2 (i2 (i2 (i2 (i2 x0))))) = (i2 (i2 (i2 x0))) := fun x0 => (((((s6_25 (i2 (i2 (i2 x0)))).symm : (i2 (i2 (i2 (i2 (i2 x0))))) = (op (i2 (i2 (i2 x0))) (i2 (i2 (i2 (i2 x0)))))).trans ((congrArg (fun (h : M) => (op h (i2 (i2 (i2 (i2 x0)))))) (s6_120 x0).symm) : (op (i2 (i2 (i2 x0))) (i2 (i2 (i2 (i2 x0))))) = (op (op (i2 (i2 (i2 (i2 x0)))) x0) (i2 (i2 (i2 (i2 x0))))))).trans ((s6_95 (i2 (i2 (i2 (i2 x0)))) x0) : (op (op (i2 (i2 (i2 (i2 x0)))) x0) (i2 (i2 (i2 (i2 x0))))) = (op (i2 (i2 (i2 (i2 (i2 x0))))) (i2 (i2 (i2 (i2 x0))))))).trans ((s6_94 (i2 (i2 (i2 x0)))) : (op (i2 (i2 (i2 (i2 (i2 x0))))) (i2 (i2 (i2 (i2 x0))))) = (i2 (i2 (i2 x0)))))
    have s6_153 : ∀ (x0 x1 : M), (i2 x0) = (i2 (i2 x1)) := fun x0 x1 => (((((s6_113 (i2 (i2 (i2 x1))) x0).symm : (i2 x0) = (op (op (i2 (i2 (i2 (i2 (i2 x1))))) x0) (i2 (i2 (i2 x1))))).trans ((congrArg (fun (h : M) => (op (op h x0) (i2 (i2 (i2 x1))))) (s6_148 x1)) : (op (op (i2 (i2 (i2 (i2 (i2 x1))))) x0) (i2 (i2 (i2 x1)))) = (op (op (i2 (i2 (i2 x1))) x0) (i2 (i2 (i2 x1)))))).trans ((s6_95 (i2 (i2 (i2 x1))) x0) : (op (op (i2 (i2 (i2 x1))) x0) (i2 (i2 (i2 x1)))) = (op (i2 (i2 (i2 (i2 x1)))) (i2 (i2 (i2 x1)))))).trans ((s6_94 (i2 (i2 x1))) : (op (i2 (i2 (i2 (i2 x1)))) (i2 (i2 (i2 x1)))) = (i2 (i2 x1))))
    have s6_176 : ∀ (x0 x1 : M), (i2 (i2 x0)) = x1 := fun x0 x1 => (((s6_153 (op (i2 x1) x1) x0).symm : (i2 (i2 x0)) = (i2 (op (i2 x1) x1))).trans ((s6_101 x1) : (i2 (op (i2 x1) x1)) = x1))
    exact (((s6_176 c900 c900).symm : c900 = (i2 (i2 c900))).trans ((s6_176 c900 c901) : (i2 (i2 c900)) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op (i3 x2 x1) (i3 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x0 x0) x1) x1) x0 (e6 x1 (op (op x0 x0) x1))
  have j8 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 (op x2 (op x1 x0))) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 (op x2 (op x1 x0))) x1)) x0) = x1)
    have s8_14 : ∀ (x0 x1 : M), (op (op (i3 x0 x1) (i3 x0 x1)) x1) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (op (i3 x0 x1) (i3 x0 x1)) x1) = x0)
    have s8_16 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s8_23 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 x2) x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (op (op x1 h) x1)) x0)) (s8_14 x2 (op x1 x0)).symm) : (op (op (op x0 x0) (op (op x1 x2) x1)) x0) = (op (op (op x0 x0) (op (op x1 (op (op (i3 x2 (op x1 x0)) (i3 x2 (op x1 x0))) (op x1 x0))) x1)) x0)).trans ((s8_9 x0 x1 (op (i3 x2 (op x1 x0)) (i3 x2 (op x1 x0)))) : (op (op (op x0 x0) (op (op x1 (op (op (i3 x2 (op x1 x0)) (i3 x2 (op x1 x0))) (op x1 x0))) x1)) x0) = x1))
    have s8_31 : c900 = c901 := ((((s8_23 c900 c900 c910).symm : c900 = (op (op (op c900 c900) (op (op c900 c910) c900)) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 c900) h) c900)) s8_16) : (op (op (op c900 c900) (op (op c900 c910) c900)) c900) = (op (op (op c900 c900) (op (op c901 c910) c901)) c900))).trans ((s8_23 c900 c901 c910) : (op (op (op c900 c900) (op (op c901 c910) c901)) c900) = c901))
    exact (s8_31 : c900 = c901)
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (op (i4 x2 x1) x1) (i4 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j8 x1 a b h) x2)⟩
  have e9 : ∀ (x0 x1 : M), (i4 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j8 x1 (i4 (op (op x0 x1) x0) x1) x0 (e8 x1 (op (op x0 x1) x0))
  have e12 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 (op x2 (op x1 x0))) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 (op x2 (op x1 x0))) x1)) x0) = x1)
  have e16 : ∀ (x0 : M), (i2 (op (op x0 x0) x0)) = x0 := fun x0 => ((e5 x0) : (i2 (op (op x0 x0) x0)) = x0)
  have e18 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op (op x0 x0) x1) x1) = x0)
  have e20 : ∀ (x0 x1 : M), (i4 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e9 x0 x1) : (i4 (op (op x0 x1) x0) x1) = x0)
  have e23 : ∀ (x1 : M), (op (op (i2 x1) (i2 x1)) (i2 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i2 h)) (fun (h : M) => ⟨(op (op h h) h), (e16 h)⟩) (op (op (i2 x1) (i2 x1)) (i2 x1)) x1 (e16 (i2 x1))
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e25 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e24 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e27 : ∀ (x0 : M), (d1 (i2 x0)) = x0 := fun x0 => (((e24 (i2 x0)) : (d1 (i2 x0)) = (op (op (i2 x0) (i2 x0)) (i2 x0))).trans ((e23 x0) : (op (op (i2 x0) (i2 x0)) (i2 x0)) = x0))
  have e31 : ∀ (x1 x2 : M), (op (i3 (op x2 x1) x1) (i3 (op x2 x1) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i3 (op h x1) x1)) (fun (h : M) => ⟨(op h h), (e18 h x1)⟩) (op (i3 (op x2 x1) x1) (i3 (op x2 x1) x1)) x2 (e18 (i3 (op x2 x1) x1) x1)
  have e32 : ∀ (x0 x1 : M), (op (i3 (op x0 x1) x1) (i3 (op x0 x1) x1)) = x0 := fun x0 x1 => ((e31 x1 x0) : (op (i3 (op x0 x1) x1) (i3 (op x0 x1) x1)) = x0)
  have e36 : ∀ (x0 : M), (i4 (d1 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i4 h x0)) (e25 x0).symm) : (i4 (d1 x0) x0) = (i4 (op (op x0 x0) x0) x0)).trans ((e20 x0 x0) : (i4 (op (op x0 x0) x0) x0) = x0))
  have e38 : ∀ (x0 : M), (i4 x0 (i2 x0)) = (i2 x0) := fun x0 => (((congrArg (fun (h : M) => (i4 h (i2 x0))) (e27 x0).symm) : (i4 x0 (i2 x0)) = (i4 (d1 (i2 x0)) (i2 x0))).trans ((e36 (i2 x0)) : (i4 (d1 (i2 x0)) (i2 x0)) = (i2 x0)))
  have e51 : ∀ (x0 x1 x2 : M), (i3 (op x0 x1) x1) = (i3 (op x0 x2) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h x1) x1)) (e32 x0 x2).symm) : (i3 (op x0 x1) x1) = (i3 (op (op (i3 (op x0 x2) x2) (i3 (op x0 x2) x2)) x1) x1)).trans ((e18 (i3 (op x0 x2) x2) x1) : (i3 (op (op (i3 (op x0 x2) x2) (i3 (op x0 x2) x2)) x1) x1) = (i3 (op x0 x2) x2)))
  have e67 : ∀ (x0 x1 x2 : M), (op (i3 (op x0 x1) x1) (i3 (op x0 x2) x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i3 (op x0 x2) x2))) (e51 x0 x2 x1).symm) : (op (i3 (op x0 x1) x1) (i3 (op x0 x2) x2)) = (op (i3 (op x0 x2) x2) (i3 (op x0 x2) x2))).trans ((e32 x0 x2) : (op (i3 (op x0 x2) x2) (i3 (op x0 x2) x2)) = x0))
  obtain ⟨d2, e98⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op x0 (op x1 (op x0 x2))) x0) := ⟨fun x0 x1 x2 => (op (op x0 (op x1 (op x0 x2))) x0), fun x0 x1 x2 => rfl⟩
  have e99 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 (op x0 x2))) x0) = (d2 x0 x1 x2) := fun x0 x1 x2 => ((e98 x0 x1 x2).symm : (op (op x0 (op x1 (op x0 x2))) x0) = (d2 x0 x1 x2))
  have e113 : ∀ (x0 x1 x2 : M), (i4 (d2 x0 x1 x2) (op x1 (op x0 x2))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h (op x1 (op x0 x2)))) (e99 x0 x1 x2).symm) : (i4 (d2 x0 x1 x2) (op x1 (op x0 x2))) = (i4 (op (op x0 (op x1 (op x0 x2))) x0) (op x1 (op x0 x2)))).trans ((e20 x0 (op x1 (op x0 x2))) : (i4 (op (op x0 (op x1 (op x0 x2))) x0) (op x1 (op x0 x2))) = x0))
  have e311 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (d2 x1 x2 x0)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e99 x1 x2 x0).symm) : (op (op (op x0 x0) (d2 x1 x2 x0)) x0) = (op (op (op x0 x0) (op (op x1 (op x2 (op x1 x0))) x1)) x0)).trans ((e12 x0 x1 x2) : (op (op (op x0 x0) (op (op x1 (op x2 (op x1 x0))) x1)) x0) = x1))
  have e312 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (d2 (op x3 x0) x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (d2 h x2 x0)), (e311 x0 h x2)⟩) (op (op x0 x0) (d2 (op x3 x0) x2 x0)) x3 (e311 x0 (op x3 x0) x2)
  obtain ⟨d3, e313⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x1) (d2 x0 x0 x1)) := ⟨fun x0 x1 => (op (op x1 x1) (d2 x0 x0 x1)), fun x0 x1 => rfl⟩
  have e314 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1 x1 x0)) = (d3 x1 x0) := fun x0 x1 => ((e313 x1 x0).symm : (op (op x0 x0) (d2 x1 x1 x0)) = (d3 x1 x0))
  have e315 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e313 x0 x1)) : (op (d3 x0 x1) x1) = (op (op (op x1 x1) (d2 x0 x0 x1)) x1)).trans ((e311 x1 x0 x0) : (op (op (op x1 x1) (d2 x0 x0 x1)) x1) = x0))
  have e316 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = x0 := fun x0 x1 => (((e313 (op x0 x1) x1) : (d3 (op x0 x1) x1) = (op (op x1 x1) (d2 (op x0 x1) (op x0 x1) x1))).trans ((e312 x1 (op x0 x1) x0) : (op (op x1 x1) (d2 (op x0 x1) (op x0 x1) x1)) = x0))
  have e317 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (d2 (op x1 x0) x2 x0)) = x1 := fun x0 x1 x2 => ((e312 x0 x2 x1) : (op (op x0 x0) (d2 (op x1 x0) x2 x0)) = x1)
  have e318 : ∀ (x0 x2 x3 : M), (d2 (op (op (op x0 x0) x3) x0) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) h) x0)) (fun (h : M) => ⟨(d2 h x2 x0), (e311 x0 h x2)⟩) (d2 (op (op (op x0 x0) x3) x0) x2 x0) x3 (e311 x0 (op (op (op x0 x0) x3) x0) x2)
  have e319 : ∀ (x0 x1 x2 : M), (d2 (op (op (op x0 x0) x1) x0) x2 x0) = x1 := fun x0 x1 x2 => ((e318 x0 x2 x1) : (d2 (op (op (op x0 x0) x1) x0) x2 x0) = x1)
  have e352 : ∀ (x0 x1 x2 : M), (i4 (d2 x0 (d3 x1 (op x0 x2)) x2) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (d2 x0 (d3 x1 (op x0 x2)) x2) h)) (e315 x1 (op x0 x2)).symm) : (i4 (d2 x0 (d3 x1 (op x0 x2)) x2) x1) = (i4 (d2 x0 (d3 x1 (op x0 x2)) x2) (op (d3 x1 (op x0 x2)) (op x0 x2)))).trans ((e113 x0 (d3 x1 (op x0 x2)) x2) : (i4 (d2 x0 (d3 x1 (op x0 x2)) x2) (op (d3 x1 (op x0 x2)) (op x0 x2))) = x0))
  have e365 : ∀ (x0 : M), (d3 (d1 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e25 x0).symm) : (d3 (d1 x0) x0) = (d3 (op (op x0 x0) x0) x0)).trans ((e316 (op x0 x0) x0) : (d3 (op (op x0 x0) x0) x0) = (op x0 x0)))
  have e435 : ∀ (x0 x1 x2 : M), (d2 x0 x0 x1) = (d2 x0 x2 x1) := fun x0 x1 x2 => ((((e319 x1 (d2 x0 x0 x1) x2).symm : (d2 x0 x0 x1) = (d2 (op (op (op x1 x1) (d2 x0 x0 x1)) x1) x2 x1)).trans ((congrArg (fun (h : M) => (d2 (op h x1) x2 x1)) (e314 x1 x0)) : (d2 (op (op (op x1 x1) (d2 x0 x0 x1)) x1) x2 x1) = (d2 (op (d3 x0 x1) x1) x2 x1))).trans ((congrArg (fun (h : M) => (d2 h x2 x1)) (e315 x0 x1)) : (d2 (op (d3 x0 x1) x1) x2 x1) = (d2 x0 x2 x1)))
  have e437 : ∀ (x0 : M), (op (i2 x0) (i2 x0)) = (d3 x0 (i2 x0)) := fun x0 => (((e365 (i2 x0)).symm : (op (i2 x0) (i2 x0)) = (d3 (d1 (i2 x0)) (i2 x0))).trans ((congrArg (fun (h : M) => (d3 h (i2 x0))) (e27 x0)) : (d3 (d1 (i2 x0)) (i2 x0)) = (d3 x0 (i2 x0))))
  obtain ⟨d4, e511⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d2 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e512 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1 x1) = (d4 x1 x0) := fun x0 x1 => ((e511 x1 x0).symm : (d2 (op x0 x1) x1 x1) = (d4 x1 x0))
  have e562 : ∀ (x0 x1 : M), (op (op x0 x0) (d4 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e512 x1 x0).symm) : (op (op x0 x0) (d4 x0 x1)) = (op (op x0 x0) (d2 (op x1 x0) x0 x0))).trans ((e317 x0 x1 x0) : (op (op x0 x0) (d2 (op x1 x0) x0 x0)) = x1))
  have e659 : ∀ (x0 x1 x2 : M), (op x0 (d4 (i3 (op x0 x1) x1) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d4 (i3 (op x0 x1) x1) x2))) (e67 x0 x1 x1).symm) : (op x0 (d4 (i3 (op x0 x1) x1) x2)) = (op (op (i3 (op x0 x1) x1) (i3 (op x0 x1) x1)) (d4 (i3 (op x0 x1) x1) x2))).trans ((e562 (i3 (op x0 x1) x1) x2) : (op (op (i3 (op x0 x1) x1) (i3 (op x0 x1) x1)) (d4 (i3 (op x0 x1) x1) x2)) = x2))
  have e1375 : ∀ (x0 x1 x2 : M), (i4 (d2 x0 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h x2)) (e435 x0 x1 (d3 x2 (op x0 x1)))) : (i4 (d2 x0 x0 x1) x2) = (i4 (d2 x0 (d3 x2 (op x0 x1)) x1) x2)).trans ((e352 x0 x2 x1) : (i4 (d2 x0 (d3 x2 (op x0 x1)) x1) x2) = x0))
  have e1376 : ∀ (x1 x2 x3 : M), (d2 (i4 x3 x2) (i4 x3 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i4 h x2)) (fun (h : M) => ⟨(d2 h h x1), (e1375 h x1 x2)⟩) (d2 (i4 x3 x2) (i4 x3 x2) x1) x3 (e1375 (i4 x3 x2) x1 x2)
  have e1377 : ∀ (x0 x1 x2 : M), (d2 (i4 x0 x1) (i4 x0 x1) x2) = x0 := fun x0 x1 x2 => ((e1376 x2 x1 x0) : (d2 (i4 x0 x1) (i4 x0 x1) x2) = x0)
  have e1378 : ∀ (x0 x1 : M), (i2 (d2 x0 x0 x1)) = x0 := fun x0 x1 => (((e38 (d2 x0 x0 x1)).symm : (i2 (d2 x0 x0 x1)) = (i4 (d2 x0 x0 x1) (i2 (d2 x0 x0 x1)))).trans ((e1375 x0 x1 (i2 (d2 x0 x0 x1))) : (i4 (d2 x0 x0 x1) (i2 (d2 x0 x0 x1))) = x0))
  have e1432 : ∀ (x0 x1 : M), (i4 x0 x1) = (i2 x0) := fun x0 x1 => (((e1378 (i4 x0 x1) x0).symm : (i4 x0 x1) = (i2 (d2 (i4 x0 x1) (i4 x0 x1) x0))).trans ((congrArg (fun (h : M) => (i2 h)) (e1377 x0 x1 x0)) : (i2 (d2 (i4 x0 x1) (i4 x0 x1) x0)) = (i2 x0)))
  have e1676 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0)) = x0 := fun x0 x1 => (((e1432 (op (op x0 x1) x0) x1).symm : (i2 (op (op x0 x1) x0)) = (i4 (op (op x0 x1) x0) x1)).trans ((e20 x0 x1) : (i4 (op (op x0 x1) x0) x1) = x0))
  have e1688 : ∀ (x0 x1 : M), (i2 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1))) (e659 x1 x0 x0).symm) : (i2 (op x0 x1)) = (i2 (op (op x1 (d4 (i3 (op x1 x0) x0) x0)) x1))).trans ((e1676 x1 (d4 (i3 (op x1 x0) x0) x0)) : (i2 (op (op x1 (d4 (i3 (op x1 x0) x0) x0)) x1)) = x1))
  have e1734 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => ((((((congrArg (fun (h : M) => (op x0 h)) (e1688 x1 x0).symm) : (op x0 x0) = (op x0 (i2 (op x1 x0)))).trans ((congrArg (fun (h : M) => (op h (i2 (op x1 x0)))) (e1688 x1 x0).symm) : (op x0 (i2 (op x1 x0))) = (op (i2 (op x1 x0)) (i2 (op x1 x0))))).trans ((e437 (op x1 x0)) : (op (i2 (op x1 x0)) (i2 (op x1 x0))) = (d3 (op x1 x0) (i2 (op x1 x0))))).trans ((congrArg (fun (h : M) => (d3 (op x1 x0) h)) (e1688 x1 x0)) : (d3 (op x1 x0) (i2 (op x1 x0))) = (d3 (op x1 x0) x0))).trans ((e316 x1 x0) : (d3 (op x1 x0) x0) = x1))
  intro ua ub
  exact (e1734 ua ua).symm.trans (e1734 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op x2 (op x0 x1))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

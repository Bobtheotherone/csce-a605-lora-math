import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op x1 x2) (op x1 x1))) (op (op x0 x0) (op x3 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op x1 x2) (op x1 x1))) (op (op x0 x0) (op x3 x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x0 x1) (op x0 x0))) (op (op x2 x2) (op x3 x0))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op x0 (op (op x0 x1) (op x0 x0))) (op (op x2 x2) (op x3 x0))) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_7 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op c900 (op (op c900 c900) (op c900 c900))) (op (op c900 c900) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op (op c900 (op (op c900 c900) (op c900 c900))) (op h (op c900 c900)))) s2_4) : (op (op c900 (op (op c900 c900) (op c900 c900))) (op (op c900 c900) (op c900 c900))) = (op (op c900 (op (op c900 c900) (op c900 c900))) (op (op c901 c901) (op c900 c900))))).trans ((s2_3 c900 c900 c901 c900) : (op (op c900 (op (op c900 c900) (op c900 c900))) (op (op c901 c901) (op c900 c900))) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x0 x1) (op x0 x0))) (op (op x2 x2) (op x3 x0))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op x0 (op (op x0 x1) (op x0 x0))) (op (op x2 x2) (op x3 x0))) = x2)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_9 : ∀ (x0 x1 x2 : M), (op (op (i1 x0) (op x0 x0)) (op (op x1 x1) (op x2 (i1 x0)))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (i1 x0) (op x0 h)) (op (op x1 x1) (op x2 (i1 x0))))) (s4_6 x0).symm) : (op (op (i1 x0) (op x0 x0)) (op (op x1 x1) (op x2 (i1 x0)))) = (op (op (i1 x0) (op x0 (op (i1 x0) (i1 x0)))) (op (op x1 x1) (op x2 (i1 x0))))).trans ((congrArg (fun (h : M) => (op (op (i1 x0) (op h (op (i1 x0) (i1 x0)))) (op (op x1 x1) (op x2 (i1 x0))))) (s4_6 x0).symm) : (op (op (i1 x0) (op x0 (op (i1 x0) (i1 x0)))) (op (op x1 x1) (op x2 (i1 x0)))) = (op (op (i1 x0) (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0)))) (op (op x1 x1) (op x2 (i1 x0)))))).trans ((s4_5 (i1 x0) (i1 x0) x1 x2) : (op (op (i1 x0) (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0)))) (op (op x1 x1) (op x2 (i1 x0)))) = x1))
    have s4_17 : ∀ (x0 x1 : M), (op (op (i1 x0) (op x0 x0)) (op (op x1 x1) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (i1 x0) (op x0 x0)) (op (op x1 x1) h))) (s4_6 x0).symm) : (op (op (i1 x0) (op x0 x0)) (op (op x1 x1) x0)) = (op (op (i1 x0) (op x0 x0)) (op (op x1 x1) (op (i1 x0) (i1 x0))))).trans ((s4_9 x0 x1 (i1 x0)) : (op (op (i1 x0) (op x0 x0)) (op (op x1 x1) (op (i1 x0) (i1 x0)))) = x1))
    have s4_20 : ∀ (x0 x1 : M), (op (op (i1 x0) (op x0 x0)) (op x1 x0)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (i1 x0) (op x0 x0)) (op h x0))) (s4_6 x1).symm) : (op (op (i1 x0) (op x0 x0)) (op x1 x0)) = (op (op (i1 x0) (op x0 x0)) (op (op (i1 x1) (i1 x1)) x0))).trans ((s4_17 x0 (i1 x1)) : (op (op (i1 x0) (op x0 x0)) (op (op (i1 x1) (i1 x1)) x0)) = (i1 x1)))
    have s4_25 : (i1 c900) = (i1 c901) := ((((s4_20 c910 c900).symm : (i1 c900) = (op (op (i1 c910) (op c910 c910)) (op c900 c910))).trans ((congrArg (fun (h : M) => (op (op (i1 c910) (op c910 c910)) h)) s4_8) : (op (op (i1 c910) (op c910 c910)) (op c900 c910)) = (op (op (i1 c910) (op c910 c910)) (op c901 c910)))).trans ((s4_20 c910 c901) : (op (op (i1 c910) (op c910 c910)) (op c901 c910)) = (i1 c901)))
    have s4_31 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_25) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_25) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_31 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 x1) x1) x0 (e4 x1 (op x0 x1))
  have j6 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x0 x1) (op x0 x0))) (op (op x2 x2) (op x3 x0))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op x0 (op (op x0 x1) (op x0 x0))) (op (op x2 x2) (op x3 x0))) = x2)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
    have s6_11 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 x1) x1) = x0)
    have s6_12 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s6_15 : ∀ (x0 x1 x2 : M), (op (op (i1 x0) (op x0 x0)) (op (op x1 x1) (op x2 (i1 x0)))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (i1 x0) (op x0 h)) (op (op x1 x1) (op x2 (i1 x0))))) (s6_8 x0).symm) : (op (op (i1 x0) (op x0 x0)) (op (op x1 x1) (op x2 (i1 x0)))) = (op (op (i1 x0) (op x0 (op (i1 x0) (i1 x0)))) (op (op x1 x1) (op x2 (i1 x0))))).trans ((congrArg (fun (h : M) => (op (op (i1 x0) (op h (op (i1 x0) (i1 x0)))) (op (op x1 x1) (op x2 (i1 x0))))) (s6_8 x0).symm) : (op (op (i1 x0) (op x0 (op (i1 x0) (i1 x0)))) (op (op x1 x1) (op x2 (i1 x0)))) = (op (op (i1 x0) (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0)))) (op (op x1 x1) (op x2 (i1 x0)))))).trans ((s6_7 (i1 x0) (i1 x0) x1 x2) : (op (op (i1 x0) (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0)))) (op (op x1 x1) (op x2 (i1 x0)))) = x1))
    have s6_26 : ∀ (x0 x1 : M), (op (op (i1 x0) (op x0 x0)) (op (op x1 x1) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (i1 x0) (op x0 x0)) (op (op x1 x1) h))) (s6_8 x0).symm) : (op (op (i1 x0) (op x0 x0)) (op (op x1 x1) x0)) = (op (op (i1 x0) (op x0 x0)) (op (op x1 x1) (op (i1 x0) (i1 x0))))).trans ((s6_15 x0 x1 (i1 x0)) : (op (op (i1 x0) (op x0 x0)) (op (op x1 x1) (op (i1 x0) (i1 x0)))) = x1))
    have s6_31 : ∀ (x0 x1 : M), (op (op (i1 x0) (op x0 x0)) (op x1 x0)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (i1 x0) (op x0 x0)) (op h x0))) (s6_8 x1).symm) : (op (op (i1 x0) (op x0 x0)) (op x1 x0)) = (op (op (i1 x0) (op x0 x0)) (op (op (i1 x1) (i1 x1)) x0))).trans ((s6_26 x0 (i1 x1)) : (op (op (i1 x0) (op x0 x0)) (op (op (i1 x1) (i1 x1)) x0)) = (i1 x1)))
    have s6_35 : ∀ (x0 x1 : M), (op (op (i1 (i1 x0)) x0) (op x1 (i1 x0))) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (i1 (i1 x0)) h) (op x1 (i1 x0)))) (s6_8 x0).symm) : (op (op (i1 (i1 x0)) x0) (op x1 (i1 x0))) = (op (op (i1 (i1 x0)) (op (i1 x0) (i1 x0))) (op x1 (i1 x0)))).trans ((s6_31 (i1 x0) x1) : (op (op (i1 (i1 x0)) (op (i1 x0) (i1 x0))) (op x1 (i1 x0))) = (i1 x1)))
    have s6_36 : ∀ (x0 : M), (op (op (i1 (i1 x0)) x0) x0) = (i1 (i1 x0)) := fun x0 => ((((congrArg (fun (h : M) => (op (op (i1 (i1 x0)) h) x0)) (s6_8 x0).symm) : (op (op (i1 (i1 x0)) x0) x0) = (op (op (i1 (i1 x0)) (op (i1 x0) (i1 x0))) x0)).trans ((congrArg (fun (h : M) => (op (op (i1 (i1 x0)) (op (i1 x0) (i1 x0))) h)) (s6_8 x0).symm) : (op (op (i1 (i1 x0)) (op (i1 x0) (i1 x0))) x0) = (op (op (i1 (i1 x0)) (op (i1 x0) (i1 x0))) (op (i1 x0) (i1 x0))))).trans ((s6_31 (i1 x0) (i1 x0)) : (op (op (i1 (i1 x0)) (op (i1 x0) (i1 x0))) (op (i1 x0) (i1 x0))) = (i1 (i1 x0))))
    have s6_37 : ∀ (x0 x1 : M), (op (op (i1 x0) (op x0 x0)) x1) = (i1 (i2 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (i1 x0) (op x0 x0)) h)) (s6_10 x1 x0).symm) : (op (op (i1 x0) (op x0 x0)) x1) = (op (op (i1 x0) (op x0 x0)) (op (i2 x1 x0) x0))).trans ((s6_31 x0 (i2 x1 x0)) : (op (op (i1 x0) (op x0 x0)) (op (i2 x1 x0) x0)) = (i1 (i2 x1 x0))))
    have s6_38 : ∀ (x0 x1 : M), (op (i1 x0) (op x0 x0)) = (i2 (i1 x1) (op x1 x0)) := fun x0 x1 => (((s6_11 (op (i1 x0) (op x0 x0)) (op x1 x0)).symm : (op (i1 x0) (op x0 x0)) = (i2 (op (op (i1 x0) (op x0 x0)) (op x1 x0)) (op x1 x0))).trans ((congrArg (fun (h : M) => (i2 h (op x1 x0))) (s6_31 x0 x1)) : (i2 (op (op (i1 x0) (op x0 x0)) (op x1 x0)) (op x1 x0)) = (i2 (i1 x1) (op x1 x0))))
    have s6_45 : ∀ (x0 : M), (op (i1 (i1 x0)) x0) = (i2 (i1 (i1 x0)) x0) := fun x0 => (((s6_11 (op (i1 (i1 x0)) x0) x0).symm : (op (i1 (i1 x0)) x0) = (i2 (op (op (i1 (i1 x0)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (s6_36 x0)) : (i2 (op (op (i1 (i1 x0)) x0) x0) x0) = (i2 (i1 (i1 x0)) x0)))
    have s6_57 : ∀ (x0 x1 : M), (op (i2 (i1 (i1 x0)) x0) (op x1 (i1 x0))) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 (i1 x0)))) (s6_45 x0).symm) : (op (i2 (i1 (i1 x0)) x0) (op x1 (i1 x0))) = (op (op (i1 (i1 x0)) x0) (op x1 (i1 x0)))).trans ((s6_35 x0 x1) : (op (op (i1 (i1 x0)) x0) (op x1 (i1 x0))) = (i1 x1)))
    have s6_59 : ∀ (x0 x1 : M), (op (i2 (i1 (i1 x0)) x0) x1) = (i1 (i2 x1 (i1 x0))) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i2 (i1 (i1 x0)) x0) h)) (s6_10 x1 (i1 x0)).symm) : (op (i2 (i1 (i1 x0)) x0) x1) = (op (i2 (i1 (i1 x0)) x0) (op (i2 x1 (i1 x0)) (i1 x0)))).trans ((s6_57 x0 (i2 x1 (i1 x0))) : (op (i2 (i1 (i1 x0)) x0) (op (i2 x1 (i1 x0)) (i1 x0))) = (i1 (i2 x1 (i1 x0)))))
    have s6_83 : ∀ (x0 x1 x2 : M), (op (i2 (i1 x0) (op x0 x1)) x2) = (i1 (i2 x2 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (s6_38 x1 x0).symm) : (op (i2 (i1 x0) (op x0 x1)) x2) = (op (op (i1 x1) (op x1 x1)) x2)).trans ((s6_37 x1 x2) : (op (op (i1 x1) (op x1 x1)) x2) = (i1 (i2 x2 x1))))
    have s6_138 : ∀ (x0 : M), (i1 (i2 x0 c900)) = (i1 (i2 x0 c901)) := fun x0 => ((((s6_83 c910 c900 x0).symm : (i1 (i2 x0 c900)) = (op (i2 (i1 c910) (op c910 c900)) x0)).trans ((congrArg (fun (h : M) => (op (i2 (i1 c910) h) x0)) s6_12) : (op (i2 (i1 c910) (op c910 c900)) x0) = (op (i2 (i1 c910) (op c910 c901)) x0))).trans ((s6_83 c910 c901 x0) : (op (i2 (i1 c910) (op c910 c901)) x0) = (i1 (i2 x0 c901))))
    have s6_152 : ∀ (x0 : M), (i2 x0 c900) = (i2 x0 c901) := fun x0 => (((((s6_8 (i2 x0 c900)).symm : (i2 x0 c900) = (op (i1 (i2 x0 c900)) (i1 (i2 x0 c900)))).trans ((congrArg (fun (h : M) => (op h (i1 (i2 x0 c900)))) (s6_138 x0)) : (op (i1 (i2 x0 c900)) (i1 (i2 x0 c900))) = (op (i1 (i2 x0 c901)) (i1 (i2 x0 c900))))).trans ((congrArg (fun (h : M) => (op (i1 (i2 x0 c901)) h)) (s6_138 x0)) : (op (i1 (i2 x0 c901)) (i1 (i2 x0 c900))) = (op (i1 (i2 x0 c901)) (i1 (i2 x0 c901))))).trans ((s6_8 (i2 x0 c901)) : (op (i1 (i2 x0 c901)) (i1 (i2 x0 c901))) = (i2 x0 c901)))
    have s6_166 : ∀ (x0 : M), (op (i2 x0 c901) c900) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h c900)) (s6_152 x0).symm) : (op (i2 x0 c901) c900) = (op (i2 x0 c900) c900)).trans ((s6_10 x0 c900) : (op (i2 x0 c900) c900) = x0))
    have s6_175 : (i1 (i2 c900 (i1 c901))) = (i1 (i1 c901)) := (((s6_59 c901 c900).symm : (i1 (i2 c900 (i1 c901))) = (op (i2 (i1 (i1 c901)) c901) c900)).trans ((s6_166 (i1 (i1 c901))) : (op (i2 (i1 (i1 c901)) c901) c900) = (i1 (i1 c901))))
    have s6_196 : (i2 c900 (i1 c901)) = (i1 c901) := (((((s6_8 (i2 c900 (i1 c901))).symm : (i2 c900 (i1 c901)) = (op (i1 (i2 c900 (i1 c901))) (i1 (i2 c900 (i1 c901))))).trans ((congrArg (fun (h : M) => (op h (i1 (i2 c900 (i1 c901))))) s6_175) : (op (i1 (i2 c900 (i1 c901))) (i1 (i2 c900 (i1 c901)))) = (op (i1 (i1 c901)) (i1 (i2 c900 (i1 c901)))))).trans ((congrArg (fun (h : M) => (op (i1 (i1 c901)) h)) s6_175) : (op (i1 (i1 c901)) (i1 (i2 c900 (i1 c901)))) = (op (i1 (i1 c901)) (i1 (i1 c901))))).trans ((s6_8 (i1 c901)) : (op (i1 (i1 c901)) (i1 (i1 c901))) = (i1 c901)))
    have s6_208 : c900 = c901 := ((((s6_10 c900 (i1 c901)).symm : c900 = (op (i2 c900 (i1 c901)) (i1 c901))).trans ((congrArg (fun (h : M) => (op h (i1 c901))) s6_196) : (op (i2 c900 (i1 c901)) (i1 c901)) = (op (i1 c901) (i1 c901)))).trans ((s6_8 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s6_208 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x1 x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x1 x0) x1) x0 (e6 x1 (op x1 x0))
  have e14 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x0 x1) (op x0 x0))) (op (op x2 x2) (op x3 x0))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op x0 (op (op x0 x1) (op x0 x0))) (op (op x2 x2) (op x3 x0))) = x2)
  have e17 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  have e19 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
  have e20 : ∀ (x0 x1 : M), (i3 (op x0 x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op x0 x1) x0) = x1)
  obtain ⟨d1, e39⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op x0 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = (d1 x0 x1) := fun x0 x1 => ((e39 x0 x1).symm : (op (op x0 x1) (op x0 x0)) = (d1 x0 x1))
  have e54 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 x1 (i3 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e19 x1 x0).symm) : (op x0 (op x1 x1)) = (op (op x1 (i3 x0 x1)) (op x1 x1))).trans ((e40 x1 (i3 x0 x1)) : (op (op x1 (i3 x0 x1)) (op x1 x1)) = (d1 x1 (i3 x0 x1))))
  have e73 : ∀ (x0 x1 : M), (d1 x0 (i3 (i2 x1 (op x0 x0)) x0)) = x1 := fun x0 x1 => (((e54 (i2 x1 (op x0 x0)) x0).symm : (d1 x0 (i3 (i2 x1 (op x0 x0)) x0)) = (op (i2 x1 (op x0 x0)) (op x0 x0))).trans ((e17 x1 (op x0 x0)) : (op (i2 x1 (op x0 x0)) (op x0 x0)) = x1))
  obtain ⟨d2, e87⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i3 (i2 x0 (op x1 x1)) x1) := ⟨fun x0 x1 => (i3 (i2 x0 (op x1 x1)) x1), fun x0 x1 => rfl⟩
  have e89 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e87 x1 x0)) : (d1 x0 (d2 x1 x0)) = (d1 x0 (i3 (i2 x1 (op x0 x0)) x0))).trans ((e73 x0 x1) : (d1 x0 (i3 (i2 x1 (op x0 x0)) x0)) = x1))
  have e1097 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (d1 x0 x1)) (op (op x2 x2) (op x3 x0))) = x2 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op x0 (d1 x0 h)) (op (op x2 x2) (op x3 x0)))) (e20 x0 x1).symm) : (op (op x0 (d1 x0 x1)) (op (op x2 x2) (op x3 x0))) = (op (op x0 (d1 x0 (i3 (op x0 x1) x0))) (op (op x2 x2) (op x3 x0)))).trans ((congrArg (fun (h : M) => (op (op x0 h) (op (op x2 x2) (op x3 x0)))) (e54 (op x0 x1) x0).symm) : (op (op x0 (d1 x0 (i3 (op x0 x1) x0))) (op (op x2 x2) (op x3 x0))) = (op (op x0 (op (op x0 x1) (op x0 x0))) (op (op x2 x2) (op x3 x0))))).trans ((e14 x0 x1 x2 x3) : (op (op x0 (op (op x0 x1) (op x0 x0))) (op (op x2 x2) (op x3 x0))) = x2))
  obtain ⟨d3, e1099⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x0) (op x0 x1)) := ⟨fun x0 x1 => (op (op x0 x0) (op x0 x1)), fun x0 x1 => rfl⟩
  have e1101 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x0 x1)) (d3 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (d1 x0 x1)) h)) (e1099 x2 x0)) : (op (op x0 (d1 x0 x1)) (d3 x2 x0)) = (op (op x0 (d1 x0 x1)) (op (op x2 x2) (op x2 x0)))).trans ((e1097 x0 x1 x2 x2) : (op (op x0 (d1 x0 x1)) (op (op x2 x2) (op x2 x0))) = x2))
  have e1158 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d3 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (d3 x2 x0))) (e89 x0 x1).symm) : (op (op x0 x1) (d3 x2 x0)) = (op (op x0 (d1 x0 (d2 x1 x0))) (d3 x2 x0))).trans ((e1101 x0 (d2 x1 x0) x2) : (op (op x0 (d1 x0 (d2 x1 x0))) (d3 x2 x0)) = x2))
  have e1337 : ∀ (x0 x1 x2 : M), (op x0 (d3 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d3 x1 x2))) (e19 x2 x0).symm) : (op x0 (d3 x1 x2)) = (op (op x2 (i3 x0 x2)) (d3 x1 x2))).trans ((e1158 x2 (i3 x0 x2) x1) : (op (op x2 (i3 x0 x2)) (d3 x1 x2)) = x1))
  have e1362 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e17 x0 (d3 x1 x0)).symm : x0 = (op (i2 x0 (d3 x1 x0)) (d3 x1 x0))).trans ((e1337 (i2 x0 (d3 x1 x0)) x1 x0) : (op (i2 x0 (d3 x1 x0)) (d3 x1 x0)) = x1))
  intro ua ub
  exact (e1362 ua ua).symm.trans (e1362 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) (op x0 x0)) (op (op (op x1 x1) (op x3 x1)) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 x3 : M) => hL x0 x1 x3 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) (op x0 x0)) (op (op (op x1 x1) (op x3 x1)) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

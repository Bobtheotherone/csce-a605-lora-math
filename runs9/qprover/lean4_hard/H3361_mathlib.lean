import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 x1) (op x0 (op x0 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 x1) (op x0 (op x0 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) = x2)
    have s2_4 : (op c900 (op c900 c910)) = (op c901 (op c901 c910)) := (hyp : (op c900 (op c900 c910)) = (op c901 (op c901 c910)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op c900 (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c900 c910) h))) s2_4) : (op c910 (op (op c900 c910) (op c900 (op c900 c910)))) = (op c910 (op (op c900 c910) (op c901 (op c901 c910)))))).trans ((s2_3 c910 c900 c901) : (op c910 (op (op c900 c910) (op c901 (op c901 c910)))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x0 x1)) x1) x0 (e2 x1 (op x0 (op x0 x1)))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c911 c910) (op c900 (op c900 c910))) = (op (op c911 c910) (op c901 (op c901 c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
    have s4_8 : (op (op c911 c910) (op c900 (op c900 c910))) = (op (op c911 c910) (op c901 (op c901 c910))) := (hyp : (op (op c911 c910) (op c900 (op c900 c910))) = (op (op c911 c910) (op c901 (op c901 c910))))
    have s4_12 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) (op (i1 x2 x0) x0))))).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) (op (i1 x2 x0) x0)))) = (i1 x2 x0)))
    have s4_187 : c900 = c901 := ((((((s4_7 c900 c910).symm : c900 = (i1 (op c900 (op c900 c910)) c910)).trans ((s4_12 c910 c911 (op c900 (op c900 c910))).symm : (i1 (op c900 (op c900 c910)) c910) = (op c910 (op (op c911 c910) (op c900 (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op c910 h)) s4_8) : (op c910 (op (op c911 c910) (op c900 (op c900 c910)))) = (op c910 (op (op c911 c910) (op c901 (op c901 c910)))))).trans ((s4_12 c910 c911 (op c901 (op c901 c910))) : (op c910 (op (op c911 c910) (op c901 (op c901 c910)))) = (i1 (op c901 (op c901 c910)) c910))).trans ((s4_7 c901 c910) : (i1 (op c901 (op c901 c910)) c910) = c901))
    exact (s4_187 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 x1) (op (i2 x3 x1 x2) (op (i2 x3 x1 x2) x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 x1) (op x0 (op x0 x1)))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 x1) (op x0 (op x0 x1)))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op c900 (op (op c911 c900) (op c910 (op c910 c900)))) = (op c901 (op (op c911 c901) (op c910 (op c910 c901)))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
    have s6_9 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
    have s6_10 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (i2 x2 x1 x0) (op (i2 x2 x1 x0) x1))) = x2 := fun x0 x1 x2 => ((e4 x1 x0 x2) : (op (op x0 x1) (op (i2 x2 x1 x0) (op (i2 x2 x1 x0) x1))) = x2)
    have s6_16 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) (op (i1 x2 x0) x0))))).trans ((s6_7 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) (op (i1 x2 x0) x0)))) = (i1 x2 x0)))
    have s6_47 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (op x1 x0) := fun x0 x1 x2 => ((((s6_9 (i2 x0 x1 x2) x1).symm : (i2 x0 x1 x2) = (i1 (op (i2 x0 x1 x2) (op (i2 x0 x1 x2) x1)) x1)).trans ((s6_16 x1 x2 (op (i2 x0 x1 x2) (op (i2 x0 x1 x2) x1))).symm : (i1 (op (i2 x0 x1 x2) (op (i2 x0 x1 x2) x1)) x1) = (op x1 (op (op x2 x1) (op (i2 x0 x1 x2) (op (i2 x0 x1 x2) x1)))))).trans ((congrArg (fun (h : M) => (op x1 h)) (s6_10 x2 x1 x0)) : (op x1 (op (op x2 x1) (op (i2 x0 x1 x2) (op (i2 x0 x1 x2) x1)))) = (op x1 x0)))
    have s6_53 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x1 x2) (op (op x1 x2) x1))) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 x1) (op (op x1 x2) (op h x1)))) (s6_47 x2 x1 x0).symm) : (op (op x0 x1) (op (op x1 x2) (op (op x1 x2) x1))) = (op (op x0 x1) (op (op x1 x2) (op (i2 x2 x1 x0) x1)))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (op h (op (i2 x2 x1 x0) x1)))) (s6_47 x2 x1 x0).symm) : (op (op x0 x1) (op (op x1 x2) (op (i2 x2 x1 x0) x1))) = (op (op x0 x1) (op (i2 x2 x1 x0) (op (i2 x2 x1 x0) x1))))).trans ((s6_10 x0 x1 x2) : (op (op x0 x1) (op (i2 x2 x1 x0) (op (i2 x2 x1 x0) x1))) = x2))
    have s6_60 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x3 x1) x2) := fun x0 x1 x2 x3 => (((((congrArg (fun (h : M) => (op (op x0 x1) h)) (s6_8 x2 x1).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (op (i1 x2 x1) (op (i1 x2 x1) x1)))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (op (i1 x2 x1) (op h x1)))) (s6_16 x1 x3 x2).symm) : (op (op x0 x1) (op (i1 x2 x1) (op (i1 x2 x1) x1))) = (op (op x0 x1) (op (i1 x2 x1) (op (op x1 (op (op x3 x1) x2)) x1))))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (op h (op (op x1 (op (op x3 x1) x2)) x1)))) (s6_16 x1 x3 x2).symm) : (op (op x0 x1) (op (i1 x2 x1) (op (op x1 (op (op x3 x1) x2)) x1))) = (op (op x0 x1) (op (op x1 (op (op x3 x1) x2)) (op (op x1 (op (op x3 x1) x2)) x1))))).trans ((s6_53 x0 x1 (op (op x3 x1) x2)) : (op (op x0 x1) (op (op x1 (op (op x3 x1) x2)) (op (op x1 (op (op x3 x1) x2)) x1))) = (op (op x3 x1) x2)))
    have s6_73 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (i1 x1 x2) x2)) x3) = (op x1 x3) := fun x0 x1 x2 x3 => (((s6_60 (i1 x1 x2) (op (i1 x1 x2) x2) x3 x0).symm : (op (op x0 (op (i1 x1 x2) x2)) x3) = (op (op (i1 x1 x2) (op (i1 x1 x2) x2)) x3)).trans ((congrArg (fun (h : M) => (op h x3)) (s6_8 x1 x2)) : (op (op (i1 x1 x2) (op (i1 x1 x2) x2)) x3) = (op x1 x3)))
    have s6_95 : ∀ (x0 x1 x2 : M), (op x0 (op (i1 x1 x2) x2)) = x1 := fun x0 x1 x2 => (((((s6_9 (op x0 (op (i1 x1 x2) x2)) x0).symm : (op x0 (op (i1 x1 x2) x2)) = (i1 (op (op x0 (op (i1 x1 x2) x2)) (op (op x0 (op (i1 x1 x2) x2)) x0)) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (s6_73 x0 x1 x2 (op (op x0 (op (i1 x1 x2) x2)) x0))) : (i1 (op (op x0 (op (i1 x1 x2) x2)) (op (op x0 (op (i1 x1 x2) x2)) x0)) x0) = (i1 (op x1 (op (op x0 (op (i1 x1 x2) x2)) x0)) x0))).trans ((congrArg (fun (h : M) => (i1 (op x1 h) x0)) (s6_73 x0 x1 x2 x0)) : (i1 (op x1 (op (op x0 (op (i1 x1 x2) x2)) x0)) x0) = (i1 (op x1 (op x1 x0)) x0))).trans ((s6_9 x1 x0) : (i1 (op x1 (op x1 x0)) x0) = x1))
    have s6_119 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_95 (i1 x2 (op (i1 x1 x0) x0)) x1 x0).symm) : (op x0 x1) = (op x0 (op (i1 x2 (op (i1 x1 x0) x0)) (op (i1 x1 x0) x0)))).trans ((s6_95 x0 x2 (op (i1 x1 x0) x0)) : (op x0 (op (i1 x2 (op (i1 x1 x0) x0)) (op (i1 x1 x0) x0))) = x2))
    exact (((s6_119 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_119 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i3 x3 x1 x2) (op (op x2 (i3 x3 x1 x2)) (op x1 (op x1 (i3 x3 x1 x2))))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x2 x0) (op x1 (op x1 x0))))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x2 x0) (op x1 (op x1 x0))))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op (op x2 x0) (op x1 (op x1 x0)))) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op x0 (op (op x2 x0) (op x1 (op x1 x0)))) x1 x2) x0 (e6 x1 x2 (op x0 (op (op x2 x0) (op x1 (op x1 x0)))))
  have j10 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s10_11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) = x2)
    have s10_12 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
    have s10_13 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
    have s10_17 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) x2 x1) = x0 := fun x0 x1 x2 => ((e7 x0 x2 x1) : (i3 (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) x2 x1) = x0)
    have s10_25 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s10_12 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) (op (i1 x2 x0) x0))))).trans ((s10_11 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) (op (i1 x2 x0) x0)))) = (i1 x2 x0)))
    have s10_85 : ∀ (x0 x1 x2 : M), (i3 x0 x0 x1) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i3 h x0 x1)) (s10_13 x0 x2).symm) : (i3 x0 x0 x1) = (i3 (i1 (op x0 (op x0 x2)) x2) x0 x1)).trans ((congrArg (fun (h : M) => (i3 h x0 x1)) (s10_25 x2 x1 (op x0 (op x0 x2))).symm) : (i3 (i1 (op x0 (op x0 x2)) x2) x0 x1) = (i3 (op x2 (op (op x1 x2) (op x0 (op x0 x2)))) x0 x1))).trans ((s10_17 x2 x1 x0) : (i3 (op x2 (op (op x1 x2) (op x0 (op x0 x2)))) x0 x1) = x2))
    exact (((s10_85 c900 c900 c900).symm : c900 = (i3 c900 c900 c900)).trans ((s10_85 c900 c900 c901) : (i3 c900 c900 c900) = c901))
  obtain ⟨i5, e10⟩ : ∃ i5 : M → M, ∀ (x1 : M), (op (op (i5 x1) (i5 x1)) (i5 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j10 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j10 a b h) x1)⟩
  have e11 : ∀ (x0 : M), (i5 (op (op x0 x0) x0)) = x0 := fun x0 => j10 (i5 (op (op x0 x0) x0)) x0 (e10 (op (op x0 x0) x0))
  have j12 : ∀ (c910 c900 c901 : M), (op (op c900 c900) c910) = (op (op c901 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s12_13 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) = x2)
    have s12_14 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
    have s12_15 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
    have s12_19 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) x2 x1) = x0 := fun x0 x1 x2 => ((e7 x0 x2 x1) : (i3 (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) x2 x1) = x0)
    have s12_32 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s12_14 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) (op (i1 x2 x0) x0))))).trans ((s12_13 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) (op (i1 x2 x0) x0)))) = (i1 x2 x0)))
    have s12_171 : ∀ (x0 x1 x2 : M), (i3 x0 x0 x1) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i3 h x0 x1)) (s12_15 x0 x2).symm) : (i3 x0 x0 x1) = (i3 (i1 (op x0 (op x0 x2)) x2) x0 x1)).trans ((congrArg (fun (h : M) => (i3 h x0 x1)) (s12_32 x2 x1 (op x0 (op x0 x2))).symm) : (i3 (i1 (op x0 (op x0 x2)) x2) x0 x1) = (i3 (op x2 (op (op x1 x2) (op x0 (op x0 x2)))) x0 x1))).trans ((s12_19 x2 x1 x0) : (i3 (op x2 (op (op x1 x2) (op x0 (op x0 x2)))) x0 x1) = x2))
    exact (((s12_171 c900 c900 c900).symm : c900 = (i3 c900 c900 c900)).trans ((s12_171 c900 c900 c901) : (i3 c900 c900 c900) = c901))
  obtain ⟨i6, e12⟩ : ∃ i6 : M → M → M, ∀ (x1 x2 : M), (op (op (i6 x2 x1) (i6 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j12 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j12 x1 a b h) x2)⟩
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op x2 (op x2 x0)))) = x2)
  have e15 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
  have e16 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
  have e24 : ∀ (x0 : M), (i5 (op (op x0 x0) x0)) = x0 := fun x0 => ((e11 x0) : (i5 (op (op x0 x0) x0)) = x0)
  have e25 : ∀ (x0 x1 : M), (op (op (i6 x0 x1) (i6 x0 x1)) x1) = x0 := fun x0 x1 => ((e12 x1 x0) : (op (op (i6 x0 x1) (i6 x0 x1)) x1) = x0)
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e29 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e28 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e30 : ∀ (x0 : M), (i5 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i5 h)) (e28 x0)) : (i5 (d1 x0)) = (i5 (op (op x0 x0) x0))).trans ((e24 x0) : (i5 (op (op x0 x0) x0)) = x0))
  have e55 : ∀ (x0 x1 x3 : M), (op (op x1 x0) (op (op x0 x3) (op (op x0 x3) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x1 x0) (op h (op h x0))), (e14 x0 x1 h)⟩) (op (op x1 x0) (op (op x0 x3) (op (op x0 x3) x0))) x3 (e14 x0 x1 (op x0 x3))
  obtain ⟨d2, e56⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (op x0 (op x0 x1))) := ⟨fun x0 x1 => (op (op x0 x1) (op x0 (op x0 x1))), fun x0 x1 => rfl⟩
  have e58 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e56 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (op x1 x0) (op x1 (op x1 x0))))).trans ((e14 x0 x1 x1) : (op x0 (op (op x1 x0) (op x1 (op x1 x0)))) = x1))
  have e60 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x1 x2) (op (op x1 x2) x1))) = x2 := fun x0 x1 x2 => ((e55 x1 x0 x2) : (op (op x0 x1) (op (op x1 x2) (op (op x1 x2) x1))) = x2)
  have e71 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e15 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) (op (i1 x2 x0) x0))))).trans ((e14 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) (op (i1 x2 x0) x0)))) = (i1 x2 x0)))
  have e79 : ∀ (x0 x1 : M), (i1 (op x0 x1) (d2 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op x0 h) (d2 x1 x0))) (e58 x0 x1).symm) : (i1 (op x0 x1) (d2 x1 x0)) = (i1 (op x0 (op x0 (d2 x1 x0))) (d2 x1 x0))).trans ((e16 x0 (d2 x1 x0)) : (i1 (op x0 (op x0 (d2 x1 x0))) (d2 x1 x0)) = x0))
  have e112 : ∀ (x0 x1 : M), (i1 x0 (d2 (d2 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (d2 x0 x1) x1))) (e58 x1 x0).symm) : (i1 x0 (d2 (d2 x0 x1) x1)) = (i1 (op x1 (d2 x0 x1)) (d2 (d2 x0 x1) x1))).trans ((e79 x1 (d2 x0 x1)) : (i1 (op x1 (d2 x0 x1)) (d2 (d2 x0 x1) x1)) = x1))
  have e116 : ∀ (x0 x2 : M), (d2 (d2 x0 (i1 x0 x2)) (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d2 (d2 x0 h) h), (e112 x0 h)⟩) (d2 (d2 x0 (i1 x0 x2)) (i1 x0 x2)) x2 (e112 x0 (i1 x0 x2))
  have e117 : ∀ (x0 x1 : M), (d2 (d2 x0 (i1 x0 x1)) (i1 x0 x1)) = x1 := fun x0 x1 => ((e116 x0 x1) : (d2 (d2 x0 (i1 x0 x1)) (i1 x0 x1)) = x1)
  have e173 : ∀ (x0 : M), (op x0 (d1 x0)) = (i1 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e29 x0).symm) : (op x0 (d1 x0)) = (op x0 (op (op x0 x0) x0))).trans ((e71 x0 x0 x0) : (op x0 (op (op x0 x0) x0)) = (i1 x0 x0)))
  have e206 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d1 x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e15 x1 x1).symm) : (op (op x0 x1) x1) = (op (op x0 x1) (op (i1 x1 x1) (op (i1 x1 x1) x1)))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (op (i1 x1 x1) (op h x1)))) (e173 x1).symm) : (op (op x0 x1) (op (i1 x1 x1) (op (i1 x1 x1) x1))) = (op (op x0 x1) (op (i1 x1 x1) (op (op x1 (d1 x1)) x1))))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (op h (op (op x1 (d1 x1)) x1)))) (e173 x1).symm) : (op (op x0 x1) (op (i1 x1 x1) (op (op x1 (d1 x1)) x1))) = (op (op x0 x1) (op (op x1 (d1 x1)) (op (op x1 (d1 x1)) x1))))).trans ((e60 x0 x1 (d1 x1)) : (op (op x0 x1) (op (op x1 (d1 x1)) (op (op x1 (d1 x1)) x1))) = (d1 x1)))
  have e212 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e25 x0 x1).symm) : (op x0 x1) = (op (op (op (i6 x0 x1) (i6 x0 x1)) x1) x1)).trans ((e206 (op (i6 x0 x1) (i6 x0 x1)) x1) : (op (op (op (i6 x0 x1) (i6 x0 x1)) x1) x1) = (d1 x1)))
  have e225 : ∀ (x0 x1 : M), (d1 (d2 x0 x1)) = x0 := fun x0 x1 => (((e212 x1 (d2 x0 x1)).symm : (d1 (d2 x0 x1)) = (op x1 (d2 x0 x1))).trans ((e58 x1 x0) : (op x1 (d2 x0 x1)) = x0))
  have e228 : ∀ (x0 x1 : M), (d2 x0 x1) = (i5 x0) := fun x0 x1 => (((e30 (d2 x0 x1)).symm : (d2 x0 x1) = (i5 (d1 (d2 x0 x1)))).trans ((congrArg (fun (h : M) => (i5 h)) (e225 x0 x1)) : (i5 (d1 (d2 x0 x1))) = (i5 x0)))
  have e230 : ∀ (x0 x1 : M), (d2 x0 (i1 x0 x1)) = (d1 x1) := fun x0 x1 => (((e225 (d2 x0 (i1 x0 x1)) (i1 x0 x1)).symm : (d2 x0 (i1 x0 x1)) = (d1 (d2 (d2 x0 (i1 x0 x1)) (i1 x0 x1)))).trans ((congrArg (fun (h : M) => (d1 h)) (e117 x0 x1)) : (d1 (d2 (d2 x0 (i1 x0 x1)) (i1 x0 x1))) = (d1 x1)))
  have e238 : ∀ (x0 x1 : M), (d1 x0) = (i5 x1) := fun x0 x1 => (((e230 x1 x0).symm : (d1 x0) = (d2 x1 (i1 x1 x0))).trans ((e228 x1 (i1 x1 x0)) : (d2 x1 (i1 x1 x0)) = (i5 x1)))
  have e239 : ∀ (x0 x1 : M), (d1 x0) = x1 := fun x0 x1 => (((e238 x0 (d1 x1)) : (d1 x0) = (i5 (d1 x1))).trans ((e30 x1) : (i5 (d1 x1)) = x1))
  intro ua ub
  exact (e239 ua ua).symm.trans (e239 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 x1) (op x0 (op x0 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

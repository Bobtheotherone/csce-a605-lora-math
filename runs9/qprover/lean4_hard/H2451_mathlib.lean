import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op (op x0 x0) x2)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op (op x0 x0) x2)) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op (op x2 x2) x1)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op (op x2 x2) x1)) x0) x0) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op c900 c900) (op (op c900 c900) c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op c900 c900) (op h c900)) c900) c900)) s2_4) : (op (op (op (op c900 c900) (op (op c900 c900) c900)) c900) c900) = (op (op (op (op c900 c900) (op (op c901 c901) c900)) c900) c900))).trans ((s2_3 c900 c900 c901) : (op (op (op (op c900 c900) (op (op c901 c901) c900)) c900) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op (op x2 x2) x1)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op (op x2 x2) x1)) x0) x0) = x2)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x2 x1)) x0) x0) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) (op h x1)) x0) x0)) (s4_6 x2).symm) : (op (op (op (op x0 x1) (op x2 x1)) x0) x0) = (op (op (op (op x0 x1) (op (op (i1 x2) (i1 x2)) x1)) x0) x0)).trans ((s4_5 x0 x1 (i1 x2)) : (op (op (op (op x0 x1) (op (op (i1 x2) (i1 x2)) x1)) x0) x0) = (i1 x2)))
    have s4_16 : (i1 c900) = (i1 c901) := ((((s4_10 c900 c910 c900).symm : (i1 c900) = (op (op (op (op c900 c910) (op c900 c910)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op c900 c910) h) c900) c900)) s4_8) : (op (op (op (op c900 c910) (op c900 c910)) c900) c900) = (op (op (op (op c900 c910) (op c901 c910)) c900) c900))).trans ((s4_10 c900 c910 c901) : (op (op (op (op c900 c910) (op c901 c910)) c900) c900) = (i1 c901)))
    have s4_19 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_16) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_16) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_19 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 x1) x1) x0 (e4 x1 (op x0 x1))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c910) c900) = (op (op c910 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op (op x2 x2) x1)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op (op x2 x2) x1)) x0) x0) = x2)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
    have s6_12 : (op (op c910 c910) c900) = (op (op c910 c910) c901) := (hyp : (op (op c910 c910) c900) = (op (op c910 c910) c901))
    have s6_16 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x2 x1)) x0) x0) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) (op h x1)) x0) x0)) (s6_8 x2).symm) : (op (op (op (op x0 x1) (op x2 x1)) x0) x0) = (op (op (op (op x0 x1) (op (op (i1 x2) (i1 x2)) x1)) x0) x0)).trans ((s6_7 x0 x1 (i1 x2)) : (op (op (op (op x0 x1) (op (op (i1 x2) (i1 x2)) x1)) x0) x0) = (i1 x2)))
    have s6_25 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x2) x0) x0) = (i1 (i2 x2 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) h) x0) x0)) (s6_10 x2 x1).symm) : (op (op (op (op x0 x1) x2) x0) x0) = (op (op (op (op x0 x1) (op (i2 x2 x1) x1)) x0) x0)).trans ((s6_16 x0 x1 (i2 x2 x1)) : (op (op (op (op x0 x1) (op (i2 x2 x1) x1)) x0) x0) = (i1 (i2 x2 x1))))
    have s6_52 : (i1 (i2 c900 c910)) = (i1 (i2 c901 c910)) := ((((s6_25 c910 c910 c900).symm : (i1 (i2 c900 c910)) = (op (op (op (op c910 c910) c900) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s6_12) : (op (op (op (op c910 c910) c900) c910) c910) = (op (op (op (op c910 c910) c901) c910) c910))).trans ((s6_25 c910 c910 c901) : (op (op (op (op c910 c910) c901) c910) c910) = (i1 (i2 c901 c910))))
    have s6_58 : (i2 c900 c910) = (i2 c901 c910) := (((((s6_8 (i2 c900 c910)).symm : (i2 c900 c910) = (op (i1 (i2 c900 c910)) (i1 (i2 c900 c910)))).trans ((congrArg (fun (h : M) => (op h (i1 (i2 c900 c910)))) s6_52) : (op (i1 (i2 c900 c910)) (i1 (i2 c900 c910))) = (op (i1 (i2 c901 c910)) (i1 (i2 c900 c910))))).trans ((congrArg (fun (h : M) => (op (i1 (i2 c901 c910)) h)) s6_52) : (op (i1 (i2 c901 c910)) (i1 (i2 c900 c910))) = (op (i1 (i2 c901 c910)) (i1 (i2 c901 c910))))).trans ((s6_8 (i2 c901 c910)) : (op (i1 (i2 c901 c910)) (i1 (i2 c901 c910))) = (i2 c901 c910)))
    have s6_62 : c900 = c901 := ((((s6_10 c900 c910).symm : c900 = (op (i2 c900 c910) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s6_58) : (op (i2 c900 c910) c910) = (op (i2 c901 c910) c910))).trans ((s6_10 c901 c910) : (op (i2 c901 c910) c910) = c901))
    exact (s6_62 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 x1) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op (op x2 x2) x1)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op (op x2 x2) x1)) x0) x0) = x2)
  have e9 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 x1) x1) = x0)
  have e13 : ∀ (x0 x1 : M), (op (op x0 x0) (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 x0) (i3 x1 x0)) = x1)
  have e20 : ∀ (x0 x1 : M), (op x0 (i3 x1 (i1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (i3 x1 (i1 x0)))) (e9 x0).symm) : (op x0 (i3 x1 (i1 x0))) = (op (op (i1 x0) (i1 x0)) (i3 x1 (i1 x0)))).trans ((e13 (i1 x0) x1) : (op (op (i1 x0) (i1 x0)) (i3 x1 (i1 x0))) = x1))
  have e24 : ∀ (x0 x1 : M), (i2 x0 (i3 x0 (i1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i3 x0 (i1 x1)))) (e20 x1 x0).symm) : (i2 x0 (i3 x0 (i1 x1))) = (i2 (op x1 (i3 x0 (i1 x1))) (i3 x0 (i1 x1)))).trans ((e12 x1 (i3 x0 (i1 x1))) : (i2 (op x1 (i3 x0 (i1 x1))) (i3 x0 (i1 x1))) = x1))
  have e29 : ∀ (x0 x2 : M), (i1 (i2 x0 (i3 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 x0 (i3 x0 h))) (fun (h : M) => ⟨(i1 h), (e24 x0 h)⟩) (i1 (i2 x0 (i3 x0 x2))) x2 (e24 x0 (i2 x0 (i3 x0 x2)))
  have e30 : ∀ (x0 x1 : M), (i1 (i2 x0 (i3 x0 x1))) = x1 := fun x0 x1 => ((e29 x0 x1) : (i1 (i2 x0 (i3 x0 x1))) = x1)
  obtain ⟨d1, e32⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (i2 x0 (i3 x0 x0)) := ⟨fun x0 => (i2 x0 (i3 x0 x0)), fun x0 => rfl⟩
  have e34 : ∀ (x0 : M), (i1 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e32 x0)) : (i1 (d1 x0)) = (i1 (i2 x0 (i3 x0 x0)))).trans ((e30 x0 x0) : (i1 (i2 x0 (i3 x0 x0))) = x0))
  have e41 : ∀ (x0 : M), (op x0 x0) = (d1 x0) := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e34 x0).symm) : (op x0 x0) = (op x0 (i1 (d1 x0)))).trans ((congrArg (fun (h : M) => (op h (i1 (d1 x0)))) (e34 x0).symm) : (op x0 (i1 (d1 x0))) = (op (i1 (d1 x0)) (i1 (d1 x0))))).trans ((e9 (d1 x0)) : (op (i1 (d1 x0)) (i1 (d1 x0))) = (d1 x0)))
  have e43 : ∀ (x0 x1 : M), (op (d1 x0) (i3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0) (i3 x1 h))) (e34 x0).symm) : (op (d1 x0) (i3 x1 x0)) = (op (d1 x0) (i3 x1 (i1 (d1 x0))))).trans ((e20 (d1 x0) x1) : (op (d1 x0) (i3 x1 (i1 (d1 x0)))) = x1))
  have e54 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op (d1 x2) x1)) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) (op h x1)) x0) x0)) (e41 x2).symm) : (op (op (op (op x0 x1) (op (d1 x2) x1)) x0) x0) = (op (op (op (op x0 x1) (op (op x2 x2) x1)) x0) x0)).trans ((e8 x0 x1 x2) : (op (op (op (op x0 x1) (op (op x2 x2) x1)) x0) x0) = x2))
  have e61 : ∀ (x0 x1 x3 : M), (op (op x0 x1) (op (d1 (op (op x3 x0) x0)) x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op x0 x1) (op (d1 h) x1)), (e54 x0 x1 h)⟩) (op (op x0 x1) (op (d1 (op (op x3 x0) x0)) x1)) x3 (e54 x0 x1 (op (op x3 x0) x0))
  have e66 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (d1 (op (op x2 x0) x0)) x1)) = x2 := fun x0 x1 x2 => ((e61 x0 x1 x2) : (op (op x0 x1) (op (d1 (op (op x2 x0) x0)) x1)) = x2)
  have e69 : ∀ (x0 x1 x3 : M), (d1 (op (op (op (op x0 x1) (op x3 x1)) x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op (op x0 x1) (op h x1)) x0) x0)) (fun (h : M) => ⟨(d1 h), (e54 x0 x1 h)⟩) (d1 (op (op (op (op x0 x1) (op x3 x1)) x0) x0)) x3 (e54 x0 x1 (op (op (op (op x0 x1) (op x3 x1)) x0) x0))
  have e70 : ∀ (x0 x1 x2 : M), (d1 (op (op (op (op x0 x1) (op x2 x1)) x0) x0)) = x2 := fun x0 x1 x2 => ((e69 x0 x1 x2) : (d1 (op (op (op (op x0 x1) (op x2 x1)) x0) x0)) = x2)
  have e232 : ∀ (x0 x1 : M), (d1 (op (op (d1 (op x0 x1)) x0) x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op (op h x0) x0))) (e41 (op x0 x1)).symm) : (d1 (op (op (d1 (op x0 x1)) x0) x0)) = (d1 (op (op (op (op x0 x1) (op x0 x1)) x0) x0))).trans ((e70 x0 x1 x0) : (d1 (op (op (op (op x0 x1) (op x0 x1)) x0) x0)) = x0))
  obtain ⟨d4, e314⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (op (d1 (op x0 x0)) x0) x0) := ⟨fun x0 => (op (op (d1 (op x0 x0)) x0) x0), fun x0 => rfl⟩
  have e315 : ∀ (x0 : M), (op (op (d1 (d1 x0)) x0) x0) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (op (op (d1 h) x0) x0)) (e41 x0).symm) : (op (op (d1 (d1 x0)) x0) x0) = (op (op (d1 (op x0 x0)) x0) x0)).trans ((e314 x0).symm : (op (op (d1 (op x0 x0)) x0) x0) = (d4 x0)))
  have e316 : ∀ (x0 : M), (d1 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h)) (e314 x0)) : (d1 (d4 x0)) = (d1 (op (op (d1 (op x0 x0)) x0) x0))).trans ((e232 x0 x0) : (d1 (op (op (d1 (op x0 x0)) x0) x0)) = x0))
  have e348 : ∀ (x0 x1 : M), (op x0 (i3 x1 (d4 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (i3 x1 (d4 x0)))) (e316 x0).symm) : (op x0 (i3 x1 (d4 x0))) = (op (d1 (d4 x0)) (i3 x1 (d4 x0)))).trans ((e43 (d4 x0) x1) : (op (d1 (d4 x0)) (i3 x1 (d4 x0))) = x1))
  have e371 : ∀ (x0 x1 : M), (d1 (op x0 x1)) = (d1 (d1 x0)) := fun x0 x1 => (((((e41 (op x0 x1)).symm : (d1 (op x0 x1)) = (op (op x0 x1) (op x0 x1))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (op h x1))) (e316 x0).symm) : (op (op x0 x1) (op x0 x1)) = (op (op x0 x1) (op (d1 (d4 x0)) x1)))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (op (d1 h) x1))) (e315 x0).symm) : (op (op x0 x1) (op (d1 (d4 x0)) x1)) = (op (op x0 x1) (op (d1 (op (op (d1 (d1 x0)) x0) x0)) x1)))).trans ((e66 x0 x1 (d1 (d1 x0))) : (op (op x0 x1) (op (d1 (op (op (d1 (d1 x0)) x0) x0)) x1)) = (d1 (d1 x0))))
  have e428 : ∀ (x0 x1 : M), (d1 x0) = (d1 (d1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h)) (e348 x1 x0).symm) : (d1 x0) = (d1 (op x1 (i3 x0 (d4 x1))))).trans ((e371 x1 (i3 x0 (d4 x1))) : (d1 (op x1 (i3 x0 (d4 x1)))) = (d1 (d1 x1))))
  have e437 : ∀ (x0 x1 : M), (d1 (d1 x0)) = x1 := fun x0 x1 => (((e428 (d4 x1) x0).symm : (d1 (d1 x0)) = (d1 (d4 x1))).trans ((e316 x1) : (d1 (d4 x1)) = x1))
  intro ua ub
  exact (e437 ua ua).symm.trans (e437 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op (op x0 x0) x2)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

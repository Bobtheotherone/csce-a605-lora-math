import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 x1)) (op x1 (op x0 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 x1)) (op x1 (op x0 x0))) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x0)) (op x0 (op x2 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 x0)) (op x0 (op x2 x2))) x0) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_7 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op c900 c900) (op c900 c900)) (op c900 (op c900 c900))) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op c900 c900) (op c900 c900)) (op c900 h)) c900)) s2_4) : (op (op (op (op c900 c900) (op c900 c900)) (op c900 (op c900 c900))) c900) = (op (op (op (op c900 c900) (op c900 c900)) (op c900 (op c901 c901))) c900))).trans ((s2_3 c900 c900 c901) : (op (op (op (op c900 c900) (op c900 c900)) (op c900 (op c901 c901))) c900) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x0)) (op x0 (op x2 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 x0)) (op x0 (op x2 x2))) x0) = x2)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x0)) (op x0 x2)) x0) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) (op x0 x0)) (op x0 h)) x0)) (s4_6 x2).symm) : (op (op (op (op x0 x1) (op x0 x0)) (op x0 x2)) x0) = (op (op (op (op x0 x1) (op x0 x0)) (op x0 (op (i1 x2) (i1 x2)))) x0)).trans ((s4_5 x0 x1 (i1 x2)) : (op (op (op (op x0 x1) (op x0 x0)) (op x0 (op (i1 x2) (i1 x2)))) x0) = (i1 x2)))
    have s4_24 : (i1 c900) = (i1 c901) := ((((s4_11 c910 c900 c900).symm : (i1 c900) = (op (op (op (op c910 c900) (op c910 c910)) (op c910 c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c900) (op c910 c910)) h) c910)) s4_8) : (op (op (op (op c910 c900) (op c910 c910)) (op c910 c900)) c910) = (op (op (op (op c910 c900) (op c910 c910)) (op c910 c901)) c910))).trans ((s4_11 c910 c900 c901) : (op (op (op (op c910 c900) (op c910 c910)) (op c910 c901)) c910) = (i1 c901)))
    have s4_31 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_24) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_24) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_31 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x0)) (op x0 (op x2 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 x0)) (op x0 (op x2 x2))) x0) = x2)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_18 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x1)) (op x1 (op x2 x2))) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x1)) (op x1 (op x2 x2))) x1)) (s6_10 x1 x0).symm) : (op (op (op x0 (op x1 x1)) (op x1 (op x2 x2))) x1) = (op (op (op (op x1 (i2 x0 x1)) (op x1 x1)) (op x1 (op x2 x2))) x1)).trans ((s6_7 x1 (i2 x0 x1) x2) : (op (op (op (op x1 (i2 x0 x1)) (op x1 x1)) (op x1 (op x2 x2))) x1) = x2))
    have s6_105 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 (op x2 x2))) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 (op x2 x2))) x1)) (s6_18 x0 (op x1 x1) x0).symm) : (op (op x0 (op x1 (op x2 x2))) x1) = (op (op (op (op (op x0 (op (op x1 x1) (op x1 x1))) (op (op x1 x1) (op x0 x0))) (op x1 x1)) (op x1 (op x2 x2))) x1)).trans ((s6_18 (op (op x0 (op (op x1 x1) (op x1 x1))) (op (op x1 x1) (op x0 x0))) x1 x2) : (op (op (op (op (op x0 (op (op x1 x1) (op x1 x1))) (op (op x1 x1) (op x0 x0))) (op x1 x1)) (op x1 (op x2 x2))) x1) = x2))
    have s6_113 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s6_105 x0 (op x1 (op x2 x2)) x0).symm) : (op x0 x1) = (op (op (op x0 (op (op x1 (op x2 x2)) (op x0 x0))) (op x1 (op x2 x2))) x1)).trans ((s6_105 (op x0 (op (op x1 (op x2 x2)) (op x0 x0))) x1 x2) : (op (op (op x0 (op (op x1 (op x2 x2)) (op x0 x0))) (op x1 (op x2 x2))) x1) = x2))
    exact (((s6_113 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_113 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (i3 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j6 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x0)) (op x0 (op x2 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 x0)) (op x0 (op x2 x2))) x0) = x2)
  have e9 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e13 : ∀ (x0 x1 : M), (op (i3 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (i3 x0 x1) (op x1 x1)) = x0)
  have e20 : ∀ (x0 x1 : M), (op (i3 x0 (i1 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (i3 x0 (i1 x1)) h)) (e9 x1).symm) : (op (i3 x0 (i1 x1)) x1) = (op (i3 x0 (i1 x1)) (op (i1 x1) (i1 x1)))).trans ((e13 x0 (i1 x1)) : (op (i3 x0 (i1 x1)) (op (i1 x1) (i1 x1))) = x0))
  have e24 : ∀ (x0 x1 : M), (i2 x0 (i3 x0 (i1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i3 x0 (i1 x1)))) (e20 x0 x1).symm) : (i2 x0 (i3 x0 (i1 x1))) = (i2 (op (i3 x0 (i1 x1)) x1) (i3 x0 (i1 x1)))).trans ((e12 (i3 x0 (i1 x1)) x1) : (i2 (op (i3 x0 (i1 x1)) x1) (i3 x0 (i1 x1))) = x1))
  have e29 : ∀ (x0 x2 : M), (i1 (i2 x0 (i3 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 x0 (i3 x0 h))) (fun (h : M) => ⟨(i1 h), (e24 x0 h)⟩) (i1 (i2 x0 (i3 x0 x2))) x2 (e24 x0 (i2 x0 (i3 x0 x2)))
  have e30 : ∀ (x0 x1 : M), (i1 (i2 x0 (i3 x0 x1))) = x1 := fun x0 x1 => ((e29 x0 x1) : (i1 (i2 x0 (i3 x0 x1))) = x1)
  obtain ⟨d1, e32⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (i2 x0 (i3 x0 x0)) := ⟨fun x0 => (i2 x0 (i3 x0 x0)), fun x0 => rfl⟩
  have e34 : ∀ (x0 : M), (i1 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e32 x0)) : (i1 (d1 x0)) = (i1 (i2 x0 (i3 x0 x0)))).trans ((e30 x0 x0) : (i1 (i2 x0 (i3 x0 x0))) = x0))
  have e41 : ∀ (x0 : M), (op x0 x0) = (d1 x0) := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e34 x0).symm) : (op x0 x0) = (op x0 (i1 (d1 x0)))).trans ((congrArg (fun (h : M) => (op h (i1 (d1 x0)))) (e34 x0).symm) : (op x0 (i1 (d1 x0))) = (op (i1 (d1 x0)) (i1 (d1 x0))))).trans ((e9 (d1 x0)) : (op (i1 (d1 x0)) (i1 (d1 x0))) = (d1 x0)))
  have e54 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (d1 x0)) (op x0 (d1 x2))) x0) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op (op x0 x1) (d1 x0)) (op x0 h)) x0)) (e41 x2).symm) : (op (op (op (op x0 x1) (d1 x0)) (op x0 (d1 x2))) x0) = (op (op (op (op x0 x1) (d1 x0)) (op x0 (op x2 x2))) x0)).trans ((congrArg (fun (h : M) => (op (op (op (op x0 x1) h) (op x0 (op x2 x2))) x0)) (e41 x0).symm) : (op (op (op (op x0 x1) (d1 x0)) (op x0 (op x2 x2))) x0) = (op (op (op (op x0 x1) (op x0 x0)) (op x0 (op x2 x2))) x0))).trans ((e8 x0 x1 x2) : (op (op (op (op x0 x1) (op x0 x0)) (op x0 (op x2 x2))) x0) = x2))
  have e55 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (d1 x0)) (op x0 (d1 (op x3 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 x1) (d1 x0)) (op x0 (d1 h))), (e54 x0 x1 h)⟩) (op (op (op x0 x1) (d1 x0)) (op x0 (d1 (op x3 x0)))) x3 (e54 x0 x1 (op x3 x0))
  have e60 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (d1 x0)) (op x0 (d1 (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e55 x0 x1 x2) : (op (op (op x0 x1) (d1 x0)) (op x0 (d1 (op x2 x0)))) = x2)
  have e65 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d1 x1)) (op x1 (d1 x2))) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (d1 x1)) (op x1 (d1 x2))) x1)) (e11 x1 x0).symm) : (op (op (op x0 (d1 x1)) (op x1 (d1 x2))) x1) = (op (op (op (op x1 (i2 x0 x1)) (d1 x1)) (op x1 (d1 x2))) x1)).trans ((e54 x1 (i2 x0 x1) x2) : (op (op (op (op x1 (i2 x0 x1)) (d1 x1)) (op x1 (d1 x2))) x1) = x2))
  have e72 : ∀ (x0 x1 : M), (op (op (d1 (d1 x0)) (op x0 (d1 x1))) x0) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op h (op x0 (d1 x1))) x0)) (e41 (d1 x0)).symm) : (op (op (d1 (d1 x0)) (op x0 (d1 x1))) x0) = (op (op (op (d1 x0) (d1 x0)) (op x0 (d1 x1))) x0)).trans ((congrArg (fun (h : M) => (op (op (op h (d1 x0)) (op x0 (d1 x1))) x0)) (e41 x0).symm) : (op (op (op (d1 x0) (d1 x0)) (op x0 (d1 x1))) x0) = (op (op (op (op x0 x0) (d1 x0)) (op x0 (d1 x1))) x0))).trans ((e54 x0 x0 x1) : (op (op (op (op x0 x0) (d1 x0)) (op x0 (d1 x1))) x0) = x1))
  have e106 : ∀ (x0 x1 : M), (op (d1 (d1 x0)) (op x0 (d1 (op x1 x0)))) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (op x0 (d1 (op x1 x0))))) (e41 (d1 x0)).symm) : (op (d1 (d1 x0)) (op x0 (d1 (op x1 x0)))) = (op (op (d1 x0) (d1 x0)) (op x0 (d1 (op x1 x0))))).trans ((congrArg (fun (h : M) => (op (op h (d1 x0)) (op x0 (d1 (op x1 x0))))) (e41 x0).symm) : (op (op (d1 x0) (d1 x0)) (op x0 (d1 (op x1 x0)))) = (op (op (op x0 x0) (d1 x0)) (op x0 (d1 (op x1 x0)))))).trans ((e60 x0 x0 x1) : (op (op (op x0 x0) (d1 x0)) (op x0 (d1 (op x1 x0)))) = x1))
  have e157 : ∀ (x0 x1 : M), (i2 x0 (op (d1 (d1 x1)) (op x1 (d1 x0)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (op (d1 (d1 x1)) (op x1 (d1 x0))))) (e72 x1 x0).symm) : (i2 x0 (op (d1 (d1 x1)) (op x1 (d1 x0)))) = (i2 (op (op (d1 (d1 x1)) (op x1 (d1 x0))) x1) (op (d1 (d1 x1)) (op x1 (d1 x0))))).trans ((e12 (op (d1 (d1 x1)) (op x1 (d1 x0))) x1) : (i2 (op (op (d1 (d1 x1)) (op x1 (d1 x0))) x1) (op (d1 (d1 x1)) (op x1 (d1 x0)))) = x1))
  have e190 : ∀ (x0 x1 : M), (op x0 (d1 (op x1 x0))) = (i2 x1 (d1 (d1 x0))) := fun x0 x1 => (((e12 (d1 (d1 x0)) (op x0 (d1 (op x1 x0)))).symm : (op x0 (d1 (op x1 x0))) = (i2 (op (d1 (d1 x0)) (op x0 (d1 (op x1 x0)))) (d1 (d1 x0)))).trans ((congrArg (fun (h : M) => (i2 h (d1 (d1 x0)))) (e106 x0 x1)) : (i2 (op (d1 (d1 x0)) (op x0 (d1 (op x1 x0)))) (d1 (d1 x0))) = (i2 x1 (d1 (d1 x0)))))
  have e630 : ∀ (x0 x2 : M), (op (d1 (d1 (i2 x0 x2))) (op (i2 x0 x2) (d1 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 x0 h)) (fun (h : M) => ⟨(op (d1 (d1 h)) (op h (d1 x0))), (e157 x0 h)⟩) (op (d1 (d1 (i2 x0 x2))) (op (i2 x0 x2) (d1 x0))) x2 (e157 x0 (i2 x0 x2))
  obtain ⟨d4, e631⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (d1 (d1 x0)) (op x0 (d1 x1))) := ⟨fun x0 x1 => (op (d1 (d1 x0)) (op x0 (d1 x1))), fun x0 x1 => rfl⟩
  have e633 : ∀ (x0 x1 : M), (i2 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 x0 h)) (e631 x1 x0)) : (i2 x0 (d4 x1 x0)) = (i2 x0 (op (d1 (d1 x1)) (op x1 (d1 x0))))).trans ((e157 x0 x1) : (i2 x0 (op (d1 (d1 x1)) (op x1 (d1 x0)))) = x1))
  have e634 : ∀ (x0 x1 : M), (d4 (i2 x0 x1) x0) = x1 := fun x0 x1 => (((e631 (i2 x0 x1) x0) : (d4 (i2 x0 x1) x0) = (op (d1 (d1 (i2 x0 x1))) (op (i2 x0 x1) (d1 x0)))).trans ((e630 x0 x1) : (op (d1 (d1 (i2 x0 x1))) (op (i2 x0 x1) (d1 x0))) = x1))
  have e648 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e633 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (i2 x1 (d4 x0 x1)))).trans ((e11 (d4 x0 x1) x1) : (op (d4 x0 x1) (i2 x1 (d4 x0 x1))) = x1))
  have e654 : ∀ (x0 x1 : M), (d4 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (op x1 x0))) (e12 x1 x0).symm) : (d4 x0 (op x1 x0)) = (d4 (i2 (op x1 x0) x1) (op x1 x0))).trans ((e634 (op x1 x0) x1) : (d4 (i2 (op x1 x0) x1) (op x1 x0)) = x1))
  have e1288 : ∀ (x0 x1 x3 : M), (op (op x0 (d1 x1)) (op x1 (d1 (op x3 x1)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op x0 (d1 x1)) (op x1 (d1 h))), (e65 x0 x1 h)⟩) (op (op x0 (d1 x1)) (op x1 (d1 (op x3 x1)))) x3 (e65 x0 x1 (op x3 x1))
  have e1289 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1)) (i2 x2 (d1 (d1 x1)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (d1 x1)) h)) (e190 x1 x2).symm) : (op (op x0 (d1 x1)) (i2 x2 (d1 (d1 x1)))) = (op (op x0 (d1 x1)) (op x1 (d1 (op x2 x1))))).trans ((e1288 x0 x1 x2) : (op (op x0 (d1 x1)) (op x1 (d1 (op x2 x1)))) = x2))
  have e1353 : ∀ (x0 x1 : M), (op x0 (d1 x1)) = (d1 (d1 x1)) := fun x0 x1 => ((((e654 (i2 x0 (d1 (d1 x1))) (op x0 (d1 x1))).symm : (op x0 (d1 x1)) = (d4 (i2 x0 (d1 (d1 x1))) (op (op x0 (d1 x1)) (i2 x0 (d1 (d1 x1)))))).trans ((congrArg (fun (h : M) => (d4 (i2 x0 (d1 (d1 x1))) h)) (e1289 x0 x1 x0)) : (d4 (i2 x0 (d1 (d1 x1))) (op (op x0 (d1 x1)) (i2 x0 (d1 (d1 x1))))) = (d4 (i2 x0 (d1 (d1 x1))) x0))).trans ((e634 x0 (d1 (d1 x1))) : (d4 (i2 x0 (d1 (d1 x1))) x0) = (d1 (d1 x1))))
  have e1479 : ∀ (x0 x1 : M), (d1 (d1 x0)) = x1 := fun x0 x1 => (((e1353 (d4 (d1 x0) x1) x0).symm : (d1 (d1 x0)) = (op (d4 (d1 x0) x1) (d1 x0))).trans ((e648 (d1 x0) x1) : (op (d4 (d1 x0) x1) (d1 x0)) = x1))
  intro ua ub
  exact (e1479 ua ua).symm.trans (e1479 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 x1)) (op x1 (op x0 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

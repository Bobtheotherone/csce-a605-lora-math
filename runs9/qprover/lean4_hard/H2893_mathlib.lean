import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 (op x0 x2)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 (op x0 x2)) (op x1 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 (op x1 x2)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x1 (op x1 x2)) (op x0 x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op x1 h) (op x0 x0))))) (s2_3 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (op x1 (op (op x2 x1) (op (op x2 (op x2 x0)) (op x1 x1))))) (op x0 x0))))).trans ((s2_3 x0 x1 (op (op x2 x1) (op (op x2 (op x2 x0)) (op x1 x1)))) : (op x0 (op (op x1 x0) (op (op x1 (op x1 (op (op x2 x1) (op (op x2 (op x2 x0)) (op x1 x1))))) (op x0 x0)))) = x1))
    have s2_10 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s2_7 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) (op x0 x0))))).trans ((s2_7 x0 x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) : (op x0 (op (op x1 x0) (op (op x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) (op x0 x0)))) = x1))
    have s2_11 : c900 = c901 := ((((s2_10 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op c900 (op c910 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c900 (op c910 c910))))) s2_4) : (op c910 (op (op c900 c910) (op c900 (op c910 c910)))) = (op c910 (op (op c901 c910) (op c900 (op c910 c910)))))).trans ((s2_10 c910 c901 c900) : (op c910 (op (op c901 c910) (op c900 (op c910 c910)))) = c901))
    exact (s2_11 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 (op x1 x2)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x1 (op x1 x2)) (op x0 x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op x1 h) (op x0 x0))))) (s4_5 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (op x1 (op (op x2 x1) (op (op x2 (op x2 x0)) (op x1 x1))))) (op x0 x0))))).trans ((s4_5 x0 x1 (op (op x2 x1) (op (op x2 (op x2 x0)) (op x1 x1)))) : (op x0 (op (op x1 x0) (op (op x1 (op x1 (op (op x2 x1) (op (op x2 (op x2 x0)) (op x1 x1))))) (op x0 x0)))) = x1))
    have s4_19 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s4_14 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) (op x0 x0))))).trans ((s4_14 x0 x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) : (op x0 (op (op x1 x0) (op (op x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) (op x0 x0)))) = x1))
    have s4_21 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))).trans ((s4_19 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))) = x1))
    have s4_28 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_21 (op x2 x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))).trans ((s4_21 x0 x2 (op (op x1 (op x2 x0)) x0)) : (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) = x2))
    exact (((s4_28 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_28 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 (op x1 x2)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x1 (op x1 x2)) (op x0 x0)))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_21 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op x1 h) (op x0 x0))))) (s6_10 x1 x2).symm) : (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (op x1 (i2 x2 x1))) (op x0 x0))))).trans ((s6_7 x0 x1 (i2 x2 x1)) : (op x0 (op (op x1 x0) (op (op x1 (op x1 (i2 x2 x1))) (op x0 x0)))) = x1))
    have s6_30 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s6_10 x1 x2).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (i2 x2 x1)) (op x0 x0))))).trans ((s6_21 x0 x1 (i2 x2 x1)) : (op x0 (op (op x1 x0) (op (op x1 (i2 x2 x1)) (op x0 x0)))) = x1))
    have s6_34 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s6_8 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))).trans ((s6_30 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))) = x1))
    have s6_42 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_10 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))).trans ((s6_34 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))) = x2))
    exact (((s6_42 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_42 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (i3 x2 x1) (op (i3 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x0 (op x0 x1)) x1) x0 (e6 x1 (op x0 (op x0 x1)))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 (op x1 x2)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x1 (op x1 x2)) (op x0 x0)))) = x1)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e14 : ∀ (x0 x1 : M), (i3 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op x0 (op x0 x1)) x1) = x0)
  have e25 : ∀ (x0 x1 : M), (i3 (op x0 x1) (i2 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op x0 h) (i2 x1 x0))) (e11 x0 x1).symm) : (i3 (op x0 x1) (i2 x1 x0)) = (i3 (op x0 (op x0 (i2 x1 x0))) (i2 x1 x0))).trans ((e14 x0 (i2 x1 x0)) : (i3 (op x0 (op x0 (i2 x1 x0))) (i2 x1 x0)) = x0))
  have e27 : ∀ (x0 x1 : M), (i3 x0 (i2 (i2 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (i2 (i2 x0 x1) x1))) (e11 x1 x0).symm) : (i3 x0 (i2 (i2 x0 x1) x1)) = (i3 (op x1 (i2 x0 x1)) (i2 (i2 x0 x1) x1))).trans ((e25 x1 (i2 x0 x1)) : (i3 (op x1 (i2 x0 x1)) (i2 (i2 x0 x1) x1)) = x1))
  have e40 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x0) (op (op (op x0 x3) (op (op x0 x3) x2)) (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (op (op h (op h x2)) (op x0 x0))), (e8 x0 h x2)⟩) (op (op (op x0 x3) x0) (op (op (op x0 x3) (op (op x0 x3) x2)) (op x0 x0))) x3 (e8 x0 (op x0 x3) x2)
  obtain ⟨d1, e41⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op (op x0 (op x0 x0)) (op x1 x1))) := ⟨fun x0 x1 => (op (op x0 x1) (op (op x0 (op x0 x0)) (op x1 x1))), fun x0 x1 => rfl⟩
  have e43 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e41 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 x0) (op (op x1 (op x1 x1)) (op x0 x0))))).trans ((e8 x0 x1 x1) : (op x0 (op (op x1 x0) (op (op x1 (op x1 x1)) (op x0 x0)))) = x1))
  have e44 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e41 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) x0) (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 x0)))).trans ((e40 x0 (op x0 x1) x1) : (op (op (op x0 x1) x0) (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 x0))) = x1))
  have e50 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op x1 h) (op x0 x0))))) (e11 x1 x2).symm) : (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (op x1 (i2 x2 x1))) (op x0 x0))))).trans ((e8 x0 x1 (i2 x2 x1)) : (op x0 (op (op x1 x0) (op (op x1 (op x1 (i2 x2 x1))) (op x0 x0)))) = x1))
  have e61 : ∀ (x0 x1 : M), (i1 x0 (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d1 x0 x1))) (e43 x1 x0).symm) : (i1 x0 (d1 x0 x1)) = (i1 (op x1 (d1 x0 x1)) (d1 x0 x1))).trans ((e10 x1 (d1 x0 x1)) : (i1 (op x1 (d1 x0 x1)) (d1 x0 x1)) = x1))
  have e62 : ∀ (x0 x1 : M), (i2 x0 x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e43 x1 x0).symm) : (i2 x0 x1) = (i2 (op x1 (d1 x0 x1)) x1)).trans ((e12 x1 (d1 x0 x1)) : (i2 (op x1 (d1 x0 x1)) x1) = (d1 x0 x1)))
  have e74 : ∀ (x0 x1 : M), (i3 x0 (d1 (d1 x0 x1) x1)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (i3 x0 h)) (e62 (d1 x0 x1) x1).symm) : (i3 x0 (d1 (d1 x0 x1) x1)) = (i3 x0 (i2 (d1 x0 x1) x1))).trans ((congrArg (fun (h : M) => (i3 x0 (i2 h x1))) (e62 x0 x1).symm) : (i3 x0 (i2 (d1 x0 x1) x1)) = (i3 x0 (i2 (i2 x0 x1) x1)))).trans ((e27 x0 x1) : (i3 x0 (i2 (i2 x0 x1) x1)) = x1))
  have e75 : ∀ (x0 x2 : M), (d1 (d1 x0 (i3 x0 x2)) (i3 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i3 x0 h)) (fun (h : M) => ⟨(d1 (d1 x0 h) h), (e74 x0 h)⟩) (d1 (d1 x0 (i3 x0 x2)) (i3 x0 x2)) x2 (e74 x0 (i3 x0 x2))
  have e76 : ∀ (x0 x1 : M), (d1 (d1 x0 (i3 x0 x1)) (i3 x0 x1)) = x1 := fun x0 x1 => ((e75 x0 x1) : (d1 (d1 x0 (i3 x0 x1)) (i3 x0 x1)) = x1)
  have e78 : ∀ (x0 x1 : M), (i1 (d1 x0 (i3 x0 x1)) x1) = (i3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d1 x0 (i3 x0 x1)) h)) (e76 x0 x1).symm) : (i1 (d1 x0 (i3 x0 x1)) x1) = (i1 (d1 x0 (i3 x0 x1)) (d1 (d1 x0 (i3 x0 x1)) (i3 x0 x1)))).trans ((e61 (d1 x0 (i3 x0 x1)) (i3 x0 x1)) : (i1 (d1 x0 (i3 x0 x1)) (d1 (d1 x0 (i3 x0 x1)) (i3 x0 x1))) = (i3 x0 x1)))
  have e94 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x0) (op (op (op x0 x3) x2) (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (op (op h x2) (op x0 x0))), (e50 x0 h x2)⟩) (op (op (op x0 x3) x0) (op (op (op x0 x3) x2) (op x0 x0))) x3 (e50 x0 (op x0 x3) x2)
  have e95 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (op (op (op x0 x1) x2) (op x0 x0))) = x1 := fun x0 x1 x2 => ((e94 x0 x2 x1) : (op (op (op x0 x1) x0) (op (op (op x0 x1) x2) (op x0 x0))) = x1)
  have e103 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (e43 x1 x2).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (d1 x2 x1)) (op x0 x0))))).trans ((e50 x0 x1 (d1 x2 x1)) : (op x0 (op (op x1 x0) (op (op x1 (d1 x2 x1)) (op x0 x0)))) = x1))
  have e111 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (i3 x1 (op x0 x0)) := fun x0 x1 => (((e14 (op (op x0 x1) x0) (op x0 x0)).symm : (op (op x0 x1) x0) = (i3 (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) (op x0 x0))) (op x0 x0))).trans ((congrArg (fun (h : M) => (i3 h (op x0 x0))) (e95 x0 x1 x0)) : (i3 (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) (op x0 x0))) (op x0 x0)) = (i3 x1 (op x0 x0))))
  have e162 : ∀ (x0 x2 x3 : M), (op (op x0 (op x3 (op x2 (op x0 x0)))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op x2 (op x0 x0))))) (fun (h : M) => ⟨(op h x0), (e103 x0 h x2)⟩) (op (op x0 (op x3 (op x2 (op x0 x0)))) x0) x3 (e103 x0 (op x0 (op x3 (op x2 (op x0 x0)))) x2)
  have e163 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 (op x2 x2))) (op x2 x2)) = x0 := fun x0 x1 x2 => (((e111 x2 (op x0 (op x1 (op x2 x2)))).symm : (i3 (op x0 (op x1 (op x2 x2))) (op x2 x2)) = (op (op x2 (op x0 (op x1 (op x2 x2)))) x2)).trans ((e162 x2 x1 x0) : (op (op x2 (op x0 (op x1 (op x2 x2)))) x2) = x0))
  have e215 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((((e10 x0 (op x0 x0)).symm : x0 = (i1 (op x0 (op x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (i1 h (op x0 x0))) (e44 x1 (op x0 (op x0 x0))).symm) : (i1 (op x0 (op x0 x0)) (op x0 x0)) = (i1 (d1 (op x1 (op x0 (op x0 x0))) x1) (op x0 x0)))).trans ((congrArg (fun (h : M) => (i1 (d1 (op x1 (op x0 (op x0 x0))) h) (op x0 x0))) (e163 x1 x0 x0).symm) : (i1 (d1 (op x1 (op x0 (op x0 x0))) x1) (op x0 x0)) = (i1 (d1 (op x1 (op x0 (op x0 x0))) (i3 (op x1 (op x0 (op x0 x0))) (op x0 x0))) (op x0 x0)))).trans ((e78 (op x1 (op x0 (op x0 x0))) (op x0 x0)) : (i1 (d1 (op x1 (op x0 (op x0 x0))) (i3 (op x1 (op x0 (op x0 x0))) (op x0 x0))) (op x0 x0)) = (i3 (op x1 (op x0 (op x0 x0))) (op x0 x0)))).trans ((e163 x1 x0 x0) : (i3 (op x1 (op x0 (op x0 x0))) (op x0 x0)) = x1))
  intro ua ub
  exact (e215 ua ua).symm.trans (e215 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 (op x0 x2)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

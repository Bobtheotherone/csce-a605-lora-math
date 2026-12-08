import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op (op x2 x3) (op x2 x1))))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op (op x2 x3) (op x2 x1)))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x2 x3) (op x2 x0)))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x2 x3) (op x2 x0)))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op c910 (op c910 (op c910 (op (op c900 c910) (op (op c900 c900) (op c900 c910))))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op c910 (op h (op (op c900 c900) (op c900 c910))))))) s2_4) : (op c910 (op c910 (op c910 (op (op c900 c910) (op (op c900 c900) (op c900 c910)))))) = (op c910 (op c910 (op c910 (op (op c901 c910) (op (op c900 c900) (op c900 c910)))))))).trans ((s2_3 c910 c901 c900 c900) : (op c910 (op c910 (op c910 (op (op c901 c910) (op (op c900 c900) (op c900 c910)))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x2 x3) (op x2 x0)))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x2 x3) (op x2 x0)))))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_16 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 x0)))))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op x1 x0) (op h (op x3 x0))))))) (s4_5 x3 x2 x0 x0).symm) : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 x0)))))) = (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x3 (op x3 (op x3 (op (op x2 x3) (op (op x0 x0) (op x0 x3)))))) (op x3 x0))))))).trans ((s4_5 x0 x1 x3 (op x3 (op x3 (op (op x2 x3) (op (op x0 x0) (op x0 x3)))))) : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x3 (op x3 (op x3 (op (op x2 x3) (op (op x0 x0) (op x0 x3)))))) (op x3 x0)))))) = x1))
    have s4_18 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 x0) x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op x1 x0) h))))) (s4_6 x2 (op x0 x0)).symm) : (op x0 (op x0 (op x0 (op (op x1 x0) x2)))) = (op x0 (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))))).trans ((s4_16 x0 x1 (i1 x2 (op x0 x0)) x0) : (op x0 (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))))) = x1))
    have s4_26 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 h)))) (s4_18 (op x2 x0) x1 x0).symm) : (op x0 (op x0 (op x0 x1))) = (op x0 (op x0 (op x0 (op (op x2 x0) (op (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))))))).trans ((s4_18 x0 x2 (op (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))) : (op x0 (op x0 (op x0 (op (op x2 x0) (op (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) x0))))))) = x2))
    exact (((s4_26 c900 c900 c900).symm : c900 = (op c900 (op c900 (op c900 c900)))).trans ((s4_26 c900 c900 c901) : (op c900 (op c900 (op c900 c900))) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c911) (op c900 c910)) = (op (op c901 c911) (op c901 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x2 x3) (op x2 x0)))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x2 x3) (op x2 x0)))))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_22 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 x0)))))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op x1 x0) (op h (op x3 x0))))))) (s6_10 x3 x2).symm) : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 x0)))))) = (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x3 (i2 x2 x3)) (op x3 x0))))))).trans ((s6_7 x0 x1 x3 (i2 x2 x3)) : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x3 (i2 x2 x3)) (op x3 x0)))))) = x1))
    have s6_29 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 x0) x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op x1 x0) h))))) (s6_8 x2 (op x0 x0)).symm) : (op x0 (op x0 (op x0 (op (op x1 x0) x2)))) = (op x0 (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))))).trans ((s6_22 x0 x1 (i1 x2 (op x0 x0)) x0) : (op x0 (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))))) = x1))
    have s6_39 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 h)))) (s6_10 (op x2 x0) x1).symm) : (op x0 (op x0 (op x0 x1))) = (op x0 (op x0 (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))))).trans ((s6_29 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op x0 (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))))) = x2))
    exact (((s6_39 c900 c900 c900).symm : c900 = (op c900 (op c900 (op c900 c900)))).trans ((s6_39 c900 c900 c901) : (op c900 (op c900 (op c900 c900))) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i3 x3 x1 x2) x2) (op (i3 x3 x1 x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x2) (op x0 x1))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x2) (op x0 x1))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x2) (op x0 x1)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op x0 x2) (op x0 x1)) x1 x2) x0 (e6 x1 x2 (op (op x0 x2) (op x0 x1)))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x2 x3) (op x2 x0)))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x2 x3) (op x2 x0)))))) = x1)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e14 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x0 x2)) x2 x1) = x0 := fun x0 x1 x2 => ((e7 x0 x2 x1) : (i3 (op (op x0 x1) (op x0 x2)) x2 x1) = x0)
  have e23 : ∀ (x1 x2 x3 : M), (op (op (i3 x3 x2 x1) x1) (op (i3 x3 x2 x1) x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i3 h x2 x1)) (fun (h : M) => ⟨(op (op h x1) (op h x2)), (e14 h x1 x2)⟩) (op (op (i3 x3 x2 x1) x1) (op (i3 x3 x2 x1) x2)) x3 (e14 (i3 x3 x2 x1) x1 x2)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e24 x0 x1 x2).symm : (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2))
  have e27 : ∀ (x0 x1 x2 : M), (d1 (i3 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e24 (i3 x0 x1 x2) x2 x1) : (d1 (i3 x0 x1 x2) x2 x1) = (op (op (i3 x0 x1 x2) x2) (op (i3 x0 x1 x2) x1))).trans ((e23 x2 x1 x0) : (op (op (i3 x0 x1 x2) x2) (op (i3 x0 x1 x2) x1)) = x0))
  have e30 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x2)) x2 (i2 x0 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h (op x1 x2)) x2 (i2 x0 x1))) (e11 x1 x0).symm) : (i3 (op x0 (op x1 x2)) x2 (i2 x0 x1)) = (i3 (op (op x1 (i2 x0 x1)) (op x1 x2)) x2 (i2 x0 x1))).trans ((e14 x1 (i2 x0 x1) x2) : (i3 (op (op x1 (i2 x0 x1)) (op x1 x2)) x2 (i2 x0 x1)) = x1))
  have e10685 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (d1 x2 x3 x0))))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op x1 x0) h))))) (e25 x2 x3 x0).symm) : (op x0 (op x0 (op x0 (op (op x1 x0) (d1 x2 x3 x0))))) = (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x2 x3) (op x2 x0))))))).trans ((e8 x0 x1 x2 x3) : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x2 x3) (op x2 x0)))))) = x1))
  have e10686 : ∀ (x0 x2 x3 x4 : M), (op x0 (op x0 (op (op (op x0 x4) x0) (d1 x2 x3 x0)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op x0 (op (op h x0) (d1 x2 x3 x0)))), (e10685 x0 h x2 x3)⟩) (op x0 (op x0 (op (op (op x0 x4) x0) (d1 x2 x3 x0)))) x4 (e10685 x0 (op x0 x4) x2 x3)
  obtain ⟨d6, e10687⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op x1 (op x1 (op (op x0 x1) (d1 x0 x0 x1)))) := ⟨fun x0 x1 => (op x1 (op x1 (op (op x0 x1) (d1 x0 x0 x1)))), fun x0 x1 => rfl⟩
  have e10689 : ∀ (x0 x1 : M), (op x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e10687 x1 x0)) : (op x0 (d6 x1 x0)) = (op x0 (op x0 (op x0 (op (op x1 x0) (d1 x1 x1 x0)))))).trans ((e10685 x0 x1 x1 x1) : (op x0 (op x0 (op x0 (op (op x1 x0) (d1 x1 x1 x0))))) = x1))
  have e10690 : ∀ (x0 x1 : M), (d6 (op x0 x1) x0) = x1 := fun x0 x1 => (((e10687 (op x0 x1) x0) : (d6 (op x0 x1) x0) = (op x0 (op x0 (op (op (op x0 x1) x0) (d1 (op x0 x1) (op x0 x1) x0))))).trans ((e10686 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op x0 (op (op (op x0 x1) x0) (d1 (op x0 x1) (op x0 x1) x0)))) = x1))
  have e10691 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op x0 x1) x0) (d1 x2 x3 x0)))) = x1 := fun x0 x1 x2 x3 => ((e10686 x0 x2 x3 x1) : (op x0 (op x0 (op (op (op x0 x1) x0) (d1 x2 x3 x0)))) = x1)
  obtain ⟨d7, e10693⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (op x1 (op (op x0 x1) (d1 x0 x0 x1))) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) (d1 x0 x0 x1))), fun x0 x1 => rfl⟩
  have e10695 : ∀ (x0 x1 : M), (op x0 (op x0 (d7 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e10693 x1 x0)) : (op x0 (op x0 (d7 x1 x0))) = (op x0 (op x0 (op x0 (op (op x1 x0) (d1 x1 x1 x0)))))).trans ((e10685 x0 x1 x1 x1) : (op x0 (op x0 (op x0 (op (op x1 x0) (d1 x1 x1 x0))))) = x1))
  have e10955 : ∀ (x0 x1 : M), (i2 x0 x1) = (d6 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e10689 x1 x0).symm) : (i2 x0 x1) = (i2 (op x1 (d6 x0 x1)) x1)).trans ((e12 x1 (d6 x0 x1)) : (i2 (op x1 (d6 x0 x1)) x1) = (d6 x0 x1)))
  have e11173 : ∀ (x0 x1 : M), (i3 x0 (d7 x0 x1) (i2 x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (d7 x0 x1) (i2 x1 x1))) (e10695 x1 x0).symm) : (i3 x0 (d7 x0 x1) (i2 x1 x1)) = (i3 (op x1 (op x1 (d7 x0 x1))) (d7 x0 x1) (i2 x1 x1))).trans ((e30 x1 x1 (d7 x0 x1)) : (i3 (op x1 (op x1 (d7 x0 x1))) (d7 x0 x1) (i2 x1 x1)) = x1))
  have e11335 : ∀ (x0 x1 : M), (op x0 (d7 x1 x0)) = (d6 x1 x0) := fun x0 x1 => (((e10690 x0 (op x0 (d7 x1 x0))).symm : (op x0 (d7 x1 x0)) = (d6 (op x0 (op x0 (d7 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d6 h x0)) (e10695 x0 x1)) : (d6 (op x0 (op x0 (d7 x1 x0))) x0) = (d6 x1 x0)))
  obtain ⟨d9, e11563⟩ : ∃ d9 : M → M → M, ∀ (x0 x1 : M), (d9 x0 x1) = (op x1 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x1 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e11564 : ∀ (x0 x1 : M), (op x0 (op x0 (op x0 x1))) = (d9 x1 x0) := fun x0 x1 => ((e11563 x1 x0).symm : (op x0 (op x0 (op x0 x1))) = (d9 x1 x0))
  have e12050 : ∀ (x0 x1 : M), (d9 (d7 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e11564 x1 (d7 x0 x1)).symm : (d9 (d7 x0 x1) x1) = (op x1 (op x1 (op x1 (d7 x0 x1))))).trans ((congrArg (fun (h : M) => (op x1 h)) (e10695 x1 x0)) : (op x1 (op x1 (op x1 (d7 x0 x1)))) = (op x1 x0)))
  have e13212 : ∀ (x0 x1 : M), (i3 x0 (d7 x0 x1) (d6 x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 x0 (d7 x0 x1) h)) (e10955 x1 x1).symm) : (i3 x0 (d7 x0 x1) (d6 x1 x1)) = (i3 x0 (d7 x0 x1) (i2 x1 x1))).trans ((e11173 x0 x1) : (i3 x0 (d7 x0 x1) (i2 x1 x1)) = x1))
  have e13213 : ∀ (x0 x1 : M), (d1 x0 (d6 x0 x0) (d7 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d6 x0 x0) (d7 x1 x0))) (e13212 x1 x0).symm) : (d1 x0 (d6 x0 x0) (d7 x1 x0)) = (d1 (i3 x1 (d7 x1 x0) (d6 x0 x0)) (d6 x0 x0) (d7 x1 x0))).trans ((e27 x1 (d7 x1 x0) (d6 x0 x0)) : (d1 (i3 x1 (d7 x1 x0) (d6 x0 x0)) (d6 x0 x0) (d7 x1 x0)) = x1))
  have e13459 : ∀ (x0 x2 : M), (d7 (d1 x0 (d6 x0 x0) x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 (d6 x0 x0) h)) (fun (h : M) => ⟨(d7 h x0), (e13213 x0 h)⟩) (d7 (d1 x0 (d6 x0 x0) x2) x0) x2 (e13213 x0 (d1 x0 (d6 x0 x0) x2))
  have e13460 : ∀ (x0 x1 : M), (d7 (d1 x0 (d6 x0 x0) x1) x0) = x1 := fun x0 x1 => ((e13459 x0 x1) : (d7 (d1 x0 (d6 x0 x0) x1) x0) = x1)
  obtain ⟨d10, e13469⟩ : ∃ d10 : M → M → M, ∀ (x0 x1 : M), (d10 x0 x1) = (d1 x1 (d6 x1 x1) x0) := ⟨fun x0 x1 => (d1 x1 (d6 x1 x1) x0), fun x0 x1 => rfl⟩
  have e13471 : ∀ (x0 x1 : M), (d7 (d10 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d7 h x1)) (e13469 x0 x1)) : (d7 (d10 x0 x1) x1) = (d7 (d1 x1 (d6 x1 x1) x0) x1)).trans ((e13460 x1 x0) : (d7 (d1 x1 (d6 x1 x1) x0) x1) = x0))
  have e13480 : ∀ (x0 x1 : M), (d6 (d10 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e11335 x1 (d10 x0 x1)).symm : (d6 (d10 x0 x1) x1) = (op x1 (d7 (d10 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e13471 x0 x1)) : (op x1 (d7 (d10 x0 x1) x1)) = (op x1 x0)))
  have e13481 : ∀ (x0 x1 : M), (op x0 (d10 x1 x0)) = (d9 x1 x0) := fun x0 x1 => (((e12050 (d10 x1 x0) x0).symm : (op x0 (d10 x1 x0)) = (d9 (d7 (d10 x1 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d9 h x0)) (e13471 x1 x0)) : (d9 (d7 (d10 x1 x0) x0) x0) = (d9 x1 x0)))
  have e13678 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d10 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e13480 x1 x0).symm) : (op x0 (op x0 x1)) = (op x0 (d6 (d10 x1 x0) x0))).trans ((e10689 x0 (d10 x1 x0)) : (op x0 (d6 (d10 x1 x0) x0)) = (d10 x1 x0)))
  have e15649 : ∀ (x0 x1 x2 x3 : M), (d10 (op (op (op x0 x1) x0) (d1 x2 x3 x0)) x0) = x1 := fun x0 x1 x2 x3 => (((e13678 x0 (op (op (op x0 x1) x0) (d1 x2 x3 x0))).symm : (d10 (op (op (op x0 x1) x0) (d1 x2 x3 x0)) x0) = (op x0 (op x0 (op (op (op x0 x1) x0) (d1 x2 x3 x0))))).trans ((e10691 x0 x1 x2 x3) : (op x0 (op x0 (op (op (op x0 x1) x0) (d1 x2 x3 x0)))) = x1))
  have e15650 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (d10 x4 x0)) x0) (d1 x2 x3 x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (d10 h x0)) (fun (h : M) => ⟨(op (op (op x0 h) x0) (d1 x2 x3 x0)), (e15649 x0 h x2 x3)⟩) (op (op (op x0 (d10 x4 x0)) x0) (d1 x2 x3 x0)) x4 (e15649 x0 (d10 x4 x0) x2 x3)
  have e15651 : ∀ (x0 x1 x2 x3 : M), (op (op (d9 x0 x1) x1) (d1 x2 x3 x1)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h x1) (d1 x2 x3 x1))) (e13481 x1 x0).symm) : (op (op (d9 x0 x1) x1) (d1 x2 x3 x1)) = (op (op (op x1 (d10 x0 x1)) x1) (d1 x2 x3 x1))).trans ((e15650 x1 x2 x3 x0) : (op (op (op x1 (d10 x0 x1)) x1) (d1 x2 x3 x1)) = x0))
  have e15756 : ∀ (x0 x1 x2 : M), (op (op (d9 x0 x1) x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d9 x0 x1) x1) h)) (e27 x2 x1 x0).symm) : (op (op (d9 x0 x1) x1) x2) = (op (op (d9 x0 x1) x1) (d1 (i3 x2 x1 x0) x0 x1))).trans ((e15651 x0 x1 (i3 x2 x1 x0) x0) : (op (op (d9 x0 x1) x1) (d1 (i3 x2 x1 x0) x0 x1)) = x0))
  have e16139 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e10689 (op (d9 x1 x0) x0) x0).symm : x0 = (op (op (d9 x1 x0) x0) (d6 x0 (op (d9 x1 x0) x0)))).trans ((e15756 x1 x0 (d6 x0 (op (d9 x1 x0) x0))) : (op (op (d9 x1 x0) x0) (d6 x0 (op (d9 x1 x0) x0))) = x1))
  intro ua ub
  exact (e16139 ua ua).symm.trans (e16139 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op (op x2 x3) (op x2 x1))))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

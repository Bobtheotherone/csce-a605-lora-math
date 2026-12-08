import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x2 x0) (op x2 x3)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x2 x0) (op x2 x3)) (op x1 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 x3)) (op x0 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 x3)) (op x0 x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op (op x2 x1) x3) (op x0 x0)))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op (op x2 x1) h) (op x0 x0))))) (s2_3 x2 x3 x0 x0).symm) : (op x0 (op (op x1 x0) (op (op (op x2 x1) x3) (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 (op (op x3 x2) (op (op (op x0 x3) (op x0 x0)) (op x2 x2))))) (op x0 x0))))).trans ((s2_3 x0 x1 x2 (op (op x3 x2) (op (op (op x0 x3) (op x0 x0)) (op x2 x2)))) : (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 (op (op x3 x2) (op (op (op x0 x3) (op x0 x0)) (op x2 x2))))) (op x0 x0)))) = x1))
    have s2_10 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s2_8 (op x0 x1) x2 x0 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (op x0 x1) (op (op x2 (op x0 x1)) (op (op (op x0 x2) x0) (op (op x0 x1) (op x0 x1))))) (op x0 x0))))).trans ((s2_8 x0 x1 x0 (op (op x2 (op x0 x1)) (op (op (op x0 x2) x0) (op (op x0 x1) (op x0 x1))))) : (op x0 (op (op x1 x0) (op (op (op x0 x1) (op (op x2 (op x0 x1)) (op (op (op x0 x2) x0) (op (op x0 x1) (op x0 x1))))) (op x0 x0)))) = x1))
    have s2_12 : c900 = c901 := ((((s2_10 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op c900 (op c910 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c900 (op c910 c910))))) s2_4) : (op c910 (op (op c900 c910) (op c900 (op c910 c910)))) = (op c910 (op (op c901 c910) (op c900 (op c910 c910)))))).trans ((s2_10 c910 c901 c900) : (op c910 (op (op c901 c910) (op c900 (op c910 c910)))) = c901))
    exact (s2_12 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 x3)) (op x0 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 x3)) (op x0 x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_16 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op (op x2 x1) x3) (op x0 x0)))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op (op x2 x1) h) (op x0 x0))))) (s4_5 x2 x3 x0 x0).symm) : (op x0 (op (op x1 x0) (op (op (op x2 x1) x3) (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 (op (op x3 x2) (op (op (op x0 x3) (op x0 x0)) (op x2 x2))))) (op x0 x0))))).trans ((s4_5 x0 x1 x2 (op (op x3 x2) (op (op (op x0 x3) (op x0 x0)) (op x2 x2)))) : (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 (op (op x3 x2) (op (op (op x0 x3) (op x0 x0)) (op x2 x2))))) (op x0 x0)))) = x1))
    have s4_22 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s4_16 (op x0 x1) x2 x0 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (op x0 x1) (op (op x2 (op x0 x1)) (op (op (op x0 x2) x0) (op (op x0 x1) (op x0 x1))))) (op x0 x0))))).trans ((s4_16 x0 x1 x0 (op (op x2 (op x0 x1)) (op (op (op x0 x2) x0) (op (op x0 x1) (op x0 x1))))) : (op x0 (op (op x1 x0) (op (op (op x0 x1) (op (op x2 (op x0 x1)) (op (op (op x0 x2) x0) (op (op x0 x1) (op x0 x1))))) (op x0 x0)))) = x1))
    have s4_25 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))).trans ((s4_22 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))) = x1))
    have s4_32 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_25 (op x2 x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))).trans ((s4_25 x0 x2 (op (op x1 (op x2 x0)) x0)) : (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) = x2))
    exact (((s4_32 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_32 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) (op c900 c911)) = (op (op c901 c910) (op c901 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 x3)) (op x0 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 x3)) (op x0 x0)))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_23 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op (op x2 x1) x3) (op x0 x0)))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op (op x2 x1) h) (op x0 x0))))) (s6_10 x2 x3).symm) : (op x0 (op (op x1 x0) (op (op (op x2 x1) x3) (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 (i2 x3 x2))) (op x0 x0))))).trans ((s6_7 x0 x1 x2 (i2 x3 x2)) : (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 (i2 x3 x2))) (op x0 x0)))) = x1))
    have s6_32 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s6_10 (op x0 x1) x2).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (op x0 x1) (i2 x2 (op x0 x1))) (op x0 x0))))).trans ((s6_23 x0 x1 x0 (i2 x2 (op x0 x1))) : (op x0 (op (op x1 x0) (op (op (op x0 x1) (i2 x2 (op x0 x1))) (op x0 x0)))) = x1))
    have s6_39 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s6_8 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))).trans ((s6_32 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))) = x1))
    have s6_47 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_10 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))).trans ((s6_39 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))) = x2))
    exact (((s6_47 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_47 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i3 x3 x1 x2) x1) (op (i3 x3 x1 x2) x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op x0 x2))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op x0 x2))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x0 x2)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op x0 x1) (op x0 x2)) x1 x2) x0 (e6 x1 x2 (op (op x0 x1) (op x0 x2)))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 x3)) (op x0 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 x3)) (op x0 x0)))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e14 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x0 x2)) x1 x2) = x0 := fun x0 x1 x2 => ((e7 x0 x1 x2) : (i3 (op (op x0 x1) (op x0 x2)) x1 x2) = x0)
  have e23 : ∀ (x1 x2 x3 : M), (op (op (i3 x3 x1 x2) x1) (op (i3 x3 x1 x2) x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i3 h x1 x2)) (fun (h : M) => ⟨(op (op h x1) (op h x2)), (e14 h x1 x2)⟩) (op (op (i3 x3 x1 x2) x1) (op (i3 x3 x1 x2) x2)) x3 (e14 (i3 x3 x1 x2) x1 x2)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e24 x0 x1 x2).symm : (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2))
  have e27 : ∀ (x0 x1 x2 : M), (d1 (i3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e24 (i3 x0 x1 x2) x1 x2) : (d1 (i3 x0 x1 x2) x1 x2) = (op (op (i3 x0 x1 x2) x1) (op (i3 x0 x1 x2) x2))).trans ((e23 x1 x2 x0) : (op (op (i3 x0 x1 x2) x1) (op (i3 x0 x1 x2) x2)) = x0))
  have e28 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op (i1 x0 x1) x2)) x1 x2) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h (op (i1 x0 x1) x2)) x1 x2)) (e9 x0 x1).symm) : (i3 (op x0 (op (i1 x0 x1) x2)) x1 x2) = (i3 (op (op (i1 x0 x1) x1) (op (i1 x0 x1) x2)) x1 x2)).trans ((e14 (i1 x0 x1) x1 x2) : (i3 (op (op (i1 x0 x1) x1) (op (i1 x0 x1) x2)) x1 x2) = (i1 x0 x1)))
  have e91 : ∀ (x0 x1 : M), (i3 (op x0 x0) x1 x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op x0 h) x1 x1)) (e9 x0 x1).symm) : (i3 (op x0 x0) x1 x1) = (i3 (op x0 (op (i1 x0 x1) x1)) x1 x1)).trans ((e28 x0 x1 x1) : (i3 (op x0 (op (i1 x0 x1) x1)) x1 x1) = (i1 x0 x1)))
  have e92 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (i1 x0 x1) x1 x1) := fun x0 x1 => (((e27 (op x0 x0) x1 x1).symm : (op x0 x0) = (d1 (i3 (op x0 x0) x1 x1) x1 x1)).trans ((congrArg (fun (h : M) => (d1 h x1 x1)) (e91 x0 x1)) : (d1 (i3 (op x0 x0) x1 x1) x1 x1) = (d1 (i1 x0 x1) x1 x1)))
  obtain ⟨d4, e166⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d1 (i1 x0 x0) x0 x0) := ⟨fun x0 => (d1 (i1 x0 x0) x0 x0), fun x0 => rfl⟩
  have e167 : ∀ (x0 : M), (op x0 x0) = (d4 x0) := fun x0 => (((e92 x0 x0) : (op x0 x0) = (d1 (i1 x0 x0) x0 x0)).trans ((e166 x0).symm : (d1 (i1 x0 x0) x0 x0) = (d4 x0)))
  have e10685 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (d1 x2 x1 x3) (d4 x0)))) = x1 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (d1 x2 x1 x3) h)))) (e167 x0).symm) : (op x0 (op (op x1 x0) (op (d1 x2 x1 x3) (d4 x0)))) = (op x0 (op (op x1 x0) (op (d1 x2 x1 x3) (op x0 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (e25 x2 x1 x3).symm) : (op x0 (op (op x1 x0) (op (d1 x2 x1 x3) (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 x3)) (op x0 x0)))))).trans ((e8 x0 x1 x2 x3) : (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x2 x3)) (op x0 x0)))) = x1))
  obtain ⟨d6, e10687⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (op x0 x1) (op (d1 x0 x0 x0) (d4 x1))) := ⟨fun x0 x1 => (op (op x0 x1) (op (d1 x0 x0 x0) (d4 x1))), fun x0 x1 => rfl⟩
  have e10689 : ∀ (x0 x1 : M), (op x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e10687 x1 x0)) : (op x0 (d6 x1 x0)) = (op x0 (op (op x1 x0) (op (d1 x1 x1 x1) (d4 x0))))).trans ((e10685 x0 x1 x1 x1) : (op x0 (op (op x1 x0) (op (d1 x1 x1 x1) (d4 x0)))) = x1))
  have e10696 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (d4 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (d4 x0))))) (e27 x2 x1 x0).symm) : (op x0 (op (op x1 x0) (op x2 (d4 x0)))) = (op x0 (op (op x1 x0) (op (d1 (i3 x2 x1 x0) x1 x0) (d4 x0))))).trans ((e10685 x0 x1 (i3 x2 x1 x0) x0) : (op x0 (op (op x1 x0) (op (d1 (i3 x2 x1 x0) x1 x0) (d4 x0)))) = x1))
  have e11721 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e9 x2 (d4 x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (d4 x0)) (d4 x0))))).trans ((e10696 x0 x1 (i1 x2 (d4 x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (d4 x0)) (d4 x0)))) = x1))
  have e12330 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e10689 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (d6 x1 (op x2 x0))))).trans ((e11721 x0 x2 (d6 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (d6 x1 (op x2 x0)))) = x2))
  intro ua ub
  exact (e12330 ua ua ua).symm.trans (e12330 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x2 x0) (op x2 x3)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 x2) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 x2) (op x0 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) (op x1 x0))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_8 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 (op x1 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) (op h (op x1 x0)))))) (s2_3 x1 x2 x0).symm) : (op x0 (op x0 (op (op x1 x0) (op x2 (op x1 x0))))) = (op x0 (op x0 (op (op x1 x0) (op (op x1 (op x1 (op (op x2 x1) (op (op x2 x0) (op x2 x1))))) (op x1 x0)))))).trans ((s2_3 x0 x1 (op x1 (op (op x2 x1) (op (op x2 x0) (op x2 x1))))) : (op x0 (op x0 (op (op x1 x0) (op (op x1 (op x1 (op (op x2 x1) (op (op x2 x0) (op x2 x1))))) (op x1 x0))))) = x1))
    have s2_9 : c900 = c901 := (((((s2_8 c910 c900 c900).symm : c900 = (op c910 (op c910 (op (op c900 c910) (op c900 (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op h (op c900 (op c900 c910)))))) s2_4) : (op c910 (op c910 (op (op c900 c910) (op c900 (op c900 c910))))) = (op c910 (op c910 (op (op c901 c910) (op c900 (op c900 c910))))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op (op c901 c910) (op c900 h))))) s2_4) : (op c910 (op c910 (op (op c901 c910) (op c900 (op c900 c910))))) = (op c910 (op c910 (op (op c901 c910) (op c900 (op c901 c910))))))).trans ((s2_8 c910 c901 c900) : (op c910 (op c910 (op (op c901 c910) (op c900 (op c901 c910))))) = c901))
    exact (s2_9 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) (op x1 x0))))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_15 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 (op x1 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) (op h (op x1 x0)))))) (s4_5 x1 x2 x0).symm) : (op x0 (op x0 (op (op x1 x0) (op x2 (op x1 x0))))) = (op x0 (op x0 (op (op x1 x0) (op (op x1 (op x1 (op (op x2 x1) (op (op x2 x0) (op x2 x1))))) (op x1 x0)))))).trans ((s4_5 x0 x1 (op x1 (op (op x2 x1) (op (op x2 x0) (op x2 x1))))) : (op x0 (op x0 (op (op x1 x0) (op (op x1 (op x1 (op (op x2 x1) (op (op x2 x0) (op x2 x1))))) (op x1 x0))))) = x1))
    have s4_17 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) h)))) (s4_6 x2 (op x1 x0)).symm) : (op x0 (op x0 (op (op x1 x0) x2))) = (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op x1 x0)) (op x1 x0)))))).trans ((s4_15 x0 x1 (i1 x2 (op x1 x0))) : (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op x1 x0)) (op x1 x0))))) = x1))
    have s4_25 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (s4_17 (op x2 x0) x1 x0).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))))).trans ((s4_17 x0 x2 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) : (op x0 (op x0 (op (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) x0))))) = x2))
    exact (((s4_25 c900 c900 c900).symm : c900 = (op c900 (op c900 c900))).trans ((s4_25 c900 c900 c901) : (op c900 (op c900 c900)) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c911) (op c900 c910)) = (op (op c901 c911) (op c901 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) (op x1 x0))))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_21 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 (op x1 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) (op h (op x1 x0)))))) (s6_10 x1 x2).symm) : (op x0 (op x0 (op (op x1 x0) (op x2 (op x1 x0))))) = (op x0 (op x0 (op (op x1 x0) (op (op x1 (i2 x2 x1)) (op x1 x0)))))).trans ((s6_7 x0 x1 (i2 x2 x1)) : (op x0 (op x0 (op (op x1 x0) (op (op x1 (i2 x2 x1)) (op x1 x0))))) = x1))
    have s6_28 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) h)))) (s6_8 x2 (op x1 x0)).symm) : (op x0 (op x0 (op (op x1 x0) x2))) = (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op x1 x0)) (op x1 x0)))))).trans ((s6_21 x0 x1 (i1 x2 (op x1 x0))) : (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op x1 x0)) (op x1 x0))))) = x1))
    have s6_37 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (s6_10 (op x2 x0) x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))))).trans ((s6_28 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))) = x2))
    exact (((s6_37 c900 c900 c900).symm : c900 = (op c900 (op c900 c900))).trans ((s6_37 c900 c900 c901) : (op c900 (op c900 c900)) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i3 x3 x1 x2) x2) (op (i3 x3 x1 x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x2) (op x0 x1))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x2) (op x0 x1))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x2) (op x0 x1)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op x0 x2) (op x0 x1)) x1 x2) x0 (e6 x1 x2 (op (op x0 x2) (op x0 x1)))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) (op x1 x0))))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e14 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x0 x2)) x2 x1) = x0 := fun x0 x1 x2 => ((e7 x0 x2 x1) : (i3 (op (op x0 x1) (op x0 x2)) x2 x1) = x0)
  have e23 : ∀ (x1 x2 x3 : M), (op (op (i3 x3 x2 x1) x1) (op (i3 x3 x2 x1) x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i3 h x2 x1)) (fun (h : M) => ⟨(op (op h x1) (op h x2)), (e14 h x1 x2)⟩) (op (op (i3 x3 x2 x1) x1) (op (i3 x3 x2 x1) x2)) x3 (e14 (i3 x3 x2 x1) x1 x2)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e24 x0 x1 x2).symm : (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2))
  have e27 : ∀ (x0 x1 x2 : M), (d1 (i3 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e24 (i3 x0 x1 x2) x2 x1) : (d1 (i3 x0 x1 x2) x2 x1) = (op (op (i3 x0 x1 x2) x2) (op (i3 x0 x1 x2) x1))).trans ((e23 x2 x1 x0) : (op (op (i3 x0 x1 x2) x2) (op (i3 x0 x1 x2) x1)) = x0))
  have e28 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op (i1 x0 x1) x2)) x2 x1) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h (op (i1 x0 x1) x2)) x2 x1)) (e9 x0 x1).symm) : (i3 (op x0 (op (i1 x0 x1) x2)) x2 x1) = (i3 (op (op (i1 x0 x1) x1) (op (i1 x0 x1) x2)) x2 x1)).trans ((e14 (i1 x0 x1) x1 x2) : (i3 (op (op (i1 x0 x1) x1) (op (i1 x0 x1) x2)) x2 x1) = (i1 x0 x1)))
  have e30 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x2)) x2 (i2 x0 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h (op x1 x2)) x2 (i2 x0 x1))) (e11 x1 x0).symm) : (i3 (op x0 (op x1 x2)) x2 (i2 x0 x1)) = (i3 (op (op x1 (i2 x0 x1)) (op x1 x2)) x2 (i2 x0 x1))).trans ((e14 x1 (i2 x0 x1) x2) : (i3 (op (op x1 (i2 x0 x1)) (op x1 x2)) x2 (i2 x0 x1)) = x1))
  have e42 : ∀ (x0 x1 x2 : M), (i3 x0 x1 (i2 (i1 x0 (op x2 x1)) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x1 (i2 (i1 x0 (op x2 x1)) x2))) (e9 x0 (op x2 x1)).symm) : (i3 x0 x1 (i2 (i1 x0 (op x2 x1)) x2)) = (i3 (op (i1 x0 (op x2 x1)) (op x2 x1)) x1 (i2 (i1 x0 (op x2 x1)) x2))).trans ((e30 (i1 x0 (op x2 x1)) x2 x1) : (i3 (op (i1 x0 (op x2 x1)) (op x2 x1)) x1 (i2 (i1 x0 (op x2 x1)) x2)) = x2))
  have e91 : ∀ (x0 x1 : M), (i3 (op x0 x0) x1 x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op x0 h) x1 x1)) (e9 x0 x1).symm) : (i3 (op x0 x0) x1 x1) = (i3 (op x0 (op (i1 x0 x1) x1)) x1 x1)).trans ((e28 x0 x1 x1) : (i3 (op x0 (op (i1 x0 x1) x1)) x1 x1) = (i1 x0 x1)))
  have e92 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (i1 x0 x1) x1 x1) := fun x0 x1 => (((e27 (op x0 x0) x1 x1).symm : (op x0 x0) = (d1 (i3 (op x0 x0) x1 x1) x1 x1)).trans ((congrArg (fun (h : M) => (d1 h x1 x1)) (e91 x0 x1)) : (d1 (i3 (op x0 x0) x1 x1) x1 x1) = (d1 (i1 x0 x1) x1 x1)))
  have e96 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 (i1 (op x0 x1) x2) x2 x2) := fun x0 x1 x2 => (((e25 x0 x1 x1).symm : (d1 x0 x1 x1) = (op (op x0 x1) (op x0 x1))).trans ((e92 (op x0 x1) x2) : (op (op x0 x1) (op x0 x1)) = (d1 (i1 (op x0 x1) x2) x2 x2)))
  have e119 : ∀ (x0 x1 x2 : M), (d1 (i1 (op (i3 x0 x1 x1) x1) x2) x2 x2) = x0 := fun x0 x1 x2 => (((e96 (i3 x0 x1 x1) x1 x2).symm : (d1 (i1 (op (i3 x0 x1 x1) x1) x2) x2 x2) = (d1 (i3 x0 x1 x1) x1 x1)).trans ((e27 x0 x1 x1) : (d1 (i3 x0 x1 x1) x1 x1) = x0))
  have e133 : ∀ (x1 x2 x3 : M), (i1 (op (i3 (d1 x3 x2 x2) x1 x1) x1) x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2 x2)) (fun (h : M) => ⟨(i1 (op (i3 h x1 x1) x1) x2), (e119 h x1 x2)⟩) (i1 (op (i3 (d1 x3 x2 x2) x1 x1) x1) x2) x3 (e119 (d1 x3 x2 x2) x1 x2)
  obtain ⟨d2, e134⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i1 (op (i3 x0 x0 x0) x0) x1) := ⟨fun x0 x1 => (i1 (op (i3 x0 x0 x0) x0) x1), fun x0 x1 => rfl⟩
  have e137 : ∀ (x0 x1 : M), (d2 (d1 x0 x1 x1) x1) = x0 := fun x0 x1 => (((e134 (d1 x0 x1 x1) x1) : (d2 (d1 x0 x1 x1) x1) = (i1 (op (i3 (d1 x0 x1 x1) (d1 x0 x1 x1) (d1 x0 x1 x1)) (d1 x0 x1 x1)) x1)).trans ((e133 (d1 x0 x1 x1) x1 x0) : (i1 (op (i3 (d1 x0 x1 x1) (d1 x0 x1 x1) (d1 x0 x1 x1)) (d1 x0 x1 x1)) x1) = x0))
  have e138 : ∀ (x1 x2 x3 : M), (op (i3 (d1 (i1 x3 x2) x2 x2) x1 x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 (i1 h x2) x2 x2)) (fun (h : M) => ⟨(op (i3 h x1 x1) x1), (e119 h x1 x2)⟩) (op (i3 (d1 (i1 x3 x2) x2 x2) x1 x1) x1) x3 (e119 (d1 (i1 x3 x2) x2 x2) x1 x2)
  obtain ⟨d3, e139⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (i3 x0 x0 x0) x0) := ⟨fun x0 => (op (i3 x0 x0 x0) x0), fun x0 => rfl⟩
  have e141 : ∀ (x0 x1 : M), (d1 (i1 (d3 x0) x1) x1 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (i1 h x1) x1 x1)) (e139 x0)) : (d1 (i1 (d3 x0) x1) x1 x1) = (d1 (i1 (op (i3 x0 x0 x0) x0) x1) x1 x1)).trans ((e119 x0 x0 x1) : (d1 (i1 (op (i3 x0 x0 x0) x0) x1) x1 x1) = x0))
  have e142 : ∀ (x0 x1 : M), (d3 (d1 (i1 x0 x1) x1 x1)) = x0 := fun x0 x1 => (((e139 (d1 (i1 x0 x1) x1 x1)) : (d3 (d1 (i1 x0 x1) x1 x1)) = (op (i3 (d1 (i1 x0 x1) x1 x1) (d1 (i1 x0 x1) x1 x1) (d1 (i1 x0 x1) x1 x1)) (d1 (i1 x0 x1) x1 x1))).trans ((e138 (d1 (i1 x0 x1) x1 x1) x1 x0) : (op (i3 (d1 (i1 x0 x1) x1 x1) (d1 (i1 x0 x1) x1 x1) (d1 (i1 x0 x1) x1 x1)) (d1 (i1 x0 x1) x1 x1)) = x0))
  have e164 : ∀ (x0 x1 : M), (i1 (d3 x0) x1) = (d2 x0 x1) := fun x0 x1 => (((e137 (i1 (d3 x0) x1) x1).symm : (i1 (d3 x0) x1) = (d2 (d1 (i1 (d3 x0) x1) x1 x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e141 x0 x1)) : (d2 (d1 (i1 (d3 x0) x1) x1 x1) x1) = (d2 x0 x1)))
  have e165 : ∀ (x1 x2 : M), (d1 (i1 (d3 x2) x1) x1 x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(d1 (i1 h x1) x1 x1), (e142 h x1)⟩) (d1 (i1 (d3 x2) x1) x1 x1) x2 (e142 (d3 x2) x1)
  obtain ⟨d4, e166⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d1 (i1 x0 x0) x0 x0) := ⟨fun x0 => (d1 (i1 x0 x0) x0 x0), fun x0 => rfl⟩
  have e167 : ∀ (x0 : M), (op x0 x0) = (d4 x0) := fun x0 => (((e92 x0 x0) : (op x0 x0) = (d1 (i1 x0 x0) x0 x0)).trans ((e166 x0).symm : (d1 (i1 x0 x0) x0 x0) = (d4 x0)))
  have e168 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e166 x0)) : (d3 (d4 x0)) = (d3 (d1 (i1 x0 x0) x0 x0))).trans ((e142 x0 x0) : (d3 (d1 (i1 x0 x0) x0 x0)) = x0))
  have e169 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e166 (d3 x0)) : (d4 (d3 x0)) = (d1 (i1 (d3 x0) (d3 x0)) (d3 x0) (d3 x0))).trans ((e165 (d3 x0) x0) : (d1 (i1 (d3 x0) (d3 x0)) (d3 x0) (d3 x0)) = x0))
  have e180 : ∀ (x0 x1 : M), (d1 x0 x1 x1) = (d4 (op x0 x1)) := fun x0 x1 => (((e25 x0 x1 x1).symm : (d1 x0 x1 x1) = (op (op x0 x1) (op x0 x1))).trans ((e167 (op x0 x1)) : (op (op x0 x1) (op x0 x1)) = (d4 (op x0 x1))))
  have e245 : ∀ (x0 x1 x2 : M), (i3 (d3 x0) x1 (i2 (d2 x0 (op x2 x1)) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (d3 x0) x1 (i2 h x2))) (e164 x0 (op x2 x1)).symm) : (i3 (d3 x0) x1 (i2 (d2 x0 (op x2 x1)) x2)) = (i3 (d3 x0) x1 (i2 (i1 (d3 x0) (op x2 x1)) x2))).trans ((e42 (d3 x0) x1 x2) : (i3 (d3 x0) x1 (i2 (i1 (d3 x0) (op x2 x1)) x2)) = x2))
  obtain ⟨d5, e377⟩ : ∃ d5 : M → M → M → M, ∀ (x0 x1 x2 : M), (d5 x0 x1 x2) = (i2 (d2 x1 (op x0 x2)) x0) := ⟨fun x0 x1 x2 => (i2 (d2 x1 (op x0 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e379 : ∀ (x0 x1 x2 : M), (i3 (d3 x0) x1 (d5 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (d3 x0) x1 h)) (e377 x2 x0 x1)) : (i3 (d3 x0) x1 (d5 x2 x0 x1)) = (i3 (d3 x0) x1 (i2 (d2 x0 (op x2 x1)) x2))).trans ((e245 x0 x1 x2) : (i3 (d3 x0) x1 (i2 (d2 x0 (op x2 x1)) x2)) = x2))
  have e389 : ∀ (x0 x1 x2 : M), (d1 x0 (d5 x0 x1 x2) x2) = (d3 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d5 x0 x1 x2) x2)) (e379 x1 x2 x0).symm) : (d1 x0 (d5 x0 x1 x2) x2) = (d1 (i3 (d3 x1) x2 (d5 x0 x1 x2)) (d5 x0 x1 x2) x2)).trans ((e27 (d3 x1) x2 (d5 x0 x1 x2)) : (d1 (i3 (d3 x1) x2 (d5 x0 x1 x2)) (d5 x0 x1 x2) x2) = (d3 x1)))
  have e1515 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (d1 x1 x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) h)))) (e25 x1 x2 x0).symm) : (op x0 (op x0 (op (op x1 x0) (d1 x1 x2 x0)))) = (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) (op x1 x0)))))).trans ((e8 x0 x1 x2) : (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) (op x1 x0))))) = x1))
  have e1516 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op x0 x3) x0) (d1 (op x0 x3) x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op h x0) (d1 h x2 x0))), (e1515 x0 h x2)⟩) (op x0 (op (op (op x0 x3) x0) (d1 (op x0 x3) x2 x0))) x3 (e1515 x0 (op x0 x3) x2)
  obtain ⟨d6, e1517⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op x1 (op (op x0 x1) (d1 x0 x0 x1))) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) (d1 x0 x0 x1))), fun x0 x1 => rfl⟩
  have e1519 : ∀ (x0 x1 : M), (op x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e1517 x1 x0)) : (op x0 (d6 x1 x0)) = (op x0 (op x0 (op (op x1 x0) (d1 x1 x1 x0))))).trans ((e1515 x0 x1 x1) : (op x0 (op x0 (op (op x1 x0) (d1 x1 x1 x0)))) = x1))
  have e1520 : ∀ (x0 x1 : M), (d6 (op x0 x1) x0) = x1 := fun x0 x1 => (((e1517 (op x0 x1) x0) : (d6 (op x0 x1) x0) = (op x0 (op (op (op x0 x1) x0) (d1 (op x0 x1) (op x0 x1) x0)))).trans ((e1516 x0 (op x0 x1) x1) : (op x0 (op (op (op x0 x1) x0) (d1 (op x0 x1) (op x0 x1) x0))) = x1))
  have e1522 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op x0 x3)) x0) (d1 (op x0 (op x0 x3)) x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (op h x0) (d1 h x2 x0)), (e1515 x0 h x2)⟩) (op (op (op x0 (op x0 x3)) x0) (d1 (op x0 (op x0 x3)) x2 x0)) x3 (e1515 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d7, e1523⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (op (op x0 x1) (d1 x0 x0 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (d1 x0 x0 x1)), fun x0 x1 => rfl⟩
  have e1524 : ∀ (x0 x1 : M), (op (op x0 x1) (d1 x0 x0 x1)) = (d7 x0 x1) := fun x0 x1 => ((e1523 x0 x1).symm : (op (op x0 x1) (d1 x0 x0 x1)) = (d7 x0 x1))
  have e1525 : ∀ (x0 x1 : M), (op x0 (op x0 (d7 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e1523 x1 x0)) : (op x0 (op x0 (d7 x1 x0))) = (op x0 (op x0 (op (op x1 x0) (d1 x1 x1 x0))))).trans ((e1515 x0 x1 x1) : (op x0 (op x0 (op (op x1 x0) (d1 x1 x1 x0)))) = x1))
  have e1526 : ∀ (x0 x1 : M), (d7 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e1523 (op x0 (op x0 x1)) x0) : (d7 (op x0 (op x0 x1)) x0) = (op (op (op x0 (op x0 x1)) x0) (d1 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x0))).trans ((e1522 x0 (op x0 (op x0 x1)) x1) : (op (op (op x0 (op x0 x1)) x0) (d1 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x0)) = x1))
  have e1561 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (d3 x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) h)))) (e389 x1 x2 x0).symm) : (op x0 (op x0 (op (op x1 x0) (d3 x2)))) = (op x0 (op x0 (op (op x1 x0) (d1 x1 (d5 x1 x2 x0) x0))))).trans ((e1515 x0 x1 (d5 x1 x2 x0)) : (op x0 (op x0 (op (op x1 x0) (d1 x1 (d5 x1 x2 x0) x0)))) = x1))
  have e1624 : ∀ (x0 x1 : M), (i2 x0 x1) = (d6 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e1519 x1 x0).symm) : (i2 x0 x1) = (i2 (op x1 (d6 x0 x1)) x1)).trans ((e12 x1 (d6 x0 x1)) : (i2 (op x1 (d6 x0 x1)) x1) = (d6 x0 x1)))
  have e1679 : ∀ (x0 : M), (d6 (d4 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d6 h x0)) (e167 x0).symm) : (d6 (d4 x0) x0) = (d6 (op x0 x0) x0)).trans ((e1520 x0 x0) : (d6 (op x0 x0) x0) = x0))
  have e1705 : ∀ (x0 x1 : M), (i3 x0 (d7 x0 x1) (i2 x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (d7 x0 x1) (i2 x1 x1))) (e1525 x1 x0).symm) : (i3 x0 (d7 x0 x1) (i2 x1 x1)) = (i3 (op x1 (op x1 (d7 x0 x1))) (d7 x0 x1) (i2 x1 x1))).trans ((e30 x1 x1 (d7 x0 x1)) : (i3 (op x1 (op x1 (d7 x0 x1))) (d7 x0 x1) (i2 x1 x1)) = x1))
  have e1756 : ∀ (x0 x1 : M), (op x0 (d7 x1 x0)) = (d6 x1 x0) := fun x0 x1 => (((e1520 x0 (op x0 (d7 x1 x0))).symm : (op x0 (d7 x1 x0)) = (d6 (op x0 (op x0 (d7 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d6 h x0)) (e1525 x0 x1)) : (d6 (op x0 (op x0 (d7 x1 x0))) x0) = (d6 x1 x0)))
  have e1781 : ∀ (x0 x1 : M), (d7 (op x0 x1) x0) = (d6 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d7 (op x0 h) x0)) (e1519 x0 x1).symm) : (d7 (op x0 x1) x0) = (d7 (op x0 (op x0 (d6 x1 x0))) x0)).trans ((e1526 x0 (d6 x1 x0)) : (d7 (op x0 (op x0 (d6 x1 x0))) x0) = (d6 x1 x0)))
  have e1870 : ∀ (x0 : M), (op (d4 x0) (d4 (d4 x0))) = (d7 x0 x0) := fun x0 => (((((congrArg (fun (h : M) => (op (d4 x0) (d4 h))) (e167 x0).symm) : (op (d4 x0) (d4 (d4 x0))) = (op (d4 x0) (d4 (op x0 x0)))).trans ((congrArg (fun (h : M) => (op (d4 x0) h)) (e180 x0 x0).symm) : (op (d4 x0) (d4 (op x0 x0))) = (op (d4 x0) (d1 x0 x0 x0)))).trans ((congrArg (fun (h : M) => (op h (d1 x0 x0 x0))) (e167 x0).symm) : (op (d4 x0) (d1 x0 x0 x0)) = (op (op x0 x0) (d1 x0 x0 x0)))).trans ((e1524 x0 x0) : (op (op x0 x0) (d1 x0 x0 x0)) = (d7 x0 x0)))
  have e2095 : ∀ (x0 x1 : M), (i3 x0 (d7 x0 x1) (d6 x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 x0 (d7 x0 x1) h)) (e1624 x1 x1).symm) : (i3 x0 (d7 x0 x1) (d6 x1 x1)) = (i3 x0 (d7 x0 x1) (i2 x1 x1))).trans ((e1705 x0 x1) : (i3 x0 (d7 x0 x1) (i2 x1 x1)) = x1))
  have e2096 : ∀ (x0 x1 : M), (d1 x0 (d6 x0 x0) (d7 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d6 x0 x0) (d7 x1 x0))) (e2095 x1 x0).symm) : (d1 x0 (d6 x0 x0) (d7 x1 x0)) = (d1 (i3 x1 (d7 x1 x0) (d6 x0 x0)) (d6 x0 x0) (d7 x1 x0))).trans ((e27 x1 (d7 x1 x0) (d6 x0 x0)) : (d1 (i3 x1 (d7 x1 x0) (d6 x0 x0)) (d6 x0 x0) (d7 x1 x0)) = x1))
  have e2127 : ∀ (x0 : M), (d7 (d7 x0 x0) (d4 x0)) = (d4 x0) := fun x0 => ((((congrArg (fun (h : M) => (d7 h (d4 x0))) (e1870 x0).symm) : (d7 (d7 x0 x0) (d4 x0)) = (d7 (op (d4 x0) (d4 (d4 x0))) (d4 x0))).trans ((e1781 (d4 x0) (d4 (d4 x0))) : (d7 (op (d4 x0) (d4 (d4 x0))) (d4 x0)) = (d6 (d4 (d4 x0)) (d4 x0)))).trans ((e1679 (d4 x0)) : (d6 (d4 (d4 x0)) (d4 x0)) = (d4 x0)))
  have e2128 : ∀ (x0 : M), (d7 (d7 (d3 x0) (d3 x0)) x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d7 (d7 (d3 x0) (d3 x0)) h)) (e169 x0).symm) : (d7 (d7 (d3 x0) (d3 x0)) x0) = (d7 (d7 (d3 x0) (d3 x0)) (d4 (d3 x0)))).trans ((e2127 (d3 x0)) : (d7 (d7 (d3 x0) (d3 x0)) (d4 (d3 x0))) = (d4 (d3 x0)))).trans ((e169 x0) : (d4 (d3 x0)) = x0))
  have e2137 : ∀ (x0 x2 : M), (d7 (d1 x0 (d6 x0 x0) x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 (d6 x0 x0) h)) (fun (h : M) => ⟨(d7 h x0), (e2096 x0 h)⟩) (d7 (d1 x0 (d6 x0 x0) x2) x0) x2 (e2096 x0 (d1 x0 (d6 x0 x0) x2))
  have e2138 : ∀ (x0 x1 : M), (d7 (d1 x0 (d6 x0 x0) x1) x0) = x1 := fun x0 x1 => ((e2137 x0 x1) : (d7 (d1 x0 (d6 x0 x0) x1) x0) = x1)
  have e2144 : ∀ (x0 x2 : M), (d1 x0 (d6 x0 x0) (d7 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d7 h x0)) (fun (h : M) => ⟨(d1 x0 (d6 x0 x0) h), (e2138 x0 h)⟩) (d1 x0 (d6 x0 x0) (d7 x2 x0)) x2 (e2138 x0 (d7 x2 x0))
  obtain ⟨d8, e2145⟩ : ∃ d8 : M → M → M, ∀ (x0 x1 : M), (d8 x0 x1) = (d1 x1 (d6 x1 x1) x0) := ⟨fun x0 x1 => (d1 x1 (d6 x1 x1) x0), fun x0 x1 => rfl⟩
  have e2147 : ∀ (x0 x1 : M), (d7 (d8 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d7 h x1)) (e2145 x0 x1)) : (d7 (d8 x0 x1) x1) = (d7 (d1 x1 (d6 x1 x1) x0) x1)).trans ((e2138 x1 x0) : (d7 (d1 x1 (d6 x1 x1) x0) x1) = x0))
  have e2148 : ∀ (x0 x1 : M), (d8 (d7 x0 x1) x1) = x0 := fun x0 x1 => (((e2145 (d7 x0 x1) x1) : (d8 (d7 x0 x1) x1) = (d1 x1 (d6 x1 x1) (d7 x0 x1))).trans ((e2144 x1 x0) : (d1 x1 (d6 x1 x1) (d7 x0 x1)) = x0))
  have e2153 : ∀ (x0 x1 : M), (d6 (d8 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e1756 x1 (d8 x0 x1)).symm : (d6 (d8 x0 x1) x1) = (op x1 (d7 (d8 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e2147 x0 x1)) : (op x1 (d7 (d8 x0 x1) x1)) = (op x1 x0)))
  have e2160 : ∀ (x0 : M), (d7 (d3 x0) (d3 x0)) = (d8 x0 x0) := fun x0 => (((e2148 (d7 (d3 x0) (d3 x0)) x0).symm : (d7 (d3 x0) (d3 x0)) = (d8 (d7 (d7 (d3 x0) (d3 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d8 h x0)) (e2128 x0)) : (d8 (d7 (d7 (d3 x0) (d3 x0)) x0) x0) = (d8 x0 x0)))
  have e2219 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d8 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e2153 x1 x0).symm) : (op x0 (op x0 x1)) = (op x0 (d6 (d8 x1 x0) x0))).trans ((e1519 x0 (d8 x1 x0)) : (op x0 (d6 (d8 x1 x0) x0)) = (d8 x1 x0)))
  have e2224 : ∀ (x0 : M), (d8 (d8 x0 x0) (d3 x0)) = (d3 x0) := fun x0 => (((congrArg (fun (h : M) => (d8 h (d3 x0))) (e2160 x0).symm) : (d8 (d8 x0 x0) (d3 x0)) = (d8 (d7 (d3 x0) (d3 x0)) (d3 x0))).trans ((e2148 (d3 x0) (d3 x0)) : (d8 (d7 (d3 x0) (d3 x0)) (d3 x0)) = (d3 x0)))
  have e2865 : ∀ (x0 x1 x2 : M), (d8 (op (op x0 x1) (d3 x2)) x1) = x0 := fun x0 x1 x2 => (((e2219 x1 (op (op x0 x1) (d3 x2))).symm : (d8 (op (op x0 x1) (d3 x2)) x1) = (op x1 (op x1 (op (op x0 x1) (d3 x2))))).trans ((e1561 x1 x0 x2) : (op x1 (op x1 (op (op x0 x1) (d3 x2)))) = x0))
  have e2866 : ∀ (x1 x2 x3 : M), (op (op (d8 x3 x1) x1) (d3 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d8 h x1)) (fun (h : M) => ⟨(op (op h x1) (d3 x2)), (e2865 h x1 x2)⟩) (op (op (d8 x3 x1) x1) (d3 x2)) x3 (e2865 (d8 x3 x1) x1 x2)
  have e2871 : ∀ (x0 x1 x2 : M), (op (op (d8 x0 x1) x1) (d3 x2)) = x0 := fun x0 x1 x2 => ((e2866 x1 x2 x0) : (op (op (d8 x0 x1) x1) (d3 x2)) = x0)
  have e3013 : ∀ (x0 x1 : M), (d8 x0 x0) = (op x0 (d3 x1)) := fun x0 x1 => (((((e2871 (d8 x0 x0) (d3 x0) x1).symm : (d8 x0 x0) = (op (op (d8 (d8 x0 x0) (d3 x0)) (d3 x0)) (d3 x1))).trans ((congrArg (fun (h : M) => (op (op h (d3 x0)) (d3 x1))) (e2224 x0)) : (op (op (d8 (d8 x0 x0) (d3 x0)) (d3 x0)) (d3 x1)) = (op (op (d3 x0) (d3 x0)) (d3 x1)))).trans ((congrArg (fun (h : M) => (op h (d3 x1))) (e167 (d3 x0))) : (op (op (d3 x0) (d3 x0)) (d3 x1)) = (op (d4 (d3 x0)) (d3 x1)))).trans ((congrArg (fun (h : M) => (op h (d3 x1))) (e169 x0)) : (op (d4 (d3 x0)) (d3 x1)) = (op x0 (d3 x1))))
  have e3106 : ∀ (x0 x1 : M), (d3 x0) = (d4 x1) := fun x0 x1 => (((((e1520 x1 (d3 x0)).symm : (d3 x0) = (d6 (op x1 (d3 x0)) x1)).trans ((congrArg (fun (h : M) => (d6 h x1)) (e3013 x1 x0).symm) : (d6 (op x1 (d3 x0)) x1) = (d6 (d8 x1 x1) x1))).trans ((e2153 x1 x1) : (d6 (d8 x1 x1) x1) = (op x1 x1))).trans ((e167 x1) : (op x1 x1) = (d4 x1)))
  have e3133 : ∀ (x0 x1 : M), (d4 x0) = x1 := fun x0 x1 => (((e3106 (d4 x1) x0).symm : (d4 x0) = (d3 (d4 x1))).trans ((e168 x1) : (d3 (d4 x1)) = x1))
  intro ua ub
  exact (e3133 ua ua).symm.trans (e3133 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 x2) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

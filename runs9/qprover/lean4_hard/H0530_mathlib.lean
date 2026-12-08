import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op (op x0 x2) (op x0 x1)) (op x1 x1)) (op x0 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op (op x0 x2) (op x0 x1)) (op x1 x1)) (op x0 x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x1 x2) (op x1 x0)) (op x0 x0)) (op x1 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op (op x1 x2) (op x1 x0)) (op x0 x0)) (op x1 x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 (op x2 x0)) (op x0 x0)) (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op h (op x2 x0)) (op x0 x0)) (op x2 x0)))) (s2_3 x2 x1 x0).symm) : (op x0 (op (op (op x1 (op x2 x0)) (op x0 x0)) (op x2 x0))) = (op x0 (op (op (op (op x2 (op (op (op (op x1 x0) (op x1 x2)) (op x2 x2)) (op x1 x2))) (op x2 x0)) (op x0 x0)) (op x2 x0)))).trans ((s2_3 x0 x2 (op (op (op (op x1 x0) (op x1 x2)) (op x2 x2)) (op x1 x2))) : (op x0 (op (op (op (op x2 (op (op (op (op x1 x0) (op x1 x2)) (op x2 x2)) (op x1 x2))) (op x2 x0)) (op x0 x0)) (op x2 x0))) = x2))
    have s2_8 : c900 = c901 := (((((s2_7 c910 c900 c900).symm : c900 = (op c910 (op (op (op c900 (op c900 c910)) (op c910 c910)) (op c900 c910)))).trans ((congrArg (fun (h : M) => (op c910 (op (op (op c900 h) (op c910 c910)) (op c900 c910)))) s2_4) : (op c910 (op (op (op c900 (op c900 c910)) (op c910 c910)) (op c900 c910))) = (op c910 (op (op (op c900 (op c901 c910)) (op c910 c910)) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op (op c900 (op c901 c910)) (op c910 c910)) h))) s2_4) : (op c910 (op (op (op c900 (op c901 c910)) (op c910 c910)) (op c900 c910))) = (op c910 (op (op (op c900 (op c901 c910)) (op c910 c910)) (op c901 c910))))).trans ((s2_7 c910 c900 c901) : (op c910 (op (op (op c900 (op c901 c910)) (op c910 c910)) (op c901 c910))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x1 x2) (op x1 x0)) (op x0 x0)) (op x1 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op (op x1 x2) (op x1 x0)) (op x0 x0)) (op x1 x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_14 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 (op x2 x0)) (op x0 x0)) (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op h (op x2 x0)) (op x0 x0)) (op x2 x0)))) (s4_5 x2 x1 x0).symm) : (op x0 (op (op (op x1 (op x2 x0)) (op x0 x0)) (op x2 x0))) = (op x0 (op (op (op (op x2 (op (op (op (op x1 x0) (op x1 x2)) (op x2 x2)) (op x1 x2))) (op x2 x0)) (op x0 x0)) (op x2 x0)))).trans ((s4_5 x0 x2 (op (op (op (op x1 x0) (op x1 x2)) (op x2 x2)) (op x1 x2))) : (op x0 (op (op (op (op x2 (op (op (op (op x1 x0) (op x1 x2)) (op x2 x2)) (op x1 x2))) (op x2 x0)) (op x0 x0)) (op x2 x0))) = x2))
    have s4_15 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x0)) (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op h (op x0 x0)) (op x2 x0)))) (s4_6 x1 (op x2 x0)).symm) : (op x0 (op (op x1 (op x0 x0)) (op x2 x0))) = (op x0 (op (op (op (i1 x1 (op x2 x0)) (op x2 x0)) (op x0 x0)) (op x2 x0)))).trans ((s4_14 x0 (i1 x1 (op x2 x0)) x2) : (op x0 (op (op (op (i1 x1 (op x2 x0)) (op x2 x0)) (op x0 x0)) (op x2 x0))) = x2))
    have s4_20 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s4_6 x1 (op x0 x0)).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 (op x0 x0)) (op x0 x0)) (op x2 x0)))).trans ((s4_15 x0 (i1 x1 (op x0 x0)) x2) : (op x0 (op (op (i1 x1 (op x0 x0)) (op x0 x0)) (op x2 x0))) = x2))
    have s4_25 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_6 x1 (op x2 x0)).symm) : (op x0 x1) = (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0)))).trans ((s4_20 x0 (i1 x1 (op x2 x0)) x2) : (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0))) = x2))
    exact (((s4_25 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_25 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c911) (op c900 c910)) = (op (op c901 c911) (op c901 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x1 x2) (op x1 x0)) (op x0 x0)) (op x1 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op (op x1 x2) (op x1 x0)) (op x0 x0)) (op x1 x0))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_20 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 (op x2 x0)) (op x0 x0)) (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op h (op x2 x0)) (op x0 x0)) (op x2 x0)))) (s6_10 x2 x1).symm) : (op x0 (op (op (op x1 (op x2 x0)) (op x0 x0)) (op x2 x0))) = (op x0 (op (op (op (op x2 (i2 x1 x2)) (op x2 x0)) (op x0 x0)) (op x2 x0)))).trans ((s6_7 x0 x2 (i2 x1 x2)) : (op x0 (op (op (op (op x2 (i2 x1 x2)) (op x2 x0)) (op x0 x0)) (op x2 x0))) = x2))
    have s6_26 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x0)) (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op h (op x0 x0)) (op x2 x0)))) (s6_8 x1 (op x2 x0)).symm) : (op x0 (op (op x1 (op x0 x0)) (op x2 x0))) = (op x0 (op (op (op (i1 x1 (op x2 x0)) (op x2 x0)) (op x0 x0)) (op x2 x0)))).trans ((s6_20 x0 (i1 x1 (op x2 x0)) x2) : (op x0 (op (op (op (i1 x1 (op x2 x0)) (op x2 x0)) (op x0 x0)) (op x2 x0))) = x2))
    have s6_33 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s6_8 x1 (op x0 x0)).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 (op x0 x0)) (op x0 x0)) (op x2 x0)))).trans ((s6_26 x0 (i1 x1 (op x0 x0)) x2) : (op x0 (op (op (i1 x1 (op x0 x0)) (op x0 x0)) (op x2 x0))) = x2))
    have s6_40 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_8 x1 (op x2 x0)).symm) : (op x0 x1) = (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0)))).trans ((s6_33 x0 (i1 x1 (op x2 x0)) x2) : (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0))) = x2))
    exact (((s6_40 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_40 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i3 x3 x1 x2) x2) (op (i3 x3 x1 x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x2) (op x0 x1))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x2) (op x0 x1))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x2) (op x0 x1)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op x0 x2) (op x0 x1)) x1 x2) x0 (e6 x1 x2 (op (op x0 x2) (op x0 x1)))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x1 x2) (op x1 x0)) (op x0 x0)) (op x1 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op (op x1 x2) (op x1 x0)) (op x0 x0)) (op x1 x0))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e14 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x0 x2)) x2 x1) = x0 := fun x0 x1 x2 => ((e7 x0 x2 x1) : (i3 (op (op x0 x1) (op x0 x2)) x2 x1) = x0)
  have e23 : ∀ (x1 x2 x3 : M), (op (op (i3 x3 x2 x1) x1) (op (i3 x3 x2 x1) x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i3 h x2 x1)) (fun (h : M) => ⟨(op (op h x1) (op h x2)), (e14 h x1 x2)⟩) (op (op (i3 x3 x2 x1) x1) (op (i3 x3 x2 x1) x2)) x3 (e14 (i3 x3 x2 x1) x1 x2)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e24 x0 x1 x2).symm : (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2))
  have e26 : ∀ (x0 x1 x2 : M), (i3 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x2 x1)) (e24 x0 x1 x2)) : (i3 (d1 x0 x1 x2) x2 x1) = (i3 (op (op x0 x1) (op x0 x2)) x2 x1)).trans ((e14 x0 x1 x2) : (i3 (op (op x0 x1) (op x0 x2)) x2 x1) = x0))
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
  obtain ⟨d4, e166⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d1 (i1 x0 x0) x0 x0) := ⟨fun x0 => (d1 (i1 x0 x0) x0 x0), fun x0 => rfl⟩
  have e167 : ∀ (x0 : M), (op x0 x0) = (d4 x0) := fun x0 => (((e92 x0 x0) : (op x0 x0) = (d1 (i1 x0 x0) x0 x0)).trans ((e166 x0).symm : (d1 (i1 x0 x0) x0 x0) = (d4 x0)))
  have e168 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e166 x0)) : (d3 (d4 x0)) = (d3 (d1 (i1 x0 x0) x0 x0))).trans ((e142 x0 x0) : (d3 (d1 (i1 x0 x0) x0 x0)) = x0))
  have e245 : ∀ (x0 x1 x2 : M), (i3 (d3 x0) x1 (i2 (d2 x0 (op x2 x1)) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (d3 x0) x1 (i2 h x2))) (e164 x0 (op x2 x1)).symm) : (i3 (d3 x0) x1 (i2 (d2 x0 (op x2 x1)) x2)) = (i3 (d3 x0) x1 (i2 (i1 (d3 x0) (op x2 x1)) x2))).trans ((e42 (d3 x0) x1 x2) : (i3 (d3 x0) x1 (i2 (i1 (d3 x0) (op x2 x1)) x2)) = x2))
  have e376 : ∀ (x0 x1 x3 : M), (i2 (d2 x0 (op (i3 (d3 x0) x1 x3) x1)) (i3 (d3 x0) x1 x3)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i3 (d3 x0) x1 h)) (fun (h : M) => ⟨(i2 (d2 x0 (op h x1)) h), (e245 x0 x1 h)⟩) (i2 (d2 x0 (op (i3 (d3 x0) x1 x3) x1)) (i3 (d3 x0) x1 x3)) x3 (e245 x0 x1 (i3 (d3 x0) x1 x3))
  obtain ⟨d5, e377⟩ : ∃ d5 : M → M → M → M, ∀ (x0 x1 x2 : M), (d5 x0 x1 x2) = (i2 (d2 x1 (op x0 x2)) x0) := ⟨fun x0 x1 x2 => (i2 (d2 x1 (op x0 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e379 : ∀ (x0 x1 x2 : M), (i3 (d3 x0) x1 (d5 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (d3 x0) x1 h)) (e377 x2 x0 x1)) : (i3 (d3 x0) x1 (d5 x2 x0 x1)) = (i3 (d3 x0) x1 (i2 (d2 x0 (op x2 x1)) x2))).trans ((e245 x0 x1 x2) : (i3 (d3 x0) x1 (i2 (d2 x0 (op x2 x1)) x2)) = x2))
  have e380 : ∀ (x0 x1 x2 : M), (d5 (i3 (d3 x0) x1 x2) x0 x1) = x2 := fun x0 x1 x2 => (((e377 (i3 (d3 x0) x1 x2) x0 x1) : (d5 (i3 (d3 x0) x1 x2) x0 x1) = (i2 (d2 x0 (op (i3 (d3 x0) x1 x2) x1)) (i3 (d3 x0) x1 x2))).trans ((e376 x0 x1 x2) : (i2 (d2 x0 (op (i3 (d3 x0) x1 x2) x1)) (i3 (d3 x0) x1 x2)) = x2))
  have e389 : ∀ (x0 x1 x2 : M), (d1 x0 (d5 x0 x1 x2) x2) = (d3 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d5 x0 x1 x2) x2)) (e379 x1 x2 x0).symm) : (d1 x0 (d5 x0 x1 x2) x2) = (d1 (i3 (d3 x1) x2 (d5 x0 x1 x2)) (d5 x0 x1 x2) x2)).trans ((e27 (d3 x1) x2 (d5 x0 x1 x2)) : (d1 (i3 (d3 x1) x2 (d5 x0 x1 x2)) (d5 x0 x1 x2) x2) = (d3 x1)))
  have e396 : ∀ (x0 x1 x2 : M), (d5 (i3 x0 x1 x2) (d4 x0) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 (i3 h x1 x2) (d4 x0) x1)) (e168 x0).symm) : (d5 (i3 x0 x1 x2) (d4 x0) x1) = (d5 (i3 (d3 (d4 x0)) x1 x2) (d4 x0) x1)).trans ((e380 (d4 x0) x1 x2) : (d5 (i3 (d3 (d4 x0)) x1 x2) (d4 x0) x1) = x2))
  have e440 : ∀ (x0 x1 x2 : M), (d5 x0 (d4 (d1 x0 x1 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h (d4 (d1 x0 x1 x2)) x2)) (e26 x0 x1 x2).symm) : (d5 x0 (d4 (d1 x0 x1 x2)) x2) = (d5 (i3 (d1 x0 x1 x2) x2 x1) (d4 (d1 x0 x1 x2)) x2)).trans ((e396 (d1 x0 x1 x2) x2 x1) : (d5 (i3 (d1 x0 x1 x2) x2 x1) (d4 (d1 x0 x1 x2)) x2) = x1))
  have e441 : ∀ (x0 x1 x2 : M), (d5 x0 (d4 (op x1 (op x0 x2))) x2) = (i2 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h (d4 (op x1 (op x0 x2))) x2)) (e30 x1 x0 x2).symm) : (d5 x0 (d4 (op x1 (op x0 x2))) x2) = (d5 (i3 (op x1 (op x0 x2)) x2 (i2 x1 x0)) (d4 (op x1 (op x0 x2))) x2)).trans ((e396 (op x1 (op x0 x2)) x2 (i2 x1 x0)) : (d5 (i3 (op x1 (op x0 x2)) x2 (i2 x1 x0)) (d4 (op x1 (op x0 x2))) x2) = (i2 x1 x0)))
  have e10685 : ∀ (x0 x1 x2 : M), (op x0 (op (op (d1 x1 x2 x0) (d4 x0)) (op x1 x0))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op (op (d1 x1 x2 x0) h) (op x1 x0)))) (e167 x0).symm) : (op x0 (op (op (d1 x1 x2 x0) (d4 x0)) (op x1 x0))) = (op x0 (op (op (d1 x1 x2 x0) (op x0 x0)) (op x1 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op (op h (op x0 x0)) (op x1 x0)))) (e25 x1 x2 x0).symm) : (op x0 (op (op (d1 x1 x2 x0) (op x0 x0)) (op x1 x0))) = (op x0 (op (op (op (op x1 x2) (op x1 x0)) (op x0 x0)) (op x1 x0))))).trans ((e8 x0 x1 x2) : (op x0 (op (op (op (op x1 x2) (op x1 x0)) (op x0 x0)) (op x1 x0))) = x1))
  obtain ⟨d6, e10687⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (op (d1 x0 x0 x1) (d4 x1)) (op x0 x1)) := ⟨fun x0 x1 => (op (op (d1 x0 x0 x1) (d4 x1)) (op x0 x1)), fun x0 x1 => rfl⟩
  have e10689 : ∀ (x0 x1 : M), (op x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e10687 x1 x0)) : (op x0 (d6 x1 x0)) = (op x0 (op (op (d1 x1 x1 x0) (d4 x0)) (op x1 x0)))).trans ((e10685 x0 x1 x1) : (op x0 (op (op (d1 x1 x1 x0) (d4 x0)) (op x1 x0))) = x1))
  have e10726 : ∀ (x0 x1 x2 : M), (op x0 (op (op (d3 x1) (d4 x0)) (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op h (d4 x0)) (op x2 x0)))) (e389 x2 x1 x0).symm) : (op x0 (op (op (d3 x1) (d4 x0)) (op x2 x0))) = (op x0 (op (op (d1 x2 (d5 x2 x1 x0) x0) (d4 x0)) (op x2 x0)))).trans ((e10685 x0 x2 (d5 x2 x1 x0)) : (op x0 (op (op (d1 x2 (d5 x2 x1 x0) x0) (d4 x0)) (op x2 x0))) = x2))
  have e10957 : ∀ (x0 x1 : M), (i1 x0 (d6 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d6 x0 x1))) (e10689 x1 x0).symm) : (i1 x0 (d6 x0 x1)) = (i1 (op x1 (d6 x0 x1)) (d6 x0 x1))).trans ((e10 x1 (d6 x0 x1)) : (i1 (op x1 (d6 x0 x1)) (d6 x0 x1)) = x1))
  have e10958 : ∀ (x0 x1 : M), (i2 x0 x1) = (d6 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e10689 x1 x0).symm) : (i2 x0 x1) = (i2 (op x1 (d6 x0 x1)) x1)).trans ((e12 x1 (d6 x0 x1)) : (i2 (op x1 (d6 x0 x1)) x1) = (d6 x0 x1)))
  have e12108 : ∀ (x0 x1 : M), (op x0 (d1 (d3 x1) (d4 x0) x0)) = (d3 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e25 (d3 x1) (d4 x0) x0).symm) : (op x0 (d1 (d3 x1) (d4 x0) x0)) = (op x0 (op (op (d3 x1) (d4 x0)) (op (d3 x1) x0)))).trans ((e10726 x0 x1 (d3 x1)) : (op x0 (op (op (d3 x1) (d4 x0)) (op (d3 x1) x0))) = (d3 x1)))
  have e12379 : ∀ (x0 x1 : M), (op x0 (d1 x1 (d4 x0) x0)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (d1 h (d4 x0) x0))) (e168 x1).symm) : (op x0 (d1 x1 (d4 x0) x0)) = (op x0 (d1 (d3 (d4 x1)) (d4 x0) x0))).trans ((e12108 x0 (d4 x1)) : (op x0 (d1 (d3 (d4 x1)) (d4 x0) x0)) = (d3 (d4 x1)))).trans ((e168 x1) : (d3 (d4 x1)) = x1))
  have e12502 : ∀ (x0 x2 : M), (d1 (op x0 x2) (d4 x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 h (d4 x0) x0), (e12379 x0 h)⟩) (d1 (op x0 x2) (d4 x0) x0) x2 (e12379 x0 (op x0 x2))
  have e12503 : ∀ (x0 x1 : M), (d1 (op x0 x1) (d4 x0) x0) = x1 := fun x0 x1 => ((e12502 x0 x1) : (d1 (op x0 x1) (d4 x0) x0) = x1)
  have e12652 : ∀ (x0 x1 : M), (d5 (op x0 x1) (d4 x1) x0) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 (op x0 x1) (d4 h) x0)) (e12503 x0 x1).symm) : (d5 (op x0 x1) (d4 x1) x0) = (d5 (op x0 x1) (d4 (d1 (op x0 x1) (d4 x0) x0)) x0)).trans ((e440 (op x0 x1) (d4 x0) x0) : (d5 (op x0 x1) (d4 (d1 (op x0 x1) (d4 x0) x0)) x0) = (d4 x0)))
  have e13156 : ∀ (x0 x1 x2 : M), (d6 (op (d3 x0) (d4 x1)) x2) = (d4 x1) := fun x0 x1 x2 => (((((e10958 (op (d3 x0) (d4 x1)) x2).symm : (d6 (op (d3 x0) (d4 x1)) x2) = (i2 (op (d3 x0) (d4 x1)) x2)).trans ((e441 x2 (op (d3 x0) (d4 x1)) x1).symm : (i2 (op (d3 x0) (d4 x1)) x2) = (d5 x2 (d4 (op (op (d3 x0) (d4 x1)) (op x2 x1))) x1))).trans ((congrArg (fun (h : M) => (d5 h (d4 (op (op (d3 x0) (d4 x1)) (op x2 x1))) x1)) (e10726 x1 x0 x2).symm) : (d5 x2 (d4 (op (op (d3 x0) (d4 x1)) (op x2 x1))) x1) = (d5 (op x1 (op (op (d3 x0) (d4 x1)) (op x2 x1))) (d4 (op (op (d3 x0) (d4 x1)) (op x2 x1))) x1))).trans ((e12652 x1 (op (op (d3 x0) (d4 x1)) (op x2 x1))) : (d5 (op x1 (op (op (d3 x0) (d4 x1)) (op x2 x1))) (d4 (op (op (d3 x0) (d4 x1)) (op x2 x1))) x1) = (d4 x1)))
  have e13383 : ∀ (x0 x1 : M), (d3 x0) = x1 := fun x0 x1 => ((((e10 (d3 x0) (d4 x0)).symm : (d3 x0) = (i1 (op (d3 x0) (d4 x0)) (d4 x0))).trans ((congrArg (fun (h : M) => (i1 (op (d3 x0) (d4 x0)) h)) (e13156 x0 x0 x1).symm) : (i1 (op (d3 x0) (d4 x0)) (d4 x0)) = (i1 (op (d3 x0) (d4 x0)) (d6 (op (d3 x0) (d4 x0)) x1)))).trans ((e10957 (op (d3 x0) (d4 x0)) x1) : (i1 (op (d3 x0) (d4 x0)) (d6 (op (d3 x0) (d4 x0)) x1)) = x1))
  intro ua ub
  exact (e13383 ua ua).symm.trans (e13383 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x0) (op (op x1 x1) (op (op x1 x0) (op x2 x0)))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x0) (op (op x1 x1) (op (op x1 x0) (op x2 x0)))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

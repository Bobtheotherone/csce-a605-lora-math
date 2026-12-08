import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op (op (op x0 x2) (op x0 x1)) x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op (op (op x0 x2) (op x0 x1)) x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op (op x1 x2) (op x1 x0)) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op (op (op x1 x2) (op x1 x0)) x0) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op x2 (op x1 x0)) x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op (op h (op x1 x0)) x0) x0)))) (s2_3 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op (op x2 (op x1 x0)) x0) x0))) = (op x0 (op (op x1 x0) (op (op (op (op x1 (op (op x2 x1) (op (op (op (op x2 x0) (op x2 x1)) x1) x1))) (op x1 x0)) x0) x0)))).trans ((s2_3 x0 x1 (op (op x2 x1) (op (op (op (op x2 x0) (op x2 x1)) x1) x1))) : (op x0 (op (op x1 x0) (op (op (op (op x1 (op (op x2 x1) (op (op (op (op x2 x0) (op x2 x1)) x1) x1))) (op x1 x0)) x0) x0))) = x1))
    have s2_8 : c900 = c901 := (((((s2_7 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op (op (op c900 (op c900 c910)) c910) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op (op c900 (op c900 c910)) c910) c910)))) s2_4) : (op c910 (op (op c900 c910) (op (op (op c900 (op c900 c910)) c910) c910))) = (op c910 (op (op c901 c910) (op (op (op c900 (op c900 c910)) c910) c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c901 c910) (op (op (op c900 h) c910) c910)))) s2_4) : (op c910 (op (op c901 c910) (op (op (op c900 (op c900 c910)) c910) c910))) = (op c910 (op (op c901 c910) (op (op (op c900 (op c901 c910)) c910) c910))))).trans ((s2_7 c910 c901 c900) : (op c910 (op (op c901 c910) (op (op (op c900 (op c901 c910)) c910) c910))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op (op x1 x2) (op x1 x0)) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op (op (op x1 x2) (op x1 x0)) x0) x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op x2 (op x1 x0)) x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op (op h (op x1 x0)) x0) x0)))) (s4_5 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op (op x2 (op x1 x0)) x0) x0))) = (op x0 (op (op x1 x0) (op (op (op (op x1 (op (op x2 x1) (op (op (op (op x2 x0) (op x2 x1)) x1) x1))) (op x1 x0)) x0) x0)))).trans ((s4_5 x0 x1 (op (op x2 x1) (op (op (op (op x2 x0) (op x2 x1)) x1) x1))) : (op x0 (op (op x1 x0) (op (op (op (op x1 (op (op x2 x1) (op (op (op (op x2 x0) (op x2 x1)) x1) x1))) (op x1 x0)) x0) x0))) = x1))
    have s4_16 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x0) x0)))) (s4_6 x2 (op x1 x0)).symm) : (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op x1 x0) (op (op (op (i1 x2 (op x1 x0)) (op x1 x0)) x0) x0)))).trans ((s4_14 x0 x1 (i1 x2 (op x1 x0))) : (op x0 (op (op x1 x0) (op (op (op (i1 x2 (op x1 x0)) (op x1 x0)) x0) x0))) = x1))
    have s4_20 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 x0))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0)))).trans ((s4_16 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0))) = x1))
    have s4_27 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))).trans ((s4_20 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))) = x1))
    have s4_36 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_27 (op x2 x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))).trans ((s4_27 x0 x2 (op (op x1 (op x2 x0)) x0)) : (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) = x2))
    exact (((s4_36 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_36 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c911) (op c900 c910)) = (op (op c901 c911) (op c901 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op (op x1 x2) (op x1 x0)) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op (op (op x1 x2) (op x1 x0)) x0) x0))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_21 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op x2 (op x1 x0)) x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op (op h (op x1 x0)) x0) x0)))) (s6_10 x1 x2).symm) : (op x0 (op (op x1 x0) (op (op (op x2 (op x1 x0)) x0) x0))) = (op x0 (op (op x1 x0) (op (op (op (op x1 (i2 x2 x1)) (op x1 x0)) x0) x0)))).trans ((s6_7 x0 x1 (i2 x2 x1)) : (op x0 (op (op x1 x0) (op (op (op (op x1 (i2 x2 x1)) (op x1 x0)) x0) x0))) = x1))
    have s6_27 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x0) x0)))) (s6_8 x2 (op x1 x0)).symm) : (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op x1 x0) (op (op (op (i1 x2 (op x1 x0)) (op x1 x0)) x0) x0)))).trans ((s6_21 x0 x1 (i1 x2 (op x1 x0))) : (op x0 (op (op x1 x0) (op (op (op (i1 x2 (op x1 x0)) (op x1 x0)) x0) x0))) = x1))
    have s6_33 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 x0))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0)))).trans ((s6_27 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0))) = x1))
    have s6_43 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))).trans ((s6_33 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))) = x1))
    have s6_54 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_10 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))).trans ((s6_43 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))) = x2))
    exact (((s6_54 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_54 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i3 x3 x1 x2) x2) (op (i3 x3 x1 x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x2) (op x0 x1))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x2) (op x0 x1))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x2) (op x0 x1)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op x0 x2) (op x0 x1)) x1 x2) x0 (e6 x1 x2 (op (op x0 x2) (op x0 x1)))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op (op x1 x2) (op x1 x0)) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op (op (op x1 x2) (op x1 x0)) x0) x0))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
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
  have e136 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1 x1)) (e134 x0 x1)) : (d1 (d2 x0 x1) x1 x1) = (d1 (i1 (op (i3 x0 x0 x0) x0) x1) x1 x1)).trans ((e119 x0 x0 x1) : (d1 (i1 (op (i3 x0 x0 x0) x0) x1) x1 x1) = x0))
  have e137 : ∀ (x0 x1 : M), (d2 (d1 x0 x1 x1) x1) = x0 := fun x0 x1 => (((e134 (d1 x0 x1 x1) x1) : (d2 (d1 x0 x1 x1) x1) = (i1 (op (i3 (d1 x0 x1 x1) (d1 x0 x1 x1) (d1 x0 x1 x1)) (d1 x0 x1 x1)) x1)).trans ((e133 (d1 x0 x1 x1) x1 x0) : (i1 (op (i3 (d1 x0 x1 x1) (d1 x0 x1 x1) (d1 x0 x1 x1)) (d1 x0 x1 x1)) x1) = x0))
  have e138 : ∀ (x1 x2 x3 : M), (op (i3 (d1 (i1 x3 x2) x2 x2) x1 x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 (i1 h x2) x2 x2)) (fun (h : M) => ⟨(op (i3 h x1 x1) x1), (e119 h x1 x2)⟩) (op (i3 (d1 (i1 x3 x2) x2 x2) x1 x1) x1) x3 (e119 (d1 (i1 x3 x2) x2 x2) x1 x2)
  obtain ⟨d3, e139⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (i3 x0 x0 x0) x0) := ⟨fun x0 => (op (i3 x0 x0 x0) x0), fun x0 => rfl⟩
  have e141 : ∀ (x0 x1 : M), (d1 (i1 (d3 x0) x1) x1 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (i1 h x1) x1 x1)) (e139 x0)) : (d1 (i1 (d3 x0) x1) x1 x1) = (d1 (i1 (op (i3 x0 x0 x0) x0) x1) x1 x1)).trans ((e119 x0 x0 x1) : (d1 (i1 (op (i3 x0 x0 x0) x0) x1) x1 x1) = x0))
  have e142 : ∀ (x0 x1 : M), (d3 (d1 (i1 x0 x1) x1 x1)) = x0 := fun x0 x1 => (((e139 (d1 (i1 x0 x1) x1 x1)) : (d3 (d1 (i1 x0 x1) x1 x1)) = (op (i3 (d1 (i1 x0 x1) x1 x1) (d1 (i1 x0 x1) x1 x1) (d1 (i1 x0 x1) x1 x1)) (d1 (i1 x0 x1) x1 x1))).trans ((e138 (d1 (i1 x0 x1) x1 x1) x1 x0) : (op (i3 (d1 (i1 x0 x1) x1 x1) (d1 (i1 x0 x1) x1 x1) (d1 (i1 x0 x1) x1 x1)) (d1 (i1 x0 x1) x1 x1)) = x0))
  have e145 : ∀ (x0 x1 : M), (i3 x0 x1 x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h x1 x1)) (e136 x0 x1).symm) : (i3 x0 x1 x1) = (i3 (d1 (d2 x0 x1) x1 x1) x1 x1)).trans ((e26 (d2 x0 x1) x1 x1) : (i3 (d1 (d2 x0 x1) x1 x1) x1 x1) = (d2 x0 x1)))
  have e164 : ∀ (x0 x1 : M), (i1 (d3 x0) x1) = (d2 x0 x1) := fun x0 x1 => (((e137 (i1 (d3 x0) x1) x1).symm : (i1 (d3 x0) x1) = (d2 (d1 (i1 (d3 x0) x1) x1 x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e141 x0 x1)) : (d2 (d1 (i1 (d3 x0) x1) x1 x1) x1) = (d2 x0 x1)))
  have e165 : ∀ (x1 x2 : M), (d1 (i1 (d3 x2) x1) x1 x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(d1 (i1 h x1) x1 x1), (e142 h x1)⟩) (d1 (i1 (d3 x2) x1) x1 x1) x2 (e142 (d3 x2) x1)
  obtain ⟨d4, e166⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d1 (i1 x0 x0) x0 x0) := ⟨fun x0 => (d1 (i1 x0 x0) x0 x0), fun x0 => rfl⟩
  have e167 : ∀ (x0 : M), (op x0 x0) = (d4 x0) := fun x0 => (((e92 x0 x0) : (op x0 x0) = (d1 (i1 x0 x0) x0 x0)).trans ((e166 x0).symm : (d1 (i1 x0 x0) x0 x0) = (d4 x0)))
  have e168 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e166 x0)) : (d3 (d4 x0)) = (d3 (d1 (i1 x0 x0) x0 x0))).trans ((e142 x0 x0) : (d3 (d1 (i1 x0 x0) x0 x0)) = x0))
  have e169 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e166 (d3 x0)) : (d4 (d3 x0)) = (d1 (i1 (d3 x0) (d3 x0)) (d3 x0) (d3 x0))).trans ((e165 (d3 x0) x0) : (d1 (i1 (d3 x0) (d3 x0)) (d3 x0) (d3 x0)) = x0))
  have e180 : ∀ (x0 x1 : M), (d1 x0 x1 x1) = (d4 (op x0 x1)) := fun x0 x1 => (((e25 x0 x1 x1).symm : (d1 x0 x1 x1) = (op (op x0 x1) (op x0 x1))).trans ((e167 (op x0 x1)) : (op (op x0 x1) (op x0 x1)) = (d4 (op x0 x1))))
  have e241 : ∀ (x0 x1 : M), (d2 (d4 x0) x1) = (i1 x0 x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (d2 h x1)) (e167 x0).symm) : (d2 (d4 x0) x1) = (d2 (op x0 x0) x1)).trans ((congrArg (fun (h : M) => (d2 (op x0 h) x1)) (e9 x0 x1).symm) : (d2 (op x0 x0) x1) = (d2 (op x0 (op (i1 x0 x1) x1)) x1))).trans ((e145 (op x0 (op (i1 x0 x1) x1)) x1).symm : (d2 (op x0 (op (i1 x0 x1) x1)) x1) = (i3 (op x0 (op (i1 x0 x1) x1)) x1 x1))).trans ((e28 x0 x1 x1) : (i3 (op x0 (op (i1 x0 x1) x1)) x1 x1) = (i1 x0 x1)))
  have e242 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e164 x0 x1).symm) : (op (d2 x0 x1) x1) = (op (i1 (d3 x0) x1) x1)).trans ((e9 (d3 x0) x1) : (op (i1 (d3 x0) x1) x1) = (d3 x0)))
  have e245 : ∀ (x0 x1 x2 : M), (i3 (d3 x0) x1 (i2 (d2 x0 (op x2 x1)) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (d3 x0) x1 (i2 h x2))) (e164 x0 (op x2 x1)).symm) : (i3 (d3 x0) x1 (i2 (d2 x0 (op x2 x1)) x2)) = (i3 (d3 x0) x1 (i2 (i1 (d3 x0) (op x2 x1)) x2))).trans ((e42 (d3 x0) x1 x2) : (i3 (d3 x0) x1 (i2 (i1 (d3 x0) (op x2 x1)) x2)) = x2))
  obtain ⟨d5, e377⟩ : ∃ d5 : M → M → M → M, ∀ (x0 x1 x2 : M), (d5 x0 x1 x2) = (i2 (d2 x1 (op x0 x2)) x0) := ⟨fun x0 x1 x2 => (i2 (d2 x1 (op x0 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e379 : ∀ (x0 x1 x2 : M), (i3 (d3 x0) x1 (d5 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (d3 x0) x1 h)) (e377 x2 x0 x1)) : (i3 (d3 x0) x1 (d5 x2 x0 x1)) = (i3 (d3 x0) x1 (i2 (d2 x0 (op x2 x1)) x2))).trans ((e245 x0 x1 x2) : (i3 (d3 x0) x1 (i2 (d2 x0 (op x2 x1)) x2)) = x2))
  have e389 : ∀ (x0 x1 x2 : M), (d1 x0 (d5 x0 x1 x2) x2) = (d3 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d5 x0 x1 x2) x2)) (e379 x1 x2 x0).symm) : (d1 x0 (d5 x0 x1 x2) x2) = (d1 (i3 (d3 x1) x2 (d5 x0 x1 x2)) (d5 x0 x1 x2) x2)).trans ((e27 (d3 x1) x2 (d5 x0 x1 x2)) : (d1 (i3 (d3 x1) x2 (d5 x0 x1 x2)) (d5 x0 x1 x2) x2) = (d3 x1)))
  have e10685 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (d1 x1 x2 x0) x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x0) x0)))) (e25 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op (d1 x1 x2 x0) x0) x0))) = (op x0 (op (op x1 x0) (op (op (op (op x1 x2) (op x1 x0)) x0) x0)))).trans ((e8 x0 x1 x2) : (op x0 (op (op x1 x0) (op (op (op (op x1 x2) (op x1 x0)) x0) x0))) = x1))
  obtain ⟨d6, e10687⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (op x0 x1) (op (op (d1 x0 x0 x1) x1) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op (d1 x0 x0 x1) x1) x1)), fun x0 x1 => rfl⟩
  have e10689 : ∀ (x0 x1 : M), (op x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e10687 x1 x0)) : (op x0 (d6 x1 x0)) = (op x0 (op (op x1 x0) (op (op (d1 x1 x1 x0) x0) x0)))).trans ((e10685 x0 x1 x1) : (op x0 (op (op x1 x0) (op (op (d1 x1 x1 x0) x0) x0))) = x1))
  have e10724 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (d3 x2) x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x0) x0)))) (e389 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op (d3 x2) x0) x0))) = (op x0 (op (op x1 x0) (op (op (d1 x1 (d5 x1 x2 x0) x0) x0) x0)))).trans ((e10685 x0 x1 (d5 x1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (d1 x1 (d5 x1 x2 x0) x0) x0) x0))) = x1))
  have e10937 : ∀ (x0 x1 : M), (i1 x0 (d6 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d6 x0 x1))) (e10689 x1 x0).symm) : (i1 x0 (d6 x0 x1)) = (i1 (op x1 (d6 x0 x1)) (d6 x0 x1))).trans ((e10 x1 (d6 x0 x1)) : (i1 (op x1 (d6 x0 x1)) (d6 x0 x1)) = x1))
  have e12250 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x0) x0)))) (e168 x2).symm) : (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op x1 x0) (op (op (d3 (d4 x2)) x0) x0)))).trans ((e10724 x0 x1 (d4 x2)) : (op x0 (op (op x1 x0) (op (op (d3 (d4 x2)) x0) x0))) = x1))
  have e12511 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x0) (op (op x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (op (op x2 x0) x0)), (e12250 x0 h x2)⟩) (op (op (op x0 x3) x0) (op (op x2 x0) x0)) x3 (e12250 x0 (op x0 x3) x2)
  have e12512 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (op (op x2 x0) x0)) = x1 := fun x0 x1 x2 => ((e12511 x0 x2 x1) : (op (op (op x0 x1) x0) (op (op x2 x0) x0)) = x1)
  have e12515 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (e9 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 x0))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0)))).trans ((e12250 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0))) = x1))
  have e12737 : ∀ (x0 : M), (d4 (op (d4 x0) x0)) = x0 := fun x0 => (((((e180 (d4 x0) x0).symm : (d4 (op (d4 x0) x0)) = (d1 (d4 x0) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e167 x0).symm) : (d1 (d4 x0) x0 x0) = (d1 (op x0 x0) x0 x0))).trans ((e25 (op x0 x0) x0 x0).symm : (d1 (op x0 x0) x0 x0) = (op (op (op x0 x0) x0) (op (op x0 x0) x0)))).trans ((e12512 x0 x0 x0) : (op (op (op x0 x0) x0) (op (op x0 x0) x0)) = x0))
  have e12915 : ∀ (x0 : M), (op (d4 x0) x0) = (d3 x0) := fun x0 => (((e168 (op (d4 x0) x0)).symm : (op (d4 x0) x0) = (d3 (d4 (op (d4 x0) x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e12737 x0)) : (d3 (d4 (op (d4 x0) x0))) = (d3 x0)))
  have e13579 : ∀ (x0 x1 : M), (op x0 (d4 (op x1 x0))) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e180 x1 x0).symm) : (op x0 (d4 (op x1 x0))) = (op x0 (d1 x1 x0 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e25 x1 x0 x0).symm) : (op x0 (d1 x1 x0 x0)) = (op x0 (op (op x1 x0) (op x1 x0))))).trans ((e12515 x0 x1 x1) : (op x0 (op (op x1 x0) (op x1 x0))) = x1))
  have e13959 : ∀ (x0 x2 : M), (op (op x0 (d4 x2)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 (d4 h))) (fun (h : M) => ⟨(op h x0), (e13579 x0 h)⟩) (op (op x0 (d4 x2)) x0) x2 (e13579 x0 (op x0 (d4 x2)))
  have e13960 : ∀ (x0 x1 : M), (op (op x0 (d4 x1)) x0) = x1 := fun x0 x1 => ((e13959 x0 x1) : (op (op x0 (d4 x1)) x0) = x1)
  have e13969 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e169 x1).symm) : (op x0 x1) = (op x0 (d4 (d3 x1)))).trans ((congrArg (fun (h : M) => (op x0 (d4 h))) (e242 x1 x0).symm) : (op x0 (d4 (d3 x1))) = (op x0 (d4 (op (d2 x1 x0) x0))))).trans ((e13579 x0 (d2 x1 x0)) : (op x0 (d4 (op (d2 x1 x0) x0))) = (d2 x1 x0)))
  have e14352 : ∀ (x0 x1 : M), (op x0 (d4 x1)) = (d3 x1) := fun x0 x1 => ((((e12515 (d4 x1) (op x0 (d4 x1)) x0).symm : (op x0 (d4 x1)) = (op (d4 x1) (op (op (op x0 (d4 x1)) (d4 x1)) (op x0 (d4 x1))))).trans ((congrArg (fun (h : M) => (op (d4 x1) h)) (e13960 (op x0 (d4 x1)) x1)) : (op (d4 x1) (op (op (op x0 (d4 x1)) (d4 x1)) (op x0 (d4 x1)))) = (op (d4 x1) x1))).trans ((e12915 x1) : (op (d4 x1) x1) = (d3 x1)))
  have e14555 : ∀ (x0 x1 : M), (i1 x0 x1) = (d3 x0) := fun x0 x1 => ((((e241 x0 x1).symm : (i1 x0 x1) = (d2 (d4 x0) x1)).trans ((e13969 x1 (d4 x0)).symm : (d2 (d4 x0) x1) = (op x1 (d4 x0)))).trans ((e14352 x1 x0) : (op x1 (d4 x0)) = (d3 x0)))
  have e14556 : ∀ (x0 x1 : M), (d3 x0) = x1 := fun x0 x1 => (((e14555 x0 (d6 x0 x1)).symm : (d3 x0) = (i1 x0 (d6 x0 x1))).trans ((e10937 x0 x1) : (i1 x0 (d6 x0 x1)) = x1))
  intro ua ub
  exact (e14556 ua ua).symm.trans (e14556 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op (op x1 x0) (op x2 x0)))) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op (op x1 x0) (op x2 x0)))) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

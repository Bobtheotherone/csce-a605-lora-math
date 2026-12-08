import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 x1) (op (op x0 x0) (op x0 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 x1) (op (op x0 x0) (op x0 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c900) (op c900 c910)) = (op (op c901 c901) (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x2) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op (op x2 x2) (op x2 x0)))) = x2)
    have s2_4 : (op (op c900 c900) (op c900 c910)) = (op (op c901 c901) (op c901 c910)) := (hyp : (op (op c900 c900) (op c900 c910)) = (op (op c901 c901) (op c901 c910)))
    have s2_8 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op (op c900 c900) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c900 c910) h))) s2_4) : (op c910 (op (op c900 c910) (op (op c900 c900) (op c900 c910)))) = (op c910 (op (op c900 c910) (op (op c901 c901) (op c901 c910)))))).trans ((s2_3 c910 c900 c901) : (op c910 (op (op c900 c910) (op (op c901 c901) (op c901 c910)))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (i1 x2 x1)) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x0) (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x0) (op x0 x1)) x1) x0 (e2 x1 (op (op x0 x0) (op x0 x1)))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x2) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op (op x2 x2) (op x2 x0)))) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) (i1 x0 x1)) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) (i1 x0 x1)) (op (i1 x0 x1) x1)) = x0)
    have s4_8 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s4_17 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) (i1 x2 x0)) (op (i1 x2 x0) x0))))).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) (i1 x2 x0)) (op (i1 x2 x0) x0)))) = (i1 x2 x0)))
    have s4_20 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_17 c910 c900 c900).symm : (i1 c900 c910) = (op c910 (op (op c900 c910) c900))).trans ((congrArg (fun (h : M) => (op c910 h)) s4_8) : (op c910 (op (op c900 c910) c900)) = (op c910 (op (op c901 c910) c901)))).trans ((s4_17 c910 c901 c901) : (op c910 (op (op c901 c910) c901)) = (i1 c901 c910)))
    have s4_26 : c900 = c901 := ((((((s4_6 c900 c910).symm : c900 = (op (op (i1 c900 c910) (i1 c900 c910)) (op (i1 c900 c910) c910))).trans ((congrArg (fun (h : M) => (op (op h (i1 c900 c910)) (op (i1 c900 c910) c910))) s4_20) : (op (op (i1 c900 c910) (i1 c900 c910)) (op (i1 c900 c910) c910)) = (op (op (i1 c901 c910) (i1 c900 c910)) (op (i1 c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) h) (op (i1 c900 c910) c910))) s4_20) : (op (op (i1 c901 c910) (i1 c900 c910)) (op (i1 c900 c910) c910)) = (op (op (i1 c901 c910) (i1 c901 c910)) (op (i1 c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) (i1 c901 c910)) (op h c910))) s4_20) : (op (op (i1 c901 c910) (i1 c901 c910)) (op (i1 c900 c910) c910)) = (op (op (i1 c901 c910) (i1 c901 c910)) (op (i1 c901 c910) c910)))).trans ((s4_6 c901 c910) : (op (op (i1 c901 c910) (i1 c901 c910)) (op (i1 c901 c910) c910)) = c901))
    exact (s4_26 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 x1) x0) x1) x0 (e4 x1 (op (op x0 x1) x0))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c910) c900) = (op (op c910 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x2) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op (op x2 x2) (op x2 x0)))) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) (i1 x0 x1)) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) (i1 x0 x1)) (op (i1 x0 x1) x1)) = x0)
    have s6_12 : (op (op c910 c910) c900) = (op (op c910 c910) c901) := (hyp : (op (op c910 c910) c900) = (op (op c910 c910) c901))
    have s6_28 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) (i1 x2 x0)) (op (i1 x2 x0) x0))))).trans ((s6_7 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) (i1 x2 x0)) (op (i1 x2 x0) x0)))) = (i1 x2 x0)))
    have s6_34 : (i1 c900 c910) = (i1 c901 c910) := ((((s6_28 c910 c910 c900).symm : (i1 c900 c910) = (op c910 (op (op c910 c910) c900))).trans ((congrArg (fun (h : M) => (op c910 h)) s6_12) : (op c910 (op (op c910 c910) c900)) = (op c910 (op (op c910 c910) c901)))).trans ((s6_28 c910 c910 c901) : (op c910 (op (op c910 c910) c901)) = (i1 c901 c910)))
    have s6_40 : c900 = c901 := ((((((s6_8 c900 c910).symm : c900 = (op (op (i1 c900 c910) (i1 c900 c910)) (op (i1 c900 c910) c910))).trans ((congrArg (fun (h : M) => (op (op h (i1 c900 c910)) (op (i1 c900 c910) c910))) s6_34) : (op (op (i1 c900 c910) (i1 c900 c910)) (op (i1 c900 c910) c910)) = (op (op (i1 c901 c910) (i1 c900 c910)) (op (i1 c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) h) (op (i1 c900 c910) c910))) s6_34) : (op (op (i1 c901 c910) (i1 c900 c910)) (op (i1 c900 c910) c910)) = (op (op (i1 c901 c910) (i1 c901 c910)) (op (i1 c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) (i1 c901 c910)) (op h c910))) s6_34) : (op (op (i1 c901 c910) (i1 c901 c910)) (op (i1 c900 c910) c910)) = (op (op (i1 c901 c910) (i1 c901 c910)) (op (i1 c901 c910) c910)))).trans ((s6_8 c901 c910) : (op (op (i1 c901 c910) (i1 c901 c910)) (op (i1 c901 c910) c910)) = c901))
    exact (s6_40 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 x1) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x1 x1) x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x1 x1) x0) x1) x0 (e6 x1 (op (op x1 x1) x0))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x2) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op (op x2 x2) (op x2 x0)))) = x2)
  have e10 : ∀ (x0 x1 : M), (i1 (op (op x0 x0) (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x0) (op x0 x1)) x1) = x0)
  have e12 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x0) x1) = x0)
  have e14 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op (op x0 x0) x1) x0) = x1)
  have e19 : ∀ (x1 x2 : M), (op (op (i1 x2 x1) (i1 x2 x1)) (op (i1 x2 x1) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op h h) (op h x1)), (e10 h x1)⟩) (op (op (i1 x2 x1) (i1 x2 x1)) (op (i1 x2 x1) x1)) x2 (e10 (i1 x2 x1) x1)
  obtain ⟨d1, e20⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op x0 x1)) := ⟨fun x0 x1 => (op (op x0 x0) (op x0 x1)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = (d1 x0 x1) := fun x0 x1 => ((e20 x0 x1).symm : (op (op x0 x0) (op x0 x1)) = (d1 x0 x1))
  have e22 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e20 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op (op x0 x0) (op x0 x1)) x1)).trans ((e10 x0 x1) : (i1 (op (op x0 x0) (op x0 x1)) x1) = x0))
  have e23 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e20 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (i1 x0 x1) (i1 x0 x1)) (op (i1 x0 x1) x1))).trans ((e19 x1 x0) : (op (op (i1 x0 x1) (i1 x0 x1)) (op (i1 x0 x1) x1)) = x0))
  have e30 : ∀ (x0 x1 : M), (i3 (d1 x0 x1) x0) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h x0)) (e21 x0 x1).symm) : (i3 (d1 x0 x1) x0) = (i3 (op (op x0 x0) (op x0 x1)) x0)).trans ((e14 x0 (op x0 x1)) : (i3 (op (op x0 x0) (op x0 x1)) x0) = (op x0 x1)))
  have e34 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = (i3 x0 (i1 x0 x1)) := fun x0 x1 => (((e30 (i1 x0 x1) x1).symm : (op (i1 x0 x1) x1) = (i3 (d1 (i1 x0 x1) x1) (i1 x0 x1))).trans ((congrArg (fun (h : M) => (i3 h (i1 x0 x1))) (e23 x0 x1)) : (i3 (d1 (i1 x0 x1) x1) (i1 x0 x1)) = (i3 x0 (i1 x0 x1))))
  have e58 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (d1 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e21 x2 x0).symm) : (op x0 (op (op x1 x0) (d1 x2 x0))) = (op x0 (op (op x1 x0) (op (op x2 x2) (op x2 x0))))).trans ((e8 x0 x1 x2) : (op x0 (op (op x1 x0) (op (op x2 x2) (op x2 x0)))) = x2))
  have e59 : ∀ (x0 x1 x3 : M), (op (op x1 x0) (d1 (op x0 x3) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x1 x0) (d1 h x0)), (e58 x0 x1 h)⟩) (op (op x1 x0) (d1 (op x0 x3) x0)) x3 (e58 x0 x1 (op x0 x3))
  obtain ⟨d2, e60⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e62 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e60 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (op x1 x0) (d1 x1 x0)))).trans ((e58 x0 x1 x1) : (op x0 (op (op x1 x0) (d1 x1 x0))) = x1))
  have e63 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e60 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op (op x0 x1) x0) (d1 (op x0 x1) x0))).trans ((e59 x0 (op x0 x1) x1) : (op (op (op x0 x1) x0) (d1 (op x0 x1) x0)) = x1))
  have e64 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 (op x1 x2) x1)) = x2 := fun x0 x1 x2 => ((e59 x1 x0 x2) : (op (op x0 x1) (d1 (op x1 x2) x1)) = x2)
  have e90 : ∀ (x0 x1 : M), (d2 (i3 x0 (i1 x0 x1)) (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i1 x0 x1))) (e34 x0 x1).symm) : (d2 (i3 x0 (i1 x0 x1)) (i1 x0 x1)) = (d2 (op (i1 x0 x1) x1) (i1 x0 x1))).trans ((e63 (i1 x0 x1) x1) : (d2 (op (i1 x0 x1) x1) (i1 x0 x1)) = x1))
  have e107 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = (i2 x1 x0) := fun x0 x1 => (((e12 (d1 (op x0 x1) x0) x0).symm : (d1 (op x0 x1) x0) = (i2 (op (op (d1 (op x0 x1) x0) x0) (d1 (op x0 x1) x0)) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e64 (d1 (op x0 x1) x0) x0 x1)) : (i2 (op (op (d1 (op x0 x1) x0) x0) (d1 (op x0 x1) x0)) x0) = (i2 x1 x0)))
  have e110 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = (i3 x1 x0) := fun x0 x1 => (((e14 x0 (d1 (op x0 x1) x0)).symm : (d1 (op x0 x1) x0) = (i3 (op (op x0 x0) (d1 (op x0 x1) x0)) x0)).trans ((congrArg (fun (h : M) => (i3 h x0)) (e64 x0 x0 x1)) : (i3 (op (op x0 x0) (d1 (op x0 x1) x0)) x0) = (i3 x1 x0)))
  have e158 : ∀ (x0 x1 : M), (i1 (i2 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e107 x1 x0).symm) : (i1 (i2 x0 x1) x1) = (i1 (d1 (op x1 x0) x1) x1)).trans ((e22 (op x1 x0) x1) : (i1 (d1 (op x1 x0) x1) x1) = (op x1 x0)))
  have e169 : ∀ (x0 x1 : M), (i2 x0 x1) = (i3 x0 x1) := fun x0 x1 => (((e107 x1 x0).symm : (i2 x0 x1) = (d1 (op x1 x0) x1)).trans ((e110 x1 x0) : (d1 (op x1 x0) x1) = (i3 x0 x1)))
  have e194 : ∀ (x0 x1 : M), (i1 (i3 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e169 x0 x1).symm) : (i1 (i3 x0 x1) x1) = (i1 (i2 x0 x1) x1)).trans ((e158 x0 x1) : (i1 (i2 x0 x1) x1) = (op x1 x0)))
  have e261 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i3 x2 x1)) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e169 x2 x1).symm) : (op (op x0 x1) (i3 x2 x1)) = (op (op x0 x1) (i2 x2 x1))).trans ((congrArg (fun (h : M) => (op (op x0 x1) h)) (e107 x1 x2).symm) : (op (op x0 x1) (i2 x2 x1)) = (op (op x0 x1) (d1 (op x1 x2) x1)))).trans ((e64 x0 x1 x2) : (op (op x0 x1) (d1 (op x1 x2) x1)) = x2))
  have e273 : ∀ (x0 x1 x2 : M), (op x0 (i3 x1 (d2 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i3 x1 (d2 x0 x2)))) (e62 x2 x0).symm) : (op x0 (i3 x1 (d2 x0 x2))) = (op (op x2 (d2 x0 x2)) (i3 x1 (d2 x0 x2)))).trans ((e261 x2 (d2 x0 x2) x1) : (op (op x2 (d2 x0 x2)) (i3 x1 (d2 x0 x2))) = x1))
  have e274 : ∀ (x0 x1 x2 : M), (d2 x0 (op x1 x2)) = (i3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x1 x2))) (e261 x1 x2 x0).symm) : (d2 x0 (op x1 x2)) = (d2 (op (op x1 x2) (i3 x0 x2)) (op x1 x2))).trans ((e63 (op x1 x2) (i3 x0 x2)) : (d2 (op (op x1 x2) (i3 x0 x2)) (op x1 x2)) = (i3 x0 x2)))
  have e303 : ∀ (x0 x1 x2 : M), (i3 x0 (d2 x1 x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((e63 x1 (i3 x0 (d2 x1 x2))).symm : (i3 x0 (d2 x1 x2)) = (d2 (op x1 (i3 x0 (d2 x1 x2))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e273 x1 x0 x2)) : (d2 (op x1 (i3 x0 (d2 x1 x2))) x1) = (d2 x0 x1)))
  have e312 : ∀ (x0 x1 x2 : M), (i3 x0 (op x1 x2)) = (d2 x0 (d1 x1 x2)) := fun x0 x1 x2 => (((e274 x0 (op x1 x1) (op x1 x2)).symm : (i3 x0 (op x1 x2)) = (d2 x0 (op (op x1 x1) (op x1 x2)))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e21 x1 x2)) : (d2 x0 (op (op x1 x1) (op x1 x2))) = (d2 x0 (d1 x1 x2))))
  have e317 : ∀ (x0 x1 x2 : M), (i3 x0 (i3 x1 x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((e274 x0 (op x0 x2) (i3 x1 x2)).symm : (i3 x0 (i3 x1 x2)) = (d2 x0 (op (op x0 x2) (i3 x1 x2)))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e261 x0 x2 x1)) : (d2 x0 (op (op x0 x2) (i3 x1 x2))) = (d2 x0 x1)))
  have e419 : ∀ (x0 x1 : M), (i3 (i3 (i3 x0 x1) (op x1 x0)) x0) = x1 := fun x0 x1 => (((((e274 (i3 (i3 x0 x1) (op x1 x0)) x1 x0).symm : (i3 (i3 (i3 x0 x1) (op x1 x0)) x0) = (d2 (i3 (i3 x0 x1) (op x1 x0)) (op x1 x0))).trans ((congrArg (fun (h : M) => (d2 (i3 (i3 x0 x1) (op x1 x0)) h)) (e194 x0 x1).symm) : (d2 (i3 (i3 x0 x1) (op x1 x0)) (op x1 x0)) = (d2 (i3 (i3 x0 x1) (op x1 x0)) (i1 (i3 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d2 (i3 (i3 x0 x1) h) (i1 (i3 x0 x1) x1))) (e194 x0 x1).symm) : (d2 (i3 (i3 x0 x1) (op x1 x0)) (i1 (i3 x0 x1) x1)) = (d2 (i3 (i3 x0 x1) (i1 (i3 x0 x1) x1)) (i1 (i3 x0 x1) x1)))).trans ((e90 (i3 x0 x1) x1) : (d2 (i3 (i3 x0 x1) (i1 (i3 x0 x1) x1)) (i1 (i3 x0 x1) x1)) = x1))
  have e933 : ∀ (x0 x1 : M), (i3 (d2 (i3 x0 x1) (d1 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h x0)) (e312 (i3 x0 x1) x1 x0).symm) : (i3 (d2 (i3 x0 x1) (d1 x1 x0)) x0) = (i3 (i3 (i3 x0 x1) (op x1 x0)) x0)).trans ((e419 x0 x1) : (i3 (i3 (i3 x0 x1) (op x1 x0)) x0) = x1))
  have e934 : ∀ (x0 x2 : M), (d2 (i3 x0 (i3 x2 x0)) (d1 (i3 x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i3 h x0)) (fun (h : M) => ⟨(d2 (i3 x0 h) (d1 h x0)), (e933 x0 h)⟩) (d2 (i3 x0 (i3 x2 x0)) (d1 (i3 x2 x0) x0)) x2 (e933 x0 (i3 x2 x0))
  have e935 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d1 (i3 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 (i3 x1 x0) x0))) (e317 x0 x1 x0).symm) : (d2 (d2 x0 x1) (d1 (i3 x1 x0) x0)) = (d2 (i3 x0 (i3 x1 x0)) (d1 (i3 x1 x0) x0))).trans ((e934 x0 x1) : (d2 (i3 x0 (i3 x1 x0)) (d1 (i3 x1 x0) x0)) = x1))
  have e967 : ∀ (x0 x1 x2 : M), (d2 x0 (d2 x1 x2)) = (i3 x0 x2) := fun x0 x1 x2 => (((e303 x0 (d2 x1 x2) (d1 (i3 x2 x1) x1)).symm : (d2 x0 (d2 x1 x2)) = (i3 x0 (d2 (d2 x1 x2) (d1 (i3 x2 x1) x1)))).trans ((congrArg (fun (h : M) => (i3 x0 h)) (e935 x1 x2)) : (i3 x0 (d2 (d2 x1 x2) (d1 (i3 x2 x1) x1))) = (i3 x0 x2)))
  have e983 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (i3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 x0 h)) (e63 x2 x1).symm) : (d2 x0 x1) = (d2 x0 (d2 (op x2 x1) x2))).trans ((e967 x0 (op x2 x1) x2) : (d2 x0 (d2 (op x2 x1) x2)) = (i3 x0 x2)))
  have e1026 : ∀ (x0 x1 x2 : M), (i3 (d2 x0 x1) x2) = x1 := fun x0 x1 x2 => (((e983 (d2 x0 x1) (d1 (i3 x1 x0) x0) x2).symm : (i3 (d2 x0 x1) x2) = (d2 (d2 x0 x1) (d1 (i3 x1 x0) x0))).trans ((e935 x0 x1) : (d2 (d2 x0 x1) (d1 (i3 x1 x0) x0)) = x1))
  have e1102 : ∀ (x0 x1 x2 : M), (i3 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x1)) (e63 x2 x0).symm) : (i3 x0 x1) = (i3 (d2 (op x2 x0) x2) x1)).trans ((e1026 (op x2 x0) x2 x1) : (i3 (d2 (op x2 x0) x2) x1) = x2))
  intro ua ub
  exact (e1102 ua ua ua).symm.trans (e1102 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 x1) (op (op x0 x0) (op x0 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

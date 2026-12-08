import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x0 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x0 x2) x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x0) x0)))) (s2_3 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op x1 x0) (op (op (op x1 (op (op x2 x1) (op (op (op x2 x0) x1) x1))) x0) x0)))).trans ((s2_3 x0 x1 (op (op x2 x1) (op (op (op x2 x0) x1) x1))) : (op x0 (op (op x1 x0) (op (op (op x1 (op (op x2 x1) (op (op (op x2 x0) x1) x1))) x0) x0))) = x1))
    have s2_8 : c900 = c901 := ((((s2_7 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op (op c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c900 c910) c910)))) s2_4) : (op c910 (op (op c900 c910) (op (op c900 c910) c910))) = (op c910 (op (op c901 c910) (op (op c900 c910) c910))))).trans ((s2_7 c910 c901 c900) : (op c910 (op (op c901 c910) (op (op c900 c910) c910))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x0) x0)))) (s4_5 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op x1 x0) (op (op (op x1 (op (op x2 x1) (op (op (op x2 x0) x1) x1))) x0) x0)))).trans ((s4_5 x0 x1 (op (op x2 x1) (op (op (op x2 x0) x1) x1))) : (op x0 (op (op x1 x0) (op (op (op x1 (op (op x2 x1) (op (op (op x2 x0) x1) x1))) x0) x0))) = x1))
    have s4_16 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 x0))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0)))).trans ((s4_14 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0))) = x1))
    have s4_23 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))).trans ((s4_16 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))) = x1))
    have s4_32 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_23 (op x2 x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))).trans ((s4_23 x0 x2 (op (op x1 (op x2 x0)) x0)) : (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) = x2))
    exact (((s4_32 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_32 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c900) c900) = (op (op (op c910 c911) c901) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) x0))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_20 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x0) x0)))) (s6_10 x1 x2).symm) : (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op x1 x0) (op (op (op x1 (i2 x2 x1)) x0) x0)))).trans ((s6_7 x0 x1 (i2 x2 x1)) : (op x0 (op (op x1 x0) (op (op (op x1 (i2 x2 x1)) x0) x0))) = x1))
    have s6_23 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 x0))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0)))).trans ((s6_20 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0))) = x1))
    have s6_31 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))).trans ((s6_23 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))) = x1))
    have s6_40 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_10 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))).trans ((s6_31 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))) = x2))
    exact (((s6_40 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_40 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) (i3 x3 x1 x2)) (i3 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x0) x0)) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x0) x0)) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op (op x1 x2) x0) x0) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op (op x1 x2) x0) x0) x1 x2) x0 (e6 x1 x2 (op (op (op x1 x2) x0) x0))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) x0))) = x1)
  have e15 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e16 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e17 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e20 : ∀ (x0 x1 x2 : M), (i3 (op (op (op x0 x1) x2) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e7 x2 x0 x1) : (i3 (op (op (op x0 x1) x2) x2) x0 x1) = x2)
  have e30 : ∀ (x0 x1 : M), (i1 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (i2 x0 x1))) (e17 x1 x0).symm) : (i1 x0 (i2 x0 x1)) = (i1 (op x1 (i2 x0 x1)) (i2 x0 x1))).trans ((e16 x1 (i2 x0 x1)) : (i1 (op x1 (i2 x0 x1)) (i2 x0 x1)) = x1))
  have e35 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (i3 x3 x0 x1)) (i3 x3 x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i3 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 x1) h) h), (e20 x0 x1 h)⟩) (op (op (op x0 x1) (i3 x3 x0 x1)) (i3 x3 x0 x1)) x3 (e20 x0 x1 (i3 x3 x0 x1))
  obtain ⟨d1, e36⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x0) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x0) x0), fun x0 x1 x2 => rfl⟩
  have e37 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e36 x2 x0 x1).symm : (op (op (op x0 x1) x2) x2) = (d1 x2 x0 x1))
  have e39 : ∀ (x0 x1 x2 : M), (d1 (i3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e36 (i3 x0 x1 x2) x1 x2) : (d1 (i3 x0 x1 x2) x1 x2) = (op (op (op x1 x2) (i3 x0 x1 x2)) (i3 x0 x1 x2))).trans ((e35 x1 x2 x0) : (op (op (op x1 x2) (i3 x0 x1 x2)) (i3 x0 x1 x2)) = x0))
  have e40 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) x1) (i1 x0 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op (op h x1) x1) (i1 x0 x2) x2)) (e15 x0 x2).symm) : (i3 (op (op x0 x1) x1) (i1 x0 x2) x2) = (i3 (op (op (op (i1 x0 x2) x2) x1) x1) (i1 x0 x2) x2)).trans ((e20 (i1 x0 x2) x2 x1) : (i3 (op (op (op (i1 x0 x2) x2) x1) x1) (i1 x0 x2) x2) = x1))
  have e45 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (d1 x1 (i1 x0 x2) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e15 x0 x2).symm) : (op (op x0 x1) x1) = (op (op (op (i1 x0 x2) x2) x1) x1)).trans ((e37 (i1 x0 x2) x2 x1) : (op (op (op (i1 x0 x2) x2) x1) x1) = (d1 x1 (i1 x0 x2) x2)))
  have e54 : ∀ (x0 x1 x2 : M), (i3 (op x0 x1) (i1 (i1 x0 x1) x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h x1) (i1 (i1 x0 x1) x2) x2)) (e15 x0 x1).symm) : (i3 (op x0 x1) (i1 (i1 x0 x1) x2) x2) = (i3 (op (op (i1 x0 x1) x1) x1) (i1 (i1 x0 x1) x2) x2)).trans ((e40 (i1 x0 x1) x1 x2) : (i3 (op (op (i1 x0 x1) x1) x1) (i1 (i1 x0 x1) x2) x2) = x1))
  have e56 : ∀ (x0 x1 x2 x3 : M), (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x3) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i3 h (i1 (op x1 x2) x3) x3)) (e37 x1 x2 x0).symm) : (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x3) x3) = (i3 (op (op (op x1 x2) x0) x0) (i1 (op x1 x2) x3) x3)).trans ((e40 (op x1 x2) x0 x3) : (i3 (op (op (op x1 x2) x0) x0) (i1 (op x1 x2) x3) x3) = x0))
  have e72 : ∀ (x0 x1 x2 x3 : M), (i3 (d1 x0 (i1 x1 x2) x2) (i1 x1 x3) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i3 h (i1 x1 x3) x3)) (e45 x1 x0 x2).symm) : (i3 (d1 x0 (i1 x1 x2) x2) (i1 x1 x3) x3) = (i3 (op (op x1 x0) x0) (i1 x1 x3) x3)).trans ((e40 x1 x0 x3) : (i3 (op (op x1 x0) x0) (i1 x1 x3) x3) = x0))
  have e102 : ∀ (x0 x1 x2 : M), (i3 x0 (i1 (i1 (i1 x0 x1) x1) x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (i1 (i1 (i1 x0 x1) x1) x2) x2)) (e15 x0 x1).symm) : (i3 x0 (i1 (i1 (i1 x0 x1) x1) x2) x2) = (i3 (op (i1 x0 x1) x1) (i1 (i1 (i1 x0 x1) x1) x2) x2)).trans ((e54 (i1 x0 x1) x1 x2) : (i3 (op (i1 x0 x1) x1) (i1 (i1 (i1 x0 x1) x1) x2) x2) = x1))
  have e205 : ∀ (x1 x2 x3 x4 : M), (d1 (i3 x4 (i1 x1 x3) x3) (i1 x1 x2) x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (i3 h (i1 x1 x3) x3)) (fun (h : M) => ⟨(d1 h (i1 x1 x2) x2), (e72 h x1 x2 x3)⟩) (d1 (i3 x4 (i1 x1 x3) x3) (i1 x1 x2) x2) x4 (e72 (i3 x4 (i1 x1 x3) x3) x1 x2 x3)
  obtain ⟨d2, e206⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (d1 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e207 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d2 x1 x0) := fun x0 x1 => (((e45 x0 x1 x1) : (op (op x0 x1) x1) = (d1 x1 (i1 x0 x1) x1)).trans ((e206 x1 x0).symm : (d1 x1 (i1 x0 x1) x1) = (d2 x1 x0)))
  have e208 : ∀ (x0 x1 x2 : M), (i3 (d2 x0 x1) (i1 x1 x2) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (i1 x1 x2) x2)) (e206 x0 x1)) : (i3 (d2 x0 x1) (i1 x1 x2) x2) = (i3 (d1 x0 (i1 x1 x0) x0) (i1 x1 x2) x2)).trans ((e72 x0 x1 x0 x2) : (i3 (d1 x0 (i1 x1 x0) x0) (i1 x1 x2) x2) = x0))
  have e209 : ∀ (x0 x1 x2 : M), (d2 (i3 x0 (i1 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((e206 (i3 x0 (i1 x1 x2) x2) x1) : (d2 (i3 x0 (i1 x1 x2) x2) x1) = (d1 (i3 x0 (i1 x1 x2) x2) (i1 x1 (i3 x0 (i1 x1 x2) x2)) (i3 x0 (i1 x1 x2) x2))).trans ((e205 x1 (i3 x0 (i1 x1 x2) x2) x2 x0) : (d1 (i3 x0 (i1 x1 x2) x2) (i1 x1 (i3 x0 (i1 x1 x2) x2)) (i3 x0 (i1 x1 x2) x2)) = x0))
  have e215 : ∀ (x0 x1 x2 : M), (i3 (d2 x0 x1) x2 (i2 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (d2 x0 x1) h (i2 x1 x2))) (e30 x1 x2).symm) : (i3 (d2 x0 x1) x2 (i2 x1 x2)) = (i3 (d2 x0 x1) (i1 x1 (i2 x1 x2)) (i2 x1 x2))).trans ((e208 x0 x1 (i2 x1 x2)) : (i3 (d2 x0 x1) (i1 x1 (i2 x1 x2)) (i2 x1 x2)) = x0))
  obtain ⟨d3, e221⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i3 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (i3 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e222 : ∀ (x0 x1 : M), (i3 x0 (i1 x1 x0) x0) = (d3 x0 x1) := fun x0 x1 => ((e221 x0 x1).symm : (i3 x0 (i1 x1 x0) x0) = (d3 x0 x1))
  have e223 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e221 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (i3 x0 (i1 x1 x0) x0) x1)).trans ((e209 x0 x1 x0) : (d2 (i3 x0 (i1 x1 x0) x0) x1) = x0))
  have e231 : ∀ (x0 x1 x2 : M), (d2 x0 (op x1 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x1 x2))) (e56 x0 x1 x2 x0).symm) : (d2 x0 (op x1 x2)) = (d2 (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x0) x0) (op x1 x2))).trans ((e209 (d1 x0 x1 x2) (op x1 x2) x0) : (d2 (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x0) x0) (op x1 x2)) = (d1 x0 x1 x2)))
  have e233 : ∀ (x0 x1 x2 : M), (i3 x0 (i1 x1 x2) x2) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (i1 x1 x2) x2)) (e223 x0 x1).symm) : (i3 x0 (i1 x1 x2) x2) = (i3 (d2 (d3 x0 x1) x1) (i1 x1 x2) x2)).trans ((e208 (d3 x0 x1) x1 x2) : (i3 (d2 (d3 x0 x1) x1) (i1 x1 x2) x2) = (d3 x0 x1)))
  have e250 : ∀ (x0 x1 : M), (d3 (op x0 x1) (i1 x0 x1)) = x1 := fun x0 x1 => (((e222 (op x0 x1) (i1 x0 x1)).symm : (d3 (op x0 x1) (i1 x0 x1)) = (i3 (op x0 x1) (i1 (i1 x0 x1) (op x0 x1)) (op x0 x1))).trans ((e54 x0 x1 (op x0 x1)) : (i3 (op x0 x1) (i1 (i1 x0 x1) (op x0 x1)) (op x0 x1)) = x1))
  have e251 : ∀ (x0 x1 : M), (d3 x0 (i1 (i1 x0 x1) x1)) = x1 := fun x0 x1 => (((e222 x0 (i1 (i1 x0 x1) x1)).symm : (d3 x0 (i1 (i1 x0 x1) x1)) = (i3 x0 (i1 (i1 (i1 x0 x1) x1) x0) x0)).trans ((e102 x0 x1 x0) : (i3 x0 (i1 (i1 (i1 x0 x1) x1) x0) x0) = x1))
  have e276 : ∀ (x0 x2 : M), (i1 (i1 x0 (d3 x0 x2)) (d3 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 x0 h)) (fun (h : M) => ⟨(i1 (i1 x0 h) h), (e251 x0 h)⟩) (i1 (i1 x0 (d3 x0 x2)) (d3 x0 x2)) x2 (e251 x0 (d3 x0 x2))
  have e277 : ∀ (x0 x1 : M), (i1 (i1 x0 (d3 x0 x1)) (d3 x0 x1)) = x1 := fun x0 x1 => ((e276 x0 x1) : (i1 (i1 x0 (d3 x0 x1)) (d3 x0 x1)) = x1)
  have e290 : ∀ (x0 x1 x2 : M), (i3 (d2 x0 (i1 x1 (d3 x1 x2))) x2 (d3 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (d2 x0 (i1 x1 (d3 x1 x2))) h (d3 x1 x2))) (e277 x1 x2).symm) : (i3 (d2 x0 (i1 x1 (d3 x1 x2))) x2 (d3 x1 x2)) = (i3 (d2 x0 (i1 x1 (d3 x1 x2))) (i1 (i1 x1 (d3 x1 x2)) (d3 x1 x2)) (d3 x1 x2))).trans ((e208 x0 (i1 x1 (d3 x1 x2)) (d3 x1 x2)) : (i3 (d2 x0 (i1 x1 (d3 x1 x2))) (i1 (i1 x1 (d3 x1 x2)) (d3 x1 x2)) (d3 x1 x2)) = x0))
  have e298 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i2 x2 x1)) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 (i2 x2 x1))) (e215 x0 x2 x1).symm) : (d1 x0 x1 (i2 x2 x1)) = (d1 (i3 (d2 x0 x2) x1 (i2 x2 x1)) x1 (i2 x2 x1))).trans ((e39 (d2 x0 x2) x1 (i2 x2 x1)) : (d1 (i3 (d2 x0 x2) x1 (i2 x2 x1)) x1 (i2 x2 x1)) = (d2 x0 x2)))
  obtain ⟨d4, e429⟩ : ∃ d4 : M → M → M → M, ∀ (x0 x1 x2 : M), (d4 x0 x1 x2) = (d2 x0 (i1 x1 (d3 x1 x2))) := ⟨fun x0 x1 x2 => (d2 x0 (i1 x1 (d3 x1 x2))), fun x0 x1 x2 => rfl⟩
  have e431 : ∀ (x0 x1 x2 : M), (i3 (d4 x0 x1 x2) x2 (d3 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x2 (d3 x1 x2))) (e429 x0 x1 x2)) : (i3 (d4 x0 x1 x2) x2 (d3 x1 x2)) = (i3 (d2 x0 (i1 x1 (d3 x1 x2))) x2 (d3 x1 x2))).trans ((e290 x0 x1 x2) : (i3 (d2 x0 (i1 x1 (d3 x1 x2))) x2 (d3 x1 x2)) = x0))
  have e439 : ∀ (x0 x1 x2 : M), (d3 (d4 x0 (op x1 x2) (i1 x1 x2)) x1) = x0 := fun x0 x1 x2 => ((((e233 (d4 x0 (op x1 x2) (i1 x1 x2)) x1 x2).symm : (d3 (d4 x0 (op x1 x2) (i1 x1 x2)) x1) = (i3 (d4 x0 (op x1 x2) (i1 x1 x2)) (i1 x1 x2) x2)).trans ((congrArg (fun (h : M) => (i3 (d4 x0 (op x1 x2) (i1 x1 x2)) (i1 x1 x2) h)) (e250 x1 x2).symm) : (i3 (d4 x0 (op x1 x2) (i1 x1 x2)) (i1 x1 x2) x2) = (i3 (d4 x0 (op x1 x2) (i1 x1 x2)) (i1 x1 x2) (d3 (op x1 x2) (i1 x1 x2))))).trans ((e431 x0 (op x1 x2) (i1 x1 x2)) : (i3 (d4 x0 (op x1 x2) (i1 x1 x2)) (i1 x1 x2) (d3 (op x1 x2) (i1 x1 x2))) = x0))
  have e512 : ∀ (x1 x2 x3 : M), (d4 (d3 x3 x1) (op x1 x2) (i1 x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h x1)) (fun (h : M) => ⟨(d4 h (op x1 x2) (i1 x1 x2)), (e439 h x1 x2)⟩) (d4 (d3 x3 x1) (op x1 x2) (i1 x1 x2)) x3 (e439 (d3 x3 x1) x1 x2)
  obtain ⟨d5, e513⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d4 x0 (op x1 x0) (i1 x1 x0)) := ⟨fun x0 x1 => (d4 x0 (op x1 x0) (i1 x1 x0)), fun x0 x1 => rfl⟩
  have e515 : ∀ (x0 x1 : M), (d3 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e513 x0 x1)) : (d3 (d5 x0 x1) x1) = (d3 (d4 x0 (op x1 x0) (i1 x1 x0)) x1)).trans ((e439 x0 x1 x0) : (d3 (d4 x0 (op x1 x0) (i1 x1 x0)) x1) = x0))
  have e516 : ∀ (x0 x1 : M), (d5 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e513 (d3 x0 x1) x1) : (d5 (d3 x0 x1) x1) = (d4 (d3 x0 x1) (op x1 (d3 x0 x1)) (i1 x1 (d3 x0 x1)))).trans ((e512 x1 (d3 x0 x1) x0) : (d4 (d3 x0 x1) (op x1 (d3 x0 x1)) (i1 x1 (d3 x0 x1))) = x0))
  have e532 : ∀ (x0 x1 : M), (d2 x0 x1) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e515 x0 x1).symm) : (d2 x0 x1) = (d2 (d3 (d5 x0 x1) x1) x1)).trans ((e223 (d5 x0 x1) x1) : (d2 (d3 (d5 x0 x1) x1) x1) = (d5 x0 x1)))
  have e544 : ∀ (x0 x1 : M), (d5 x0 (i1 x1 x0)) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (i1 x1 x0))) (e250 x1 x0).symm) : (d5 x0 (i1 x1 x0)) = (d5 (d3 (op x1 x0) (i1 x1 x0)) (i1 x1 x0))).trans ((e516 (op x1 x0) (i1 x1 x0)) : (d5 (d3 (op x1 x0) (i1 x1 x0)) (i1 x1 x0)) = (op x1 x0)))
  have e590 : ∀ (x0 x1 x2 : M), (d5 x0 (op x1 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((e532 x0 (op x1 x2)).symm : (d5 x0 (op x1 x2)) = (d2 x0 (op x1 x2))).trans ((e231 x0 x1 x2) : (d2 x0 (op x1 x2)) = (d1 x0 x1 x2)))
  have e2575 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (d1 x0 x1 x2))) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e590 x0 x1 x2).symm) : (op x0 (op (op x1 x0) (d1 x0 x1 x2))) = (op x0 (op (op x1 x0) (d5 x0 (op x1 x2))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e532 x0 (op x1 x2)).symm) : (op x0 (op (op x1 x0) (d5 x0 (op x1 x2)))) = (op x0 (op (op x1 x0) (d2 x0 (op x1 x2)))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e207 (op x1 x2) x0).symm) : (op x0 (op (op x1 x0) (d2 x0 (op x1 x2)))) = (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) x0))))).trans ((e14 x0 x1 x2) : (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) x0))) = x1))
  have e2576 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x0) (d1 x0 (op x0 x3) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (d1 x0 h x2)), (e2575 x0 h x2)⟩) (op (op (op x0 x3) x0) (d1 x0 (op x0 x3) x2)) x3 (e2575 x0 (op x0 x3) x2)
  have e2577 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (d1 x0 (op x0 x1) x2)) = x1 := fun x0 x1 x2 => ((e2576 x0 x2 x1) : (op (op (op x0 x1) x0) (d1 x0 (op x0 x1) x2)) = x1)
  have e2644 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (d5 x0 x2)) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op x0 x1) x0) h)) (e532 x0 x2).symm) : (op (op (op x0 x1) x0) (d5 x0 x2)) = (op (op (op x0 x1) x0) (d2 x0 x2))).trans ((congrArg (fun (h : M) => (op (op (op x0 x1) x0) h)) (e298 x0 (op x0 x1) x2).symm) : (op (op (op x0 x1) x0) (d2 x0 x2)) = (op (op (op x0 x1) x0) (d1 x0 (op x0 x1) (i2 x2 (op x0 x1)))))).trans ((e2577 x0 x1 (i2 x2 (op x0 x1))) : (op (op (op x0 x1) x0) (d1 x0 (op x0 x1) (i2 x2 (op x0 x1)))) = x1))
  have e2799 : ∀ (x0 x1 : M), (op (d5 x0 x0) (d5 x0 x1)) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e532 x0 x0).symm) : (op (d5 x0 x0) (d5 x0 x1)) = (op (d2 x0 x0) (d5 x0 x1))).trans ((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e207 x0 x0).symm) : (op (d2 x0 x0) (d5 x0 x1)) = (op (op (op x0 x0) x0) (d5 x0 x1)))).trans ((e2644 x0 x0 x1) : (op (op (op x0 x0) x0) (d5 x0 x1)) = x0))
  have e2855 : ∀ (x0 x1 : M), (op (d5 x0 x0) (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x0) h)) (e544 x0 x1).symm) : (op (d5 x0 x0) (op x1 x0)) = (op (d5 x0 x0) (d5 x0 (i1 x1 x0)))).trans ((e2799 x0 (i1 x1 x0)) : (op (d5 x0 x0) (d5 x0 (i1 x1 x0))) = x0))
  have e2932 : ∀ (x0 x1 : M), (op (d5 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x0) h)) (e15 x1 x0).symm) : (op (d5 x0 x0) x1) = (op (d5 x0 x0) (op (i1 x1 x0) x0))).trans ((e2855 x0 (i1 x1 x0)) : (op (d5 x0 x0) (op (i1 x1 x0) x0)) = x0))
  have e2979 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e17 (d5 x1 x1) x0).symm : x0 = (op (d5 x1 x1) (i2 x0 (d5 x1 x1)))).trans ((e2932 x1 (i2 x0 (d5 x1 x1))) : (op (d5 x1 x1) (i2 x0 (d5 x1 x1))) = x1))
  intro ua ub
  exact (e2979 ua ua).symm.trans (e2979 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x0 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x0 x2) x1) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x0 x2) x1) (op x1 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) (op x0 x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x0) (op x0 x0))))) (s2_3 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x2 x0) (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (op x1 (op (op x2 x1) (op (op (op x2 x0) x1) (op x1 x1)))) x0) (op x0 x0))))).trans ((s2_3 x0 x1 (op (op x2 x1) (op (op (op x2 x0) x1) (op x1 x1)))) : (op x0 (op (op x1 x0) (op (op (op x1 (op (op x2 x1) (op (op (op x2 x0) x1) (op x1 x1)))) x0) (op x0 x0)))) = x1))
    have s2_8 : c900 = c901 := ((((s2_7 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op (op c900 c910) (op c910 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c900 c910) (op c910 c910))))) s2_4) : (op c910 (op (op c900 c910) (op (op c900 c910) (op c910 c910)))) = (op c910 (op (op c901 c910) (op (op c900 c910) (op c910 c910)))))).trans ((s2_7 c910 c901 c900) : (op c910 (op (op c901 c910) (op (op c900 c910) (op c910 c910)))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) (op x0 x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x0) (op x0 x0))))) (s4_5 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x2 x0) (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (op x1 (op (op x2 x1) (op (op (op x2 x0) x1) (op x1 x1)))) x0) (op x0 x0))))).trans ((s4_5 x0 x1 (op (op x2 x1) (op (op (op x2 x0) x1) (op x1 x1)))) : (op x0 (op (op x1 x0) (op (op (op x1 (op (op x2 x1) (op (op (op x2 x0) x1) (op x1 x1)))) x0) (op x0 x0)))) = x1))
    have s4_16 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) (op x0 x0))))).trans ((s4_14 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) (op x0 x0)))) = x1))
    have s4_21 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))).trans ((s4_16 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))) = x1))
    have s4_28 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_21 (op x2 x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))).trans ((s4_21 x0 x2 (op (op x1 (op x2 x0)) x0)) : (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) = x2))
    exact (((s4_28 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_28 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c900) (op c900 c900)) = (op (op (op c910 c911) c901) (op c901 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) (op x0 x0)))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_20 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x0) (op x0 x0))))) (s6_10 x1 x2).symm) : (op x0 (op (op x1 x0) (op (op x2 x0) (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (op x1 (i2 x2 x1)) x0) (op x0 x0))))).trans ((s6_7 x0 x1 (i2 x2 x1)) : (op x0 (op (op x1 x0) (op (op (op x1 (i2 x2 x1)) x0) (op x0 x0)))) = x1))
    have s6_23 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) (op x0 x0))))).trans ((s6_20 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) (op x0 x0)))) = x1))
    have s6_29 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s6_8 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))).trans ((s6_23 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))) = x1))
    have s6_36 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_10 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))).trans ((s6_29 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))) = x2))
    exact (((s6_36 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_36 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) (i3 x3 x1 x2)) (op (i3 x3 x1 x2) (i3 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x0) (op x0 x0))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x0) (op x0 x0))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op (op x1 x2) x0) (op x0 x0)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op (op x1 x2) x0) (op x0 x0)) x1 x2) x0 (e6 x1 x2 (op (op (op x1 x2) x0) (op x0 x0)))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) (op x0 x0)))) = x1)
  have e15 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e16 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e17 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e20 : ∀ (x0 x1 x2 : M), (i3 (op (op (op x0 x1) x2) (op x2 x2)) x0 x1) = x2 := fun x0 x1 x2 => ((e7 x2 x0 x1) : (i3 (op (op (op x0 x1) x2) (op x2 x2)) x0 x1) = x2)
  have e30 : ∀ (x0 x1 : M), (i1 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (i2 x0 x1))) (e17 x1 x0).symm) : (i1 x0 (i2 x0 x1)) = (i1 (op x1 (i2 x0 x1)) (i2 x0 x1))).trans ((e16 x1 (i2 x0 x1)) : (i1 (op x1 (i2 x0 x1)) (i2 x0 x1)) = x1))
  have e35 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (i3 x3 x0 x1)) (op (i3 x3 x0 x1) (i3 x3 x0 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i3 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 x1) h) (op h h)), (e20 x0 x1 h)⟩) (op (op (op x0 x1) (i3 x3 x0 x1)) (op (i3 x3 x0 x1) (i3 x3 x0 x1))) x3 (e20 x0 x1 (i3 x3 x0 x1))
  obtain ⟨d1, e36⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x0) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x0) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e39 : ∀ (x0 x1 x2 : M), (d1 (i3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e36 (i3 x0 x1 x2) x1 x2) : (d1 (i3 x0 x1 x2) x1 x2) = (op (op (op x1 x2) (i3 x0 x1 x2)) (op (i3 x0 x1 x2) (i3 x0 x1 x2)))).trans ((e35 x1 x2 x0) : (op (op (op x1 x2) (i3 x0 x1 x2)) (op (i3 x0 x1 x2) (i3 x0 x1 x2))) = x0))
  have e40 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x1 x1)) (i1 x0 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op (op h x1) (op x1 x1)) (i1 x0 x2) x2)) (e15 x0 x2).symm) : (i3 (op (op x0 x1) (op x1 x1)) (i1 x0 x2) x2) = (i3 (op (op (op (i1 x0 x2) x2) x1) (op x1 x1)) (i1 x0 x2) x2)).trans ((e20 (i1 x0 x2) x2 x1) : (i3 (op (op (op (i1 x0 x2) x2) x1) (op x1 x1)) (i1 x0 x2) x2) = x1))
  have e53 : ∀ (x0 x2 x3 : M), (op (op x0 (i3 x3 (i1 x0 x2) x2)) (op (i3 x3 (i1 x0 x2) x2) (i3 x3 (i1 x0 x2) x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i3 h (i1 x0 x2) x2)) (fun (h : M) => ⟨(op (op x0 h) (op h h)), (e40 x0 h x2)⟩) (op (op x0 (i3 x3 (i1 x0 x2) x2)) (op (i3 x3 (i1 x0 x2) x2) (i3 x3 (i1 x0 x2) x2))) x3 (e40 x0 (i3 x3 (i1 x0 x2) x2) x2)
  obtain ⟨d2, e54⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 x0) (op x0 x0)) := ⟨fun x0 x1 => (op (op x1 x0) (op x0 x0)), fun x0 x1 => rfl⟩
  have e55 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d2 x1 x0) := fun x0 x1 => ((e54 x1 x0).symm : (op (op x0 x1) (op x1 x1)) = (d2 x1 x0))
  have e56 : ∀ (x0 x1 x2 : M), (i3 (d2 x0 x1) (i1 x1 x2) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (i1 x1 x2) x2)) (e54 x0 x1)) : (i3 (d2 x0 x1) (i1 x1 x2) x2) = (i3 (op (op x1 x0) (op x0 x0)) (i1 x1 x2) x2)).trans ((e40 x1 x0 x2) : (i3 (op (op x1 x0) (op x0 x0)) (i1 x1 x2) x2) = x0))
  have e57 : ∀ (x0 x1 x2 : M), (d2 (i3 x0 (i1 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((e54 (i3 x0 (i1 x1 x2) x2) x1) : (d2 (i3 x0 (i1 x1 x2) x2) x1) = (op (op x1 (i3 x0 (i1 x1 x2) x2)) (op (i3 x0 (i1 x1 x2) x2) (i3 x0 (i1 x1 x2) x2)))).trans ((e53 x1 x2 x0) : (op (op x1 (i3 x0 (i1 x1 x2) x2)) (op (i3 x0 (i1 x1 x2) x2) (i3 x0 (i1 x1 x2) x2))) = x0))
  have e65 : ∀ (x0 x1 x2 : M), (i3 (d2 x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (d2 x0 (op x1 x2)) h x2)) (e16 x1 x2).symm) : (i3 (d2 x0 (op x1 x2)) x1 x2) = (i3 (d2 x0 (op x1 x2)) (i1 (op x1 x2) x2) x2)).trans ((e56 x0 (op x1 x2) x2) : (i3 (d2 x0 (op x1 x2)) (i1 (op x1 x2) x2) x2) = x0))
  have e66 : ∀ (x0 x1 x2 : M), (i3 (d2 x0 x1) x2 (i2 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (d2 x0 x1) h (i2 x1 x2))) (e30 x1 x2).symm) : (i3 (d2 x0 x1) x2 (i2 x1 x2)) = (i3 (d2 x0 x1) (i1 x1 (i2 x1 x2)) (i2 x1 x2))).trans ((e56 x0 x1 (i2 x1 x2)) : (i3 (d2 x0 x1) (i1 x1 (i2 x1 x2)) (i2 x1 x2)) = x0))
  have e68 : ∀ (x1 x2 x3 : M), (i3 (d2 x3 x1) (i1 x1 x2) x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(i3 h (i1 x1 x2) x2), (e57 h x1 x2)⟩) (i3 (d2 x3 x1) (i1 x1 x2) x2) x3 (e57 (d2 x3 x1) x1 x2)
  obtain ⟨d3, e69⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i3 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (i3 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e71 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e69 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (i3 x0 (i1 x1 x0) x0) x1)).trans ((e57 x0 x1 x0) : (d2 (i3 x0 (i1 x1 x0) x0) x1) = x0))
  have e72 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e69 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (i3 (d2 x0 x1) (i1 x1 (d2 x0 x1)) (d2 x0 x1))).trans ((e68 x1 (d2 x0 x1) x0) : (i3 (d2 x0 x1) (i1 x1 (d2 x0 x1)) (d2 x0 x1)) = x0))
  have e83 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x1 (i1 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e15 x0 x1).symm) : (op x0 (op x1 x1)) = (op (op (i1 x0 x1) x1) (op x1 x1))).trans ((e55 (i1 x0 x1) x1) : (op (op (i1 x0 x1) x1) (op x1 x1)) = (d2 x1 (i1 x0 x1))))
  have e90 : ∀ (x0 x1 x2 : M), (d2 x0 (op x1 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((e39 (d2 x0 (op x1 x2)) x1 x2).symm : (d2 x0 (op x1 x2)) = (d1 (i3 (d2 x0 (op x1 x2)) x1 x2) x1 x2)).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e65 x0 x1 x2)) : (d1 (i3 (d2 x0 (op x1 x2)) x1 x2) x1 x2) = (d1 x0 x1 x2)))
  have e95 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i2 x2 x1)) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 (i2 x2 x1))) (e66 x0 x2 x1).symm) : (d1 x0 x1 (i2 x2 x1)) = (d1 (i3 (d2 x0 x2) x1 (i2 x2 x1)) x1 (i2 x2 x1))).trans ((e39 (d2 x0 x2) x1 (i2 x2 x1)) : (d1 (i3 (d2 x0 x2) x1 (i2 x2 x1)) x1 (i2 x2 x1)) = (d2 x0 x2)))
  have e110 : ∀ (x0 x1 : M), (d2 x0 (i1 (i1 x1 (op x0 x0)) x0)) = x1 := fun x0 x1 => (((e83 (i1 x1 (op x0 x0)) x0).symm : (d2 x0 (i1 (i1 x1 (op x0 x0)) x0)) = (op (i1 x1 (op x0 x0)) (op x0 x0))).trans ((e15 x1 (op x0 x0)) : (op (i1 x1 (op x0 x0)) (op x0 x0)) = x1))
  have e123 : ∀ (x0 x1 : M), (d3 x0 (i1 (i1 x0 (op x1 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (i1 (i1 x0 (op x1 x1)) x1))) (e110 x1 x0).symm) : (d3 x0 (i1 (i1 x0 (op x1 x1)) x1)) = (d3 (d2 x1 (i1 (i1 x0 (op x1 x1)) x1)) (i1 (i1 x0 (op x1 x1)) x1))).trans ((e72 x1 (i1 (i1 x0 (op x1 x1)) x1)) : (d3 (d2 x1 (i1 (i1 x0 (op x1 x1)) x1)) (i1 (i1 x0 (op x1 x1)) x1)) = x1))
  obtain ⟨d4, e127⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (i1 (i1 x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (i1 (i1 x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e129 : ∀ (x0 x1 : M), (d3 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 x0 h)) (e127 x1 x0)) : (d3 x0 (d4 x1 x0)) = (d3 x0 (i1 (i1 x0 (op x1 x1)) x1))).trans ((e123 x0 x1) : (d3 x0 (i1 (i1 x0 (op x1 x1)) x1)) = x1))
  have e134 : ∀ (x0 x1 : M), (d2 x0 (d4 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d4 x0 x1))) (e129 x1 x0).symm) : (d2 x0 (d4 x0 x1)) = (d2 (d3 x1 (d4 x0 x1)) (d4 x0 x1))).trans ((e71 x1 (d4 x0 x1)) : (d2 (d3 x1 (d4 x0 x1)) (d4 x0 x1)) = x1))
  have e753 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (d1 x0 x1 x2))) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e90 x0 x1 x2).symm) : (op x0 (op (op x1 x0) (d1 x0 x1 x2))) = (op x0 (op (op x1 x0) (d2 x0 (op x1 x2))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (d2 x0 h)))) (e16 (op x1 x2) x0).symm) : (op x0 (op (op x1 x0) (d2 x0 (op x1 x2)))) = (op x0 (op (op x1 x0) (d2 x0 (i1 (op (op x1 x2) x0) x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e83 (op (op x1 x2) x0) x0).symm) : (op x0 (op (op x1 x0) (d2 x0 (i1 (op (op x1 x2) x0) x0)))) = (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) (op x0 x0)))))).trans ((e14 x0 x1 x2) : (op x0 (op (op x1 x0) (op (op (op x1 x2) x0) (op x0 x0)))) = x1))
  obtain ⟨d7, e755⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (op (op x0 x1) (d1 x1 x0 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (d1 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e757 : ∀ (x0 x1 : M), (op x0 (d7 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e755 x1 x0)) : (op x0 (d7 x1 x0)) = (op x0 (op (op x1 x0) (d1 x0 x1 x1)))).trans ((e753 x0 x1 x1) : (op x0 (op (op x1 x0) (d1 x0 x1 x1))) = x1))
  have e768 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (d2 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e95 x0 x1 x2).symm) : (op x0 (op (op x1 x0) (d2 x0 x2))) = (op x0 (op (op x1 x0) (d1 x0 x1 (i2 x2 x1))))).trans ((e753 x0 x1 (i2 x2 x1)) : (op x0 (op (op x1 x0) (d1 x0 x1 (i2 x2 x1)))) = x1))
  have e871 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e134 x0 x2).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (d2 x0 (d4 x0 x2))))).trans ((e768 x0 x1 (d4 x0 x2)) : (op x0 (op (op x1 x0) (d2 x0 (d4 x0 x2)))) = x1))
  have e937 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e757 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (d7 x1 (op x2 x0))))).trans ((e871 x0 x2 (d7 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (d7 x1 (op x2 x0)))) = x2))
  intro ua ub
  exact (e937 ua ua ua).symm.trans (e937 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x0 x2) x1) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 x2) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 x2) (op x1 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s2_3 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) (op x0 x0))))).trans ((s2_3 x0 x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) : (op x0 (op (op x1 x0) (op (op x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) (op x0 x0)))) = x1))
    have s2_8 : c900 = c901 := ((((s2_7 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op c900 (op c910 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c900 (op c910 c910))))) s2_4) : (op c910 (op (op c900 c910) (op c900 (op c910 c910)))) = (op c910 (op (op c901 c910) (op c900 (op c910 c910)))))).trans ((s2_7 c910 c901 c900) : (op c910 (op (op c901 c910) (op c900 (op c910 c910)))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s4_5 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) (op x0 x0))))).trans ((s4_5 x0 x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) : (op x0 (op (op x1 x0) (op (op x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) (op x0 x0)))) = x1))
    have s4_16 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))).trans ((s4_14 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))) = x1))
    have s4_23 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_16 (op x2 x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))).trans ((s4_16 x0 x2 (op (op x1 (op x2 x0)) x0)) : (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) = x2))
    exact (((s4_23 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_23 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) (op c900 c900)) = (op (op c910 c911) (op c901 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_19 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s6_10 x1 x2).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (i2 x2 x1)) (op x0 x0))))).trans ((s6_7 x0 x1 (i2 x2 x1)) : (op x0 (op (op x1 x0) (op (op x1 (i2 x2 x1)) (op x0 x0)))) = x1))
    have s6_22 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s6_8 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))).trans ((s6_19 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))) = x1))
    have s6_29 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_10 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))).trans ((s6_22 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))) = x2))
    exact (((s6_29 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_29 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (op (i3 x3 x1 x2) (i3 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) (op x0 x0))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) (op x0 x0))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op x1 x2) (op x0 x0)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op x1 x2) (op x0 x0)) x1 x2) x0 (e6 x1 x2 (op (op x1 x2) (op x0 x0)))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1)
  have e15 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e16 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e17 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e20 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x2 x2)) x0 x1) = x2 := fun x0 x1 x2 => ((e7 x2 x0 x1) : (i3 (op (op x0 x1) (op x2 x2)) x0 x1) = x2)
  have e30 : ∀ (x0 x1 : M), (i1 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (i2 x0 x1))) (e17 x1 x0).symm) : (i1 x0 (i2 x0 x1)) = (i1 (op x1 (i2 x0 x1)) (i2 x0 x1))).trans ((e16 x1 (i2 x0 x1)) : (i1 (op x1 (i2 x0 x1)) (i2 x0 x1)) = x1))
  have e35 : ∀ (x0 x1 x3 : M), (op (op x0 x1) (op (i3 x3 x0 x1) (i3 x3 x0 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i3 h x0 x1)) (fun (h : M) => ⟨(op (op x0 x1) (op h h)), (e20 x0 x1 h)⟩) (op (op x0 x1) (op (i3 x3 x0 x1) (i3 x3 x0 x1))) x3 (e20 x0 x1 (i3 x3 x0 x1))
  obtain ⟨d1, e36⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 x2) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op x1 x2) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e37 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x2)) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e36 x2 x0 x1).symm : (op (op x0 x1) (op x2 x2)) = (d1 x2 x0 x1))
  have e39 : ∀ (x0 x1 x2 : M), (d1 (i3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e36 (i3 x0 x1 x2) x1 x2) : (d1 (i3 x0 x1 x2) x1 x2) = (op (op x1 x2) (op (i3 x0 x1 x2) (i3 x0 x1 x2)))).trans ((e35 x1 x2 x0) : (op (op x1 x2) (op (i3 x0 x1 x2) (i3 x0 x1 x2))) = x0))
  have e42 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x1)) (i1 x0 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h (op x1 x1)) (i1 x0 x2) x2)) (e15 x0 x2).symm) : (i3 (op x0 (op x1 x1)) (i1 x0 x2) x2) = (i3 (op (op (i1 x0 x2) x2) (op x1 x1)) (i1 x0 x2) x2)).trans ((e20 (i1 x0 x2) x2 x1) : (i3 (op (op (i1 x0 x2) x2) (op x1 x1)) (i1 x0 x2) x2) = x1))
  have e46 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x1)) = (d1 x1 (i1 x0 x2) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e15 x0 x2).symm) : (op x0 (op x1 x1)) = (op (op (i1 x0 x2) x2) (op x1 x1))).trans ((e37 (i1 x0 x2) x2 x1) : (op (op (i1 x0 x2) x2) (op x1 x1)) = (d1 x1 (i1 x0 x2) x2)))
  have e47 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) (op x0 x0)) = (op x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x0 x0))) (e37 x1 x2 x0).symm) : (i1 (d1 x0 x1 x2) (op x0 x0)) = (i1 (op (op x1 x2) (op x0 x0)) (op x0 x0))).trans ((e16 (op x1 x2) (op x0 x0)) : (i1 (op (op x1 x2) (op x0 x0)) (op x0 x0)) = (op x1 x2)))
  have e57 : ∀ (x0 x1 x2 x3 : M), (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x3) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i3 h (i1 (op x1 x2) x3) x3)) (e37 x1 x2 x0).symm) : (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x3) x3) = (i3 (op (op x1 x2) (op x0 x0)) (i1 (op x1 x2) x3) x3)).trans ((e42 (op x1 x2) x0 x3) : (i3 (op (op x1 x2) (op x0 x0)) (i1 (op x1 x2) x3) x3) = x0))
  have e66 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 (i1 x1 (op x0 x0)) x2) x2) = x1 := fun x0 x1 x2 => (((e46 (i1 x1 (op x0 x0)) x0 x2).symm : (d1 x0 (i1 (i1 x1 (op x0 x0)) x2) x2) = (op (i1 x1 (op x0 x0)) (op x0 x0))).trans ((e15 x1 (op x0 x0)) : (op (i1 x1 (op x0 x0)) (op x0 x0)) = x1))
  have e73 : ∀ (x0 x1 x2 x3 : M), (i3 (d1 x0 (i1 x1 x2) x2) (i1 x1 x3) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i3 h (i1 x1 x3) x3)) (e46 x1 x0 x2).symm) : (i3 (d1 x0 (i1 x1 x2) x2) (i1 x1 x3) x3) = (i3 (op x1 (op x0 x0)) (i1 x1 x3) x3)).trans ((e42 x1 x0 x3) : (i3 (op x1 (op x0 x0)) (i1 x1 x3) x3) = x0))
  obtain ⟨d2, e142⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (i1 (i1 x0 (op x1 x1)) x2) := ⟨fun x0 x1 x2 => (i1 (i1 x0 (op x1 x1)) x2), fun x0 x1 x2 => rfl⟩
  have e143 : ∀ (x0 x1 x2 : M), (i1 (i1 x0 (op x1 x1)) x2) = (d2 x0 x1 x2) := fun x0 x1 x2 => ((e142 x0 x1 x2).symm : (i1 (i1 x0 (op x1 x1)) x2) = (d2 x0 x1 x2))
  have e144 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 x1 x0 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 h x2)) (e142 x1 x0 x2)) : (d1 x0 (d2 x1 x0 x2) x2) = (d1 x0 (i1 (i1 x1 (op x0 x0)) x2) x2)).trans ((e66 x0 x1 x2) : (d1 x0 (i1 (i1 x1 (op x0 x0)) x2) x2) = x1))
  have e154 : ∀ (x0 x1 x2 : M), (i1 x0 (op x1 x1)) = (op (d2 x0 x1 x2) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x1 x1))) (e144 x1 x0 x2).symm) : (i1 x0 (op x1 x1)) = (i1 (d1 x1 (d2 x0 x1 x2) x2) (op x1 x1))).trans ((e47 x1 (d2 x0 x1 x2) x2) : (i1 (d1 x1 (d2 x0 x1 x2) x2) (op x1 x1)) = (op (d2 x0 x1 x2) x2)))
  have e160 : ∀ (x0 x1 x2 : M), (d2 x0 x1 (i2 (i1 x0 (op x1 x1)) x2)) = x2 := fun x0 x1 x2 => (((e143 x0 x1 (i2 (i1 x0 (op x1 x1)) x2)).symm : (d2 x0 x1 (i2 (i1 x0 (op x1 x1)) x2)) = (i1 (i1 x0 (op x1 x1)) (i2 (i1 x0 (op x1 x1)) x2))).trans ((e30 (i1 x0 (op x1 x1)) x2) : (i1 (i1 x0 (op x1 x1)) (i2 (i1 x0 (op x1 x1)) x2)) = x2))
  obtain ⟨d3, e301⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (i2 (i1 x1 (op x2 x2)) x0) := ⟨fun x0 x1 x2 => (i2 (i1 x1 (op x2 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e303 : ∀ (x0 x1 x2 : M), (d2 x0 x1 (d3 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 x0 x1 h)) (e301 x2 x0 x1)) : (d2 x0 x1 (d3 x2 x0 x1)) = (d2 x0 x1 (i2 (i1 x0 (op x1 x1)) x2))).trans ((e160 x0 x1 x2) : (d2 x0 x1 (i2 (i1 x0 (op x1 x1)) x2)) = x2))
  have e319 : ∀ (x0 x1 x2 : M), (i1 x0 (op x1 x1)) = (op x2 (d3 x2 x0 x1)) := fun x0 x1 x2 => (((e154 x0 x1 (d3 x2 x0 x1)) : (i1 x0 (op x1 x1)) = (op (d2 x0 x1 (d3 x2 x0 x1)) (d3 x2 x0 x1))).trans ((congrArg (fun (h : M) => (op h (d3 x2 x0 x1))) (e303 x0 x1 x2)) : (op (d2 x0 x1 (d3 x2 x0 x1)) (d3 x2 x0 x1)) = (op x2 (d3 x2 x0 x1))))
  have e371 : ∀ (x0 x1 x2 : M), (op x0 (d3 x0 (op x1 (op x2 x2)) x2)) = x1 := fun x0 x1 x2 => (((e319 (op x1 (op x2 x2)) x2 x0).symm : (op x0 (d3 x0 (op x1 (op x2 x2)) x2)) = (i1 (op x1 (op x2 x2)) (op x2 x2))).trans ((e16 x1 (op x2 x2)) : (i1 (op x1 (op x2 x2)) (op x2 x2)) = x1))
  have e558 : ∀ (x0 x2 x3 : M), (d3 x0 (op (op x0 x3) (op x2 x2)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d3 x0 (op h (op x2 x2)) x2), (e371 x0 h x2)⟩) (d3 x0 (op (op x0 x3) (op x2 x2)) x2) x3 (e371 x0 (op x0 x3) x2)
  obtain ⟨d5, e559⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 x1 (op x0 (op x0 x0)) x0) := ⟨fun x0 x1 => (d3 x1 (op x0 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e561 : ∀ (x0 x1 : M), (op x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e559 x1 x0)) : (op x0 (d5 x1 x0)) = (op x0 (d3 x0 (op x1 (op x1 x1)) x1))).trans ((e371 x0 x1 x1) : (op x0 (d3 x0 (op x1 (op x1 x1)) x1)) = x1))
  have e562 : ∀ (x0 x1 : M), (d5 (op x0 x1) x0) = x1 := fun x0 x1 => (((e559 (op x0 x1) x0) : (d5 (op x0 x1) x0) = (d3 x0 (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 x1))).trans ((e558 x0 (op x0 x1) x1) : (d3 x0 (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 x1)) = x1))
  have e571 : ∀ (x0 x1 : M), (i1 x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d5 x0 x1))) (e561 x1 x0).symm) : (i1 x0 (d5 x0 x1)) = (i1 (op x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e16 x1 (d5 x0 x1)) : (i1 (op x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e1034 : ∀ (x1 x2 x3 x4 : M), (d1 (i3 x4 (i1 x1 x3) x3) (i1 x1 x2) x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (i3 h (i1 x1 x3) x3)) (fun (h : M) => ⟨(d1 h (i1 x1 x2) x2), (e73 h x1 x2 x3)⟩) (d1 (i3 x4 (i1 x1 x3) x3) (i1 x1 x2) x2) x4 (e73 (i3 x4 (i1 x1 x3) x3) x1 x2 x3)
  obtain ⟨d6, e1035⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d1 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (d1 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e1036 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d6 x1 x0) := fun x0 x1 => (((e46 x0 x1 x1) : (op x0 (op x1 x1)) = (d1 x1 (i1 x0 x1) x1)).trans ((e1035 x1 x0).symm : (d1 x1 (i1 x0 x1) x1) = (d6 x1 x0)))
  have e1037 : ∀ (x0 x1 x2 : M), (i3 (d6 x0 x1) (i1 x1 x2) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (i1 x1 x2) x2)) (e1035 x0 x1)) : (i3 (d6 x0 x1) (i1 x1 x2) x2) = (i3 (d1 x0 (i1 x1 x0) x0) (i1 x1 x2) x2)).trans ((e73 x0 x1 x0 x2) : (i3 (d1 x0 (i1 x1 x0) x0) (i1 x1 x2) x2) = x0))
  have e1038 : ∀ (x0 x1 x2 : M), (d6 (i3 x0 (i1 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((e1035 (i3 x0 (i1 x1 x2) x2) x1) : (d6 (i3 x0 (i1 x1 x2) x2) x1) = (d1 (i3 x0 (i1 x1 x2) x2) (i1 x1 (i3 x0 (i1 x1 x2) x2)) (i3 x0 (i1 x1 x2) x2))).trans ((e1034 x1 (i3 x0 (i1 x1 x2) x2) x2 x0) : (d1 (i3 x0 (i1 x1 x2) x2) (i1 x1 (i3 x0 (i1 x1 x2) x2)) (i3 x0 (i1 x1 x2) x2)) = x0))
  have e1051 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x1 x2) x2) = (d6 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (i1 x1 x2) x2)) (e1037 x0 x1 x2).symm) : (d1 x0 (i1 x1 x2) x2) = (d1 (i3 (d6 x0 x1) (i1 x1 x2) x2) (i1 x1 x2) x2)).trans ((e39 (d6 x0 x1) (i1 x1 x2) x2) : (d1 (i3 (d6 x0 x1) (i1 x1 x2) x2) (i1 x1 x2) x2) = (d6 x0 x1)))
  have e1064 : ∀ (x1 x2 x3 : M), (i3 (d6 x3 x1) (i1 x1 x2) x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d6 h x1)) (fun (h : M) => ⟨(i3 h (i1 x1 x2) x2), (e1038 h x1 x2)⟩) (i3 (d6 x3 x1) (i1 x1 x2) x2) x3 (e1038 (d6 x3 x1) x1 x2)
  obtain ⟨d7, e1065⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (i3 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (i3 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e1067 : ∀ (x0 x1 : M), (d6 (d7 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h x1)) (e1065 x0 x1)) : (d6 (d7 x0 x1) x1) = (d6 (i3 x0 (i1 x1 x0) x0) x1)).trans ((e1038 x0 x1 x0) : (d6 (i3 x0 (i1 x1 x0) x0) x1) = x0))
  have e1068 : ∀ (x0 x1 : M), (d7 (d6 x0 x1) x1) = x0 := fun x0 x1 => (((e1065 (d6 x0 x1) x1) : (d7 (d6 x0 x1) x1) = (i3 (d6 x0 x1) (i1 x1 (d6 x0 x1)) (d6 x0 x1))).trans ((e1064 x1 (d6 x0 x1) x0) : (i3 (d6 x0 x1) (i1 x1 (d6 x0 x1)) (d6 x0 x1)) = x0))
  have e1080 : ∀ (x0 x1 x2 : M), (d6 x0 (op x1 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d6 h (op x1 x2))) (e57 x0 x1 x2 x0).symm) : (d6 x0 (op x1 x2)) = (d6 (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x0) x0) (op x1 x2))).trans ((e1038 (d1 x0 x1 x2) (op x1 x2) x0) : (d6 (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x0) x0) (op x1 x2)) = (d1 x0 x1 x2)))
  have e1084 : ∀ (x0 x1 : M), (d6 x0 (i1 x1 (op x0 x0))) = x1 := fun x0 x1 => (((e1036 (i1 x1 (op x0 x0)) x0).symm : (d6 x0 (i1 x1 (op x0 x0))) = (op (i1 x1 (op x0 x0)) (op x0 x0))).trans ((e15 x1 (op x0 x0)) : (op (i1 x1 (op x0 x0)) (op x0 x0)) = x1))
  have e1091 : ∀ (x0 x1 : M), (op x0 x0) = (d5 (d6 x0 x1) x1) := fun x0 x1 => (((e562 x1 (op x0 x0)).symm : (op x0 x0) = (d5 (op x1 (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (d5 h x1)) (e1036 x1 x0)) : (d5 (op x1 (op x0 x0)) x1) = (d5 (d6 x0 x1) x1)))
  have e1136 : ∀ (x0 x1 : M), (d7 x0 (i1 x0 (op x1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d7 h (i1 x0 (op x1 x1)))) (e1084 x1 x0).symm) : (d7 x0 (i1 x0 (op x1 x1))) = (d7 (d6 x1 (i1 x0 (op x1 x1))) (i1 x0 (op x1 x1)))).trans ((e1068 x1 (i1 x0 (op x1 x1))) : (d7 (d6 x1 (i1 x0 (op x1 x1))) (i1 x0 (op x1 x1))) = x1))
  have e1173 : ∀ (x0 x1 x2 : M), (op x0 (d5 (d6 x1 x2) x2)) = (d6 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e1091 x1 x2).symm) : (op x0 (d5 (d6 x1 x2) x2)) = (op x0 (op x1 x1))).trans ((e1036 x0 x1) : (op x0 (op x1 x1)) = (d6 x1 x0)))
  have e1180 : ∀ (x0 x1 x2 : M), (d7 x0 (op (d2 x0 x1 x2) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d7 x0 h)) (e154 x0 x1 x2).symm) : (d7 x0 (op (d2 x0 x1 x2) x2)) = (d7 x0 (i1 x0 (op x1 x1)))).trans ((e1136 x0 x1) : (d7 x0 (i1 x0 (op x1 x1))) = x1))
  have e1193 : ∀ (x0 x1 x2 : M), (d7 x0 (i1 x0 (d5 (d6 x1 x2) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d7 x0 (i1 x0 h))) (e1091 x1 x2).symm) : (d7 x0 (i1 x0 (d5 (d6 x1 x2) x2))) = (d7 x0 (i1 x0 (op x1 x1)))).trans ((e1136 x0 x1) : (d7 x0 (i1 x0 (op x1 x1))) = x1))
  have e1251 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d5 x2 x1)) = (d6 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 h (d5 x2 x1))) (e571 x2 x1).symm) : (d1 x0 x1 (d5 x2 x1)) = (d1 x0 (i1 x2 (d5 x2 x1)) (d5 x2 x1))).trans ((e1051 x0 x2 (d5 x2 x1)) : (d1 x0 (i1 x2 (d5 x2 x1)) (d5 x2 x1)) = (d6 x0 x2)))
  obtain ⟨d8, e1341⟩ : ∃ d8 : M → M → M, ∀ (x0 x1 : M), (d8 x0 x1) = (op (d2 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (d2 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e1343 : ∀ (x0 x1 : M), (d7 x0 (d8 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d7 x0 h)) (e1341 x1 x0)) : (d7 x0 (d8 x1 x0)) = (d7 x0 (op (d2 x0 x1 x1) x1))).trans ((e1180 x0 x1 x1) : (d7 x0 (op (d2 x0 x1 x1) x1)) = x1))
  have e1352 : ∀ (x0 x1 : M), (d6 x0 (d8 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h (d8 x0 x1))) (e1343 x1 x0).symm) : (d6 x0 (d8 x0 x1)) = (d6 (d7 x1 (d8 x0 x1)) (d8 x0 x1))).trans ((e1067 x1 (d8 x0 x1)) : (d6 (d7 x1 (d8 x0 x1)) (d8 x0 x1)) = x1))
  have e1527 : ∀ (x0 x2 x3 : M), (d5 (d6 (d7 x0 (i1 x0 x3)) x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d7 x0 (i1 x0 h))) (fun (h : M) => ⟨(d5 (d6 h x2) x2), (e1193 x0 h x2)⟩) (d5 (d6 (d7 x0 (i1 x0 x3)) x2) x2) x3 (e1193 x0 (d7 x0 (i1 x0 x3)) x2)
  obtain ⟨d9, e1528⟩ : ∃ d9 : M → M, ∀ (x0 : M), (d9 x0) = (d5 (d6 x0 x0) x0) := ⟨fun x0 => (d5 (d6 x0 x0) x0), fun x0 => rfl⟩
  have e1529 : ∀ (x0 : M), (op x0 x0) = (d9 x0) := fun x0 => (((e1091 x0 x0) : (op x0 x0) = (d5 (d6 x0 x0) x0)).trans ((e1528 x0).symm : (d5 (d6 x0 x0) x0) = (d9 x0)))
  have e1530 : ∀ (x0 x1 : M), (d7 x0 (i1 x0 (d9 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d7 x0 (i1 x0 h))) (e1528 x1)) : (d7 x0 (i1 x0 (d9 x1))) = (d7 x0 (i1 x0 (d5 (d6 x1 x1) x1)))).trans ((e1193 x0 x1 x1) : (d7 x0 (i1 x0 (d5 (d6 x1 x1) x1))) = x1))
  have e1531 : ∀ (x0 x1 : M), (d9 (d7 x0 (i1 x0 x1))) = x1 := fun x0 x1 => (((e1528 (d7 x0 (i1 x0 x1))) : (d9 (d7 x0 (i1 x0 x1))) = (d5 (d6 (d7 x0 (i1 x0 x1)) (d7 x0 (i1 x0 x1))) (d7 x0 (i1 x0 x1)))).trans ((e1527 x0 (d7 x0 (i1 x0 x1)) x1) : (d5 (d6 (d7 x0 (i1 x0 x1)) (d7 x0 (i1 x0 x1))) (d7 x0 (i1 x0 x1))) = x1))
  have e1540 : ∀ (x0 : M), (i1 (d9 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e1529 x0).symm) : (i1 (d9 x0) x0) = (i1 (op x0 x0) x0)).trans ((e16 x0 x0) : (i1 (op x0 x0) x0) = x0))
  have e1541 : ∀ (x0 : M), (d5 (d9 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d5 h x0)) (e1529 x0).symm) : (d5 (d9 x0) x0) = (d5 (op x0 x0) x0)).trans ((e562 x0 x0) : (d5 (op x0 x0) x0) = x0))
  have e1550 : ∀ (x0 x1 : M), (d7 (op x0 (d9 x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d7 (op x0 (d9 x1)) h)) (e16 x0 (d9 x1)).symm) : (d7 (op x0 (d9 x1)) x0) = (d7 (op x0 (d9 x1)) (i1 (op x0 (d9 x1)) (d9 x1)))).trans ((e1530 (op x0 (d9 x1)) x1) : (d7 (op x0 (d9 x1)) (i1 (op x0 (d9 x1)) (d9 x1))) = x1))
  have e1559 : ∀ (x0 x2 : M), (d7 x0 (i1 x0 (d9 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d9 h)) (fun (h : M) => ⟨(d7 x0 (i1 x0 h)), (e1531 x0 h)⟩) (d7 x0 (i1 x0 (d9 x2))) x2 (e1531 x0 (d9 x2))
  obtain ⟨d10, e1560⟩ : ∃ d10 : M → M, ∀ (x0 : M), (d10 x0) = (d7 x0 (i1 x0 x0)) := ⟨fun x0 => (d7 x0 (i1 x0 x0)), fun x0 => rfl⟩
  have e1563 : ∀ (x0 : M), (d10 (d9 x0)) = x0 := fun x0 => (((e1560 (d9 x0)) : (d10 (d9 x0)) = (d7 (d9 x0) (i1 (d9 x0) (d9 x0)))).trans ((e1559 (d9 x0) x0) : (d7 (d9 x0) (i1 (d9 x0) (d9 x0))) = x0))
  have e1589 : ∀ (x0 : M), (d9 (d7 (d9 x0) x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d9 (d7 (d9 x0) h))) (e1540 x0).symm) : (d9 (d7 (d9 x0) x0)) = (d9 (d7 (d9 x0) (i1 (d9 x0) x0)))).trans ((e1531 (d9 x0) x0) : (d9 (d7 (d9 x0) (i1 (d9 x0) x0))) = x0))
  have e1621 : ∀ (x0 : M), (d7 (d9 x0) x0) = (d10 x0) := fun x0 => (((e1563 (d7 (d9 x0) x0)).symm : (d7 (d9 x0) x0) = (d10 (d9 (d7 (d9 x0) x0)))).trans ((congrArg (fun (h : M) => (d10 h)) (e1589 x0)) : (d10 (d9 (d7 (d9 x0) x0))) = (d10 x0)))
  have e1630 : ∀ (x0 : M), (d6 (d10 x0) x0) = (d9 x0) := fun x0 => (((congrArg (fun (h : M) => (d6 h x0)) (e1621 x0).symm) : (d6 (d10 x0) x0) = (d6 (d7 (d9 x0) x0) x0)).trans ((e1067 (d9 x0) x0) : (d6 (d7 (d9 x0) x0) x0) = (d9 x0)))
  have e1637 : ∀ (x0 x1 : M), (d1 (d10 (op x0 x1)) x0 x1) = (d9 (op x0 x1)) := fun x0 x1 => (((e1080 (d10 (op x0 x1)) x0 x1).symm : (d1 (d10 (op x0 x1)) x0 x1) = (d6 (d10 (op x0 x1)) (op x0 x1))).trans ((e1630 (op x0 x1)) : (d6 (d10 (op x0 x1)) (op x0 x1)) = (d9 (op x0 x1))))
  have e1638 : ∀ (x0 x1 : M), (d6 (d10 x0) x1) = (op x1 x0) := fun x0 x1 => ((((e1173 x1 (d10 x0) x0).symm : (d6 (d10 x0) x1) = (op x1 (d5 (d6 (d10 x0) x0) x0))).trans ((congrArg (fun (h : M) => (op x1 (d5 h x0))) (e1630 x0)) : (op x1 (d5 (d6 (d10 x0) x0) x0)) = (op x1 (d5 (d9 x0) x0)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e1541 x0)) : (op x1 (d5 (d9 x0) x0)) = (op x1 x0)))
  have e1648 : ∀ (x0 x1 : M), (op x0 (d9 x1)) = (d6 x1 x0) := fun x0 x1 => (((e1067 (op x0 (d9 x1)) x0).symm : (op x0 (d9 x1)) = (d6 (d7 (op x0 (d9 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d6 h x0)) (e1550 x0 x1)) : (d6 (d7 (op x0 (d9 x1)) x0) x0) = (d6 x1 x0)))
  have e1702 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d1 (d10 x2) x0 x1) := fun x0 x1 x2 => (((e1638 x2 (op x0 x1)).symm : (op (op x0 x1) x2) = (d6 (d10 x2) (op x0 x1))).trans ((e1080 (d10 x2) x0 x1) : (d6 (d10 x2) (op x0 x1)) = (d1 (d10 x2) x0 x1)))
  have e2008 : ∀ (x0 x1 x2 : M), (op x0 (d1 (d10 (d1 x0 x1 x2)) x1 x0)) = x1 := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (op x0 h)) (e1702 x1 x0 (d1 x0 x1 x2)).symm) : (op x0 (d1 (d10 (d1 x0 x1 x2)) x1 x0)) = (op x0 (op (op x1 x0) (d1 x0 x1 x2)))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (d1 h x1 x2)))) (e1563 x0).symm) : (op x0 (op (op x1 x0) (d1 x0 x1 x2))) = (op x0 (op (op x1 x0) (d1 (d10 (d9 x0)) x1 x2))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e1702 x1 x2 (d9 x0)).symm) : (op x0 (op (op x1 x0) (d1 (d10 (d9 x0)) x1 x2))) = (op x0 (op (op x1 x0) (op (op x1 x2) (d9 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op x1 x2) h)))) (e1529 x0).symm) : (op x0 (op (op x1 x0) (op (op x1 x2) (d9 x0)))) = (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))))).trans ((e14 x0 x1 x2) : (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1))
  have e2019 : ∀ (x0 x1 x2 : M), (op x0 (d1 (d10 (d6 x0 x1)) x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (d1 (d10 h) x2 x0))) (e1251 x0 x2 x1).symm) : (op x0 (d1 (d10 (d6 x0 x1)) x2 x0)) = (op x0 (d1 (d10 (d1 x0 x2 (d5 x1 x2))) x2 x0))).trans ((e2008 x0 x2 (d5 x1 x2)) : (op x0 (d1 (d10 (d1 x0 x2 (d5 x1 x2))) x2 x0)) = x2))
  have e2066 : ∀ (x0 x1 x2 : M), (op x0 (d1 (d10 x1) x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (d1 (d10 h) x2 x0))) (e1352 x0 x1).symm) : (op x0 (d1 (d10 x1) x2 x0)) = (op x0 (d1 (d10 (d6 x0 (d8 x0 x1))) x2 x0))).trans ((e2019 x0 (d8 x0 x1) x2) : (op x0 (d1 (d10 (d6 x0 (d8 x0 x1))) x2 x0)) = x2))
  have e2097 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (d1 h x2 x0))) (e1563 x1).symm) : (op x0 (d1 x1 x2 x0)) = (op x0 (d1 (d10 (d9 x1)) x2 x0))).trans ((e2066 x0 (d9 x1) x2) : (op x0 (d1 (d10 (d9 x1)) x2 x0)) = x2))
  have e2107 : ∀ (x0 x1 : M), (d6 (op x0 x1) x1) = x0 := fun x0 x1 => ((((e1648 x1 (op x0 x1)).symm : (d6 (op x0 x1) x1) = (op x1 (d9 (op x0 x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e1637 x0 x1).symm) : (op x1 (d9 (op x0 x1))) = (op x1 (d1 (d10 (op x0 x1)) x0 x1)))).trans ((e2066 x1 (op x0 x1) x0) : (op x1 (d1 (d10 (op x0 x1)) x0 x1)) = x0))
  have e2138 : ∀ (x0 x1 : M), (op x0 x1) = (d7 x0 x1) := fun x0 x1 => (((e1068 (op x0 x1) x1).symm : (op x0 x1) = (d7 (d6 (op x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d7 h x1)) (e2107 x0 x1)) : (d7 (d6 (op x0 x1) x1) x1) = (d7 x0 x1)))
  have e2335 : ∀ (x0 x1 x2 : M), (d7 x0 (d1 x1 x2 x0)) = x2 := fun x0 x1 x2 => (((e2138 x0 (d1 x1 x2 x0)).symm : (d7 x0 (d1 x1 x2 x0)) = (op x0 (d1 x1 x2 x0))).trans ((e2097 x0 x1 x2) : (op x0 (d1 x1 x2 x0)) = x2))
  have e2338 : ∀ (x0 x1 x2 : M), (d7 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d7 x0 h)) (e39 x1 x2 x0).symm) : (d7 x0 x1) = (d7 x0 (d1 (i3 x1 x2 x0) x2 x0))).trans ((e2335 x0 (i3 x1 x2 x0) x2) : (d7 x0 (d1 (i3 x1 x2 x0) x2 x0)) = x2))
  intro ua ub
  exact (e2338 ua ua ua).symm.trans (e2338 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 x2) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

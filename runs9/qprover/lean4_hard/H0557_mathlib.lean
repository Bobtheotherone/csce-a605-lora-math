import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) (op x2 x1)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) (op x2 x1)) (op x1 x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x0) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c910) (op c900 c910)) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c910) (op c900 c910)) h) c910) c910)) s2_4) : (op (op (op (op (op c910 c910) (op c900 c910)) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 c910) (op c900 c910)) (op c910 c901)) c910) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op (op c910 c910) (op c900 c910)) (op c910 c901)) c910) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c910) (op c900 c910)) = (op (op c910 c910) (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x0) x0) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s6_27 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x1) (op x0 x2)) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x0) h) (op x0 x2)) x0) x0)) (s6_7 x0 x0 x1).symm) : (op (op (op (op (op x0 x0) x1) (op x0 x2)) x0) x0) = (op (op (op (op (op x0 x0) (op (op (op (op (op x0 x0) (op x0 x0)) (op x0 x1)) x0) x0)) (op x0 x2)) x0) x0)).trans ((s6_7 x0 (op (op (op (op x0 x0) (op x0 x0)) (op x0 x1)) x0) x2) : (op (op (op (op (op x0 x0) (op (op (op (op (op x0 x0) (op x0 x0)) (op x0 x1)) x0) x0)) (op x0 x2)) x0) x0) = x2))
    have s6_28 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) x1)) (s6_8 (op x1 x1) x0).symm) : (op (op (op x0 (op x1 x2)) x1) x1) = (op (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (op x1 x2)) x1) x1)).trans ((s6_27 x1 (i1 x0 (op x1 x1)) x2) : (op (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (op x1 x2)) x1) x1) = x2))
    have s6_40 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s6_28 x0 (op x1 x2) x0).symm) : (op (op x0 x1) x1) = (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1)).trans ((s6_28 (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1 x2) : (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1) = x2))
    exact (((s6_40 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s6_40 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 x1) (op (i3 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x1) (op x0 x1))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x1) (op x0 x1))) (fun a b h => j6 x1 a b h) x2)⟩
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op (op c900 c900) (op c911 c900)) (op c900 c910)) = (op (op (op c901 c901) (op c911 c901)) (op c901 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x0) x0) = x2)
    have s8_10 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s8_11 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
    have s8_14 : ∀ (x0 x1 : M), (op (op x0 x0) (op (i3 x1 x0) x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 x0) (op (i3 x1 x0) x0)) = x1)
    have s8_18 : ∀ (x0 x1 : M), (op (i3 x0 x1) x1) = (i1 x0 (op x1 x1)) := fun x0 x1 => (((s8_11 (op x1 x1) (op (i3 x0 x1) x1)).symm : (op (i3 x0 x1) x1) = (i1 (op (op x1 x1) (op (i3 x0 x1) x1)) (op x1 x1))).trans ((congrArg (fun (h : M) => (i1 h (op x1 x1))) (s8_14 x1 x0)) : (i1 (op (op x1 x1) (op (i3 x0 x1) x1)) (op x1 x1)) = (i1 x0 (op x1 x1))))
    have s8_36 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) x1) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) x1)) (s8_10 (op x1 x1) x0).symm) : (op (op (op x0 (op x1 x2)) x1) x1) = (op (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (op x1 x2)) x1) x1)).trans ((congrArg (fun (h : M) => (op (op (op (op (op x1 x1) h) (op x1 x2)) x1) x1)) (s8_18 x0 x1).symm) : (op (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (op x1 x2)) x1) x1) = (op (op (op (op (op x1 x1) (op (i3 x0 x1) x1)) (op x1 x2)) x1) x1))).trans ((s8_9 x1 (i3 x0 x1) x2) : (op (op (op (op (op x1 x1) (op (i3 x0 x1) x1)) (op x1 x2)) x1) x1) = x2))
    have s8_49 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s8_36 x0 (op x1 x2) x0).symm) : (op (op x0 x1) x1) = (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1)).trans ((s8_36 (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1 x2) : (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1) = x2))
    exact (((s8_49 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s8_49 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op (i4 x3 x1 x2) (i4 x3 x1 x2)) (op x2 (i4 x3 x1 x2))) (op (i4 x3 x1 x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x0) (op x2 x0)) (op x0 x1))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x0) (op x2 x0)) (op x0 x1))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e9 : ∀ (x0 x1 x2 : M), (i4 (op (op (op x0 x0) (op x2 x0)) (op x0 x1)) x1 x2) = x0 := fun x0 x1 x2 => j8 x1 x2 (i4 (op (op (op x0 x0) (op x2 x0)) (op x0 x1)) x1 x2) x0 (e8 x1 x2 (op (op (op x0 x0) (op x2 x0)) (op x0 x1)))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x0) x0) = x2)
  have e15 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e16 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e19 : ∀ (x0 x1 : M), (op (op x0 x0) (op (i3 x1 x0) x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 x0) (op (i3 x1 x0) x0)) = x1)
  have e22 : ∀ (x0 x1 x2 : M), (i4 (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x2 x1) = x0 := fun x0 x1 x2 => ((e9 x0 x2 x1) : (i4 (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x2 x1) = x0)
  obtain ⟨d1, e30⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (op x0 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e31 : ∀ (x0 x1 : M), (op (op x0 x0) (op x1 x0)) = (d1 x0 x1) := fun x0 x1 => ((e30 x0 x1).symm : (op (op x0 x0) (op x1 x0)) = (d1 x0 x1))
  have e38 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) (op x0 x0)) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op x0 x0))) (e31 x0 x1).symm) : (i1 (d1 x0 x1) (op x0 x0)) = (i1 (op (op x0 x0) (op x1 x0)) (op x0 x0))).trans ((e16 (op x0 x0) (op x1 x0)) : (i1 (op (op x0 x0) (op x1 x0)) (op x0 x0)) = (op x1 x0)))
  have e41 : ∀ (x0 x1 : M), (d1 x0 (i3 x1 x0)) = x1 := fun x0 x1 => (((e31 x0 (i3 x1 x0)).symm : (d1 x0 (i3 x1 x0)) = (op (op x0 x0) (op (i3 x1 x0) x0))).trans ((e19 x0 x1) : (op (op x0 x0) (op (i3 x1 x0) x0)) = x1))
  have e51 : ∀ (x0 x1 : M), (op (i3 x0 x1) x1) = (i1 x0 (op x1 x1)) := fun x0 x1 => (((e38 x1 (i3 x0 x1)).symm : (op (i3 x0 x1) x1) = (i1 (d1 x1 (i3 x0 x1)) (op x1 x1))).trans ((congrArg (fun (h : M) => (i1 h (op x1 x1))) (e41 x1 x0)) : (i1 (d1 x1 (i3 x0 x1)) (op x1 x1)) = (i1 x0 (op x1 x1))))
  have e52 : ∀ (x0 x1 : M), (i1 (i1 x0 (op x1 x1)) (i3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (i3 x0 x1))) (e51 x0 x1).symm) : (i1 (i1 x0 (op x1 x1)) (i3 x0 x1)) = (i1 (op (i3 x0 x1) x1) (i3 x0 x1))).trans ((e16 (i3 x0 x1) x1) : (i1 (op (i3 x0 x1) x1) (i3 x0 x1)) = x1))
  have e53 : ∀ (x0 x1 : M), (i1 x0 (i3 (op (op x1 x1) x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (i3 (op (op x1 x1) x0) x1))) (e16 (op x1 x1) x0).symm) : (i1 x0 (i3 (op (op x1 x1) x0) x1)) = (i1 (i1 (op (op x1 x1) x0) (op x1 x1)) (i3 (op (op x1 x1) x0) x1))).trans ((e52 (op (op x1 x1) x0) x1) : (i1 (i1 (op (op x1 x1) x0) (op x1 x1)) (i3 (op (op x1 x1) x0) x1)) = x1))
  have e56 : ∀ (x0 x2 : M), (i3 (op (op (i1 x0 x2) (i1 x0 x2)) x0) (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(i3 (op (op h h) x0) h), (e53 x0 h)⟩) (i3 (op (op (i1 x0 x2) (i1 x0 x2)) x0) (i1 x0 x2)) x2 (e53 x0 (i1 x0 x2))
  obtain ⟨d2, e57⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i3 (op (op x0 x0) x1) x0) := ⟨fun x0 x1 => (i3 (op (op x0 x0) x1) x0), fun x0 x1 => rfl⟩
  have e58 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x0) = (d2 x0 x1) := fun x0 x1 => ((e57 x0 x1).symm : (i3 (op (op x0 x0) x1) x0) = (d2 x0 x1))
  have e60 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e57 (i1 x0 x1) x0) : (d2 (i1 x0 x1) x0) = (i3 (op (op (i1 x0 x1) (i1 x0 x1)) x0) (i1 x0 x1))).trans ((e56 x0 x1) : (i3 (op (op (i1 x0 x1) (i1 x0 x1)) x0) (i1 x0 x1)) = x1))
  have e66 : ∀ (x0 x1 : M), (d2 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e16 x1 x0).symm) : (d2 x0 (op x1 x0)) = (d2 (i1 (op x1 x0) x1) (op x1 x0))).trans ((e60 (op x1 x0) x1) : (d2 (i1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e70 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 x0 (d2 x0 x1)) := fun x0 x1 => (((e41 x0 (op (op x0 x0) x1)).symm : (op (op x0 x0) x1) = (d1 x0 (i3 (op (op x0 x0) x1) x0))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e58 x0 x1)) : (d1 x0 (i3 (op (op x0 x0) x1) x0)) = (d1 x0 (d2 x0 x1))))
  have e156 : ∀ (x0 x1 x2 : M), (i4 (op (d1 x0 x1) (op x0 x2)) x2 x1) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i4 (op (d1 x0 h) (op x0 x2)) x2 x1)) (e66 x0 x1).symm) : (i4 (op (d1 x0 x1) (op x0 x2)) x2 x1) = (i4 (op (d1 x0 (d2 x0 (op x1 x0))) (op x0 x2)) x2 x1)).trans ((congrArg (fun (h : M) => (i4 (op h (op x0 x2)) x2 x1)) (e70 x0 (op x1 x0)).symm) : (i4 (op (d1 x0 (d2 x0 (op x1 x0))) (op x0 x2)) x2 x1) = (i4 (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x2 x1))).trans ((e22 x0 x1 x2) : (i4 (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x2 x1) = x0))
  obtain ⟨d3, e158⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (d1 x0 x1) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (d1 x0 x1) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e159 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (op x0 x2)) = (d3 x0 x1 x2) := fun x0 x1 x2 => ((e158 x0 x1 x2).symm : (op (d1 x0 x1) (op x0 x2)) = (d3 x0 x1 x2))
  have e160 : ∀ (x0 x1 x2 : M), (i4 (d3 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h x2 x1)) (e158 x0 x1 x2)) : (i4 (d3 x0 x1 x2) x2 x1) = (i4 (op (d1 x0 x1) (op x0 x2)) x2 x1)).trans ((e156 x0 x1 x2) : (i4 (op (d1 x0 x1) (op x0 x2)) x2 x1) = x0))
  have e163 : ∀ (x0 x1 x2 : M), (i4 (op (d1 x0 x1) x2) (i1 x2 x0) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op (d1 x0 x1) h) (i1 x2 x0) x1)) (e15 x0 x2).symm) : (i4 (op (d1 x0 x1) x2) (i1 x2 x0) x1) = (i4 (op (d1 x0 x1) (op x0 (i1 x2 x0))) (i1 x2 x0) x1)).trans ((e156 x0 x1 (i1 x2 x0)) : (i4 (op (d1 x0 x1) (op x0 (i1 x2 x0))) (i1 x2 x0) x1) = x0))
  have e180 : ∀ (x0 x1 x2 : M), (d3 x0 (i3 x1 x0) x2) = (op x1 (op x0 x2)) := fun x0 x1 x2 => (((e159 x0 (i3 x1 x0) x2).symm : (d3 x0 (i3 x1 x0) x2) = (op (d1 x0 (i3 x1 x0)) (op x0 x2))).trans ((congrArg (fun (h : M) => (op h (op x0 x2))) (e41 x0 x1)) : (op (d1 x0 (i3 x1 x0)) (op x0 x2)) = (op x1 (op x0 x2))))
  have e196 : ∀ (x0 x1 x2 : M), (i4 x0 (i1 (i1 x0 (d1 x1 x2)) x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h (i1 (i1 x0 (d1 x1 x2)) x1) x2)) (e15 (d1 x1 x2) x0).symm) : (i4 x0 (i1 (i1 x0 (d1 x1 x2)) x1) x2) = (i4 (op (d1 x1 x2) (i1 x0 (d1 x1 x2))) (i1 (i1 x0 (d1 x1 x2)) x1) x2)).trans ((e163 x1 x2 (i1 x0 (d1 x1 x2))) : (i4 (op (d1 x1 x2) (i1 x0 (d1 x1 x2))) (i1 (i1 x0 (d1 x1 x2)) x1) x2) = x1))
  have e248 : ∀ (x0 x1 x2 : M), (i4 x0 (i1 (i1 x0 x1) x2) (i3 x1 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 x0 (i1 (i1 x0 h) x2) (i3 x1 x2))) (e41 x2 x1).symm) : (i4 x0 (i1 (i1 x0 x1) x2) (i3 x1 x2)) = (i4 x0 (i1 (i1 x0 (d1 x2 (i3 x1 x2))) x2) (i3 x1 x2))).trans ((e196 x0 x2 (i3 x1 x2)) : (i4 x0 (i1 (i1 x0 (d1 x2 (i3 x1 x2))) x2) (i3 x1 x2)) = x2))
  have e286 : ∀ (x0 x1 : M), (i4 x0 x1 (i3 (op x1 x1) (i3 x0 x1))) = (i3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i4 x0 h (i3 (op x1 x1) (i3 x0 x1)))) (e52 x0 x1).symm) : (i4 x0 x1 (i3 (op x1 x1) (i3 x0 x1))) = (i4 x0 (i1 (i1 x0 (op x1 x1)) (i3 x0 x1)) (i3 (op x1 x1) (i3 x0 x1)))).trans ((e248 x0 (op x1 x1) (i3 x0 x1)) : (i4 x0 (i1 (i1 x0 (op x1 x1)) (i3 x0 x1)) (i3 (op x1 x1) (i3 x0 x1))) = (i3 x0 x1)))
  have e535 : ∀ (x0 x1 x2 : M), (op (op (d3 x0 x1 x2) x0) x0) = x2 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op (op h x0) x0)) (e159 x0 x1 x2).symm) : (op (op (d3 x0 x1 x2) x0) x0) = (op (op (op (d1 x0 x1) (op x0 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op (d1 x0 h) (op x0 x2)) x0) x0)) (e66 x0 x1).symm) : (op (op (op (d1 x0 x1) (op x0 x2)) x0) x0) = (op (op (op (d1 x0 (d2 x0 (op x1 x0))) (op x0 x2)) x0) x0))).trans ((congrArg (fun (h : M) => (op (op (op h (op x0 x2)) x0) x0)) (e70 x0 (op x1 x0)).symm) : (op (op (op (d1 x0 (d2 x0 (op x1 x0))) (op x0 x2)) x0) x0) = (op (op (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x0) x0))).trans ((e14 x0 x1 x2) : (op (op (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x0) x0) = x2))
  obtain ⟨d4, e537⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (d3 x1 x0 x0) x1) := ⟨fun x0 x1 => (op (d3 x1 x0 x0) x1), fun x0 x1 => rfl⟩
  have e539 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e537 x0 x1)) : (op (d4 x0 x1) x1) = (op (op (d3 x1 x0 x0) x1) x1)).trans ((e535 x1 x0 x0) : (op (op (d3 x1 x0 x0) x1) x1) = x0))
  have e542 : ∀ (x0 x1 x3 : M), (d3 x0 x1 (op (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(d3 x0 x1 h), (e535 x0 x1 h)⟩) (d3 x0 x1 (op (op x3 x0) x0)) x3 (e535 x0 x1 (op (op x3 x0) x0))
  have e543 : ∀ (x0 x1 x2 : M), (d3 x0 x1 (op (op x2 x0) x0)) = x2 := fun x0 x1 x2 => ((e542 x0 x1 x2) : (d3 x0 x1 (op (op x2 x0) x0)) = x2)
  have e676 : ∀ (x0 x1 x2 x3 : M), (d3 x0 x1 x2) = (d3 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d3 x0 x1 h)) (e535 x0 x3 x2).symm) : (d3 x0 x1 x2) = (d3 x0 x1 (op (op (d3 x0 x3 x2) x0) x0))).trans ((e543 x0 x1 (d3 x0 x3 x2)) : (d3 x0 x1 (op (op (d3 x0 x3 x2) x0) x0)) = (d3 x0 x3 x2)))
  have e707 : ∀ (x0 x1 x2 x3 : M), (i4 (d3 x0 x1 x2) x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i4 h x2 x3)) (e676 x0 x3 x2 x1).symm) : (i4 (d3 x0 x1 x2) x2 x3) = (i4 (d3 x0 x3 x2) x2 x3)).trans ((e160 x0 x3 x2) : (i4 (d3 x0 x3 x2) x2 x3) = x0))
  have e764 : ∀ (x0 x1 x2 : M), (i3 (d3 x0 x1 x2) x2) = x0 := fun x0 x1 x2 => (((e286 (d3 x0 x1 x2) x2).symm : (i3 (d3 x0 x1 x2) x2) = (i4 (d3 x0 x1 x2) x2 (i3 (op x2 x2) (i3 (d3 x0 x1 x2) x2)))).trans ((e707 x0 x1 x2 (i3 (op x2 x2) (i3 (d3 x0 x1 x2) x2))) : (i4 (d3 x0 x1 x2) x2 (i3 (op x2 x2) (i3 (d3 x0 x1 x2) x2))) = x0))
  have e776 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x2)) (e180 x1 x0 x2).symm) : (i3 (op x0 (op x1 x2)) x2) = (i3 (d3 x1 (i3 x0 x1) x2) x2)).trans ((e764 x1 (i3 x0 x1) x2) : (i3 (d3 x1 (i3 x0 x1) x2) x2) = x1))
  have e817 : ∀ (x0 x1 x2 : M), (i3 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x1)) (e539 x0 (op x2 x1)).symm) : (i3 x0 x1) = (i3 (op (d4 x0 (op x2 x1)) (op x2 x1)) x1)).trans ((e776 (d4 x0 (op x2 x1)) x2 x1) : (i3 (op (d4 x0 (op x2 x1)) (op x2 x1)) x1) = x2))
  intro ua ub
  exact (e817 ua ua ua).symm.trans (e817 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) (op x2 x1)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

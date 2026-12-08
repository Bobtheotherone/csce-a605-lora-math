import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op (op x2 x3) (op x2 x2)))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op (op x2 x3) (op x2 x2)))) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op (op x2 x3) (op x2 x2)))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op (op x2 x3) (op x2 x2)))) x0) x0) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op c900 (op (op c900 c900) (op (op c900 c900) (op c900 c900)))) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op h (op (op c900 c900) (op c900 c900)))) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 c900) (op (op c900 c900) (op c900 c900)))) c900) c900) = (op (op (op c900 (op (op c901 c901) (op (op c900 c900) (op c900 c900)))) c900) c900))).trans ((s2_3 c900 c901 c900 c900) : (op (op (op c900 (op (op c901 c901) (op (op c900 c900) (op c900 c900)))) c900) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j6 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op (op x2 x3) (op x2 x2)))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op (op x2 x3) (op x2 x2)))) x0) x0) = x1)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s6_12 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s6_16 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x1) (op x2 x2))) x0) x0) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x1) (op x2 h))) x0) x0)) (s6_8 x2).symm) : (op (op (op x0 (op (op x1 x1) (op x2 x2))) x0) x0) = (op (op (op x0 (op (op x1 x1) (op x2 (op (i1 x2) (i1 x2))))) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x1) (op h (op (i1 x2) (i1 x2))))) x0) x0)) (s6_8 x2).symm) : (op (op (op x0 (op (op x1 x1) (op x2 (op (i1 x2) (i1 x2))))) x0) x0) = (op (op (op x0 (op (op x1 x1) (op (op (i1 x2) (i1 x2)) (op (i1 x2) (i1 x2))))) x0) x0))).trans ((s6_7 x0 x1 (i1 x2) (i1 x2)) : (op (op (op x0 (op (op x1 x1) (op (op (i1 x2) (i1 x2)) (op (i1 x2) (i1 x2))))) x0) x0) = x1))
    have s6_22 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x1) h)) x0) x0)) (s6_8 x2).symm) : (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = (op (op (op x0 (op (op x1 x1) (op (i1 x2) (i1 x2)))) x0) x0)).trans ((s6_16 x0 x1 (i1 x2)) : (op (op (op x0 (op (op x1 x1) (op (i1 x2) (i1 x2)))) x0) x0) = x1))
    have s6_26 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x0) x0) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op h x2)) x0) x0)) (s6_8 x1).symm) : (op (op (op x0 (op x1 x2)) x0) x0) = (op (op (op x0 (op (op (i1 x1) (i1 x1)) x2)) x0) x0)).trans ((s6_22 x0 (i1 x1) x2) : (op (op (op x0 (op (op (i1 x1) (i1 x1)) x2)) x0) x0) = (i1 x1)))
    have s6_30 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (i1 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (s6_8 x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (i1 x1) (i1 x1))) x0) x0)).trans ((s6_26 x0 (i1 x1) (i1 x1)) : (op (op (op x0 (op (i1 x1) (i1 x1))) x0) x0) = (i1 (i1 x1))))
    have s6_39 : (i1 (i1 c900)) = (i1 (i1 c901)) := ((((s6_30 c910 c900).symm : (i1 (i1 c900)) = (op (op (op c910 c900) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s6_12) : (op (op (op c910 c900) c910) c910) = (op (op (op c910 c901) c910) c910))).trans ((s6_30 c910 c901) : (op (op (op c910 c901) c910) c910) = (i1 (i1 c901))))
    have s6_41 : (i1 c900) = (i1 c901) := (((((s6_8 (i1 c900)).symm : (i1 c900) = (op (i1 (i1 c900)) (i1 (i1 c900)))).trans ((congrArg (fun (h : M) => (op h (i1 (i1 c900)))) s6_39) : (op (i1 (i1 c900)) (i1 (i1 c900))) = (op (i1 (i1 c901)) (i1 (i1 c900))))).trans ((congrArg (fun (h : M) => (op (i1 (i1 c901)) h)) s6_39) : (op (i1 (i1 c901)) (i1 (i1 c900))) = (op (i1 (i1 c901)) (i1 (i1 c901))))).trans ((s6_8 (i1 c901)) : (op (i1 (i1 c901)) (i1 (i1 c901))) = (i1 c901)))
    have s6_43 : c900 = c901 := (((((s6_8 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s6_41) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s6_41) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s6_8 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s6_43 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x1 x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x1 x0) x1) x0 (e6 x1 (op x1 x0))
  have j8 : ∀ (c910 c900 c901 : M), (op (op c900 c910) (op c900 c900)) = (op (op c901 c910) (op c901 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op (op x2 x3) (op x2 x2)))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op (op x2 x3) (op x2 x2)))) x0) x0) = x1)
    have s8_10 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s8_14 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
    have s8_24 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x1) (op x2 x2))) x0) x0) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x1) (op x2 h))) x0) x0)) (s8_10 x2).symm) : (op (op (op x0 (op (op x1 x1) (op x2 x2))) x0) x0) = (op (op (op x0 (op (op x1 x1) (op x2 (op (i1 x2) (i1 x2))))) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x1) (op h (op (i1 x2) (i1 x2))))) x0) x0)) (s8_10 x2).symm) : (op (op (op x0 (op (op x1 x1) (op x2 (op (i1 x2) (i1 x2))))) x0) x0) = (op (op (op x0 (op (op x1 x1) (op (op (i1 x2) (i1 x2)) (op (i1 x2) (i1 x2))))) x0) x0))).trans ((s8_9 x0 x1 (i1 x2) (i1 x2)) : (op (op (op x0 (op (op x1 x1) (op (op (i1 x2) (i1 x2)) (op (i1 x2) (i1 x2))))) x0) x0) = x1))
    have s8_33 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x1) h)) x0) x0)) (s8_10 x2).symm) : (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = (op (op (op x0 (op (op x1 x1) (op (i1 x2) (i1 x2)))) x0) x0)).trans ((s8_24 x0 x1 (i1 x2)) : (op (op (op x0 (op (op x1 x1) (op (i1 x2) (i1 x2)))) x0) x0) = x1))
    have s8_41 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (s8_14 (op x2 x2) x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (op x2 x2) (i3 x1 (op x2 x2)))) x0) x0)).trans ((s8_33 x0 x2 (i3 x1 (op x2 x2))) : (op (op (op x0 (op (op x2 x2) (i3 x1 (op x2 x2)))) x0) x0) = x2))
    exact (((s8_41 c900 c900 c900).symm : c900 = (op (op (op c900 c900) c900) c900)).trans ((s8_41 c900 c900 c901) : (op (op (op c900 c900) c900) c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (op (i4 x2 x1) x1) (op (i4 x2 x1) (i4 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op x0 x0))) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op x0 x0))) (fun a b h => j8 x1 a b h) x2)⟩
  have e9 : ∀ (x0 x1 : M), (i4 (op (op x0 x1) (op x0 x0)) x1) = x0 := fun x0 x1 => j8 x1 (i4 (op (op x0 x1) (op x0 x0)) x1) x0 (e8 x1 (op (op x0 x1) (op x0 x0)))
  have e14 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op (op x2 x3) (op x2 x2)))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op (op x2 x3) (op x2 x2)))) x0) x0) = x1)
  have e15 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e16 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e19 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
  have e20 : ∀ (x0 x1 : M), (i3 (op x0 x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op x0 x1) x0) = x1)
  have e22 : ∀ (x0 x1 : M), (i4 (op (op x0 x1) (op x0 x0)) x1) = x0 := fun x0 x1 => ((e9 x0 x1) : (i4 (op (op x0 x1) (op x0 x0)) x1) = x0)
  have e38 : ∀ (x1 x2 : M), (op (op (i4 x2 x1) x1) (op (i4 x2 x1) (i4 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i4 h x1)) (fun (h : M) => ⟨(op (op h x1) (op h h)), (e22 h x1)⟩) (op (op (i4 x2 x1) x1) (op (i4 x2 x1) (i4 x2 x1))) x2 (e22 (i4 x2 x1) x1)
  obtain ⟨d1, e39⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op x0 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = (d1 x0 x1) := fun x0 x1 => ((e39 x0 x1).symm : (op (op x0 x1) (op x0 x0)) = (d1 x0 x1))
  have e41 : ∀ (x0 x1 : M), (i4 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h x1)) (e39 x0 x1)) : (i4 (d1 x0 x1) x1) = (i4 (op (op x0 x1) (op x0 x0)) x1)).trans ((e22 x0 x1) : (i4 (op (op x0 x1) (op x0 x0)) x1) = x0))
  have e42 : ∀ (x0 x1 : M), (d1 (i4 x0 x1) x1) = x0 := fun x0 x1 => (((e39 (i4 x0 x1) x1) : (d1 (i4 x0 x1) x1) = (op (op (i4 x0 x1) x1) (op (i4 x0 x1) (i4 x0 x1)))).trans ((e38 x1 x0) : (op (op (i4 x0 x1) x1) (op (i4 x0 x1) (i4 x0 x1))) = x0))
  have e50 : ∀ (x0 : M), (d1 (i1 x0) (i1 x0)) = (op x0 x0) := fun x0 => ((((e40 (i1 x0) (i1 x0)).symm : (d1 (i1 x0) (i1 x0)) = (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0)))).trans ((congrArg (fun (h : M) => (op h (op (i1 x0) (i1 x0)))) (e15 x0)) : (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0))) = (op x0 (op (i1 x0) (i1 x0))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e15 x0)) : (op x0 (op (i1 x0) (i1 x0))) = (op x0 x0)))
  have e54 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 x1 (i3 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e19 x1 x0).symm) : (op x0 (op x1 x1)) = (op (op x1 (i3 x0 x1)) (op x1 x1))).trans ((e40 x1 (i3 x0 x1)) : (op (op x1 (i3 x0 x1)) (op x1 x1)) = (d1 x1 (i3 x0 x1))))
  have e55 : ∀ (x0 x1 : M), (i3 (d1 x0 x1) (op x0 x1)) = (op x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (op x0 x1))) (e40 x0 x1).symm) : (i3 (d1 x0 x1) (op x0 x1)) = (i3 (op (op x0 x1) (op x0 x0)) (op x0 x1))).trans ((e20 (op x0 x1) (op x0 x0)) : (i3 (op (op x0 x1) (op x0 x0)) (op x0 x1)) = (op x0 x0)))
  have e78 : ∀ (x0 x1 : M), (op (i4 x0 x1) (i4 x0 x1)) = (i3 x0 (op (i4 x0 x1) x1)) := fun x0 x1 => (((e55 (i4 x0 x1) x1).symm : (op (i4 x0 x1) (i4 x0 x1)) = (i3 (d1 (i4 x0 x1) x1) (op (i4 x0 x1) x1))).trans ((congrArg (fun (h : M) => (i3 h (op (i4 x0 x1) x1))) (e42 x0 x1)) : (i3 (d1 (i4 x0 x1) x1) (op (i4 x0 x1) x1)) = (i3 x0 (op (i4 x0 x1) x1))))
  have e175 : ∀ (x0 x1 : M), (i1 (i3 x0 (op (i4 x0 x1) x1))) = (i4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e78 x0 x1).symm) : (i1 (i3 x0 (op (i4 x0 x1) x1))) = (i1 (op (i4 x0 x1) (i4 x0 x1)))).trans ((e16 (i4 x0 x1)) : (i1 (op (i4 x0 x1) (i4 x0 x1))) = (i4 x0 x1)))
  have e452 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (d1 x2 x3))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x1) (d1 x2 h))) x0) x0)) (e20 x2 x3).symm) : (op (op (op x0 (op (op x1 x1) (d1 x2 x3))) x0) x0) = (op (op (op x0 (op (op x1 x1) (d1 x2 (i3 (op x2 x3) x2)))) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x1) h)) x0) x0)) (e54 (op x2 x3) x2).symm) : (op (op (op x0 (op (op x1 x1) (d1 x2 (i3 (op x2 x3) x2)))) x0) x0) = (op (op (op x0 (op (op x1 x1) (op (op x2 x3) (op x2 x2)))) x0) x0))).trans ((e14 x0 x1 x2 x3) : (op (op (op x0 (op (op x1 x1) (op (op x2 x3) (op x2 x2)))) x0) x0) = x1))
  have e465 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op (op x0 x4) x0) x0) (op (op (op x0 x4) x0) x0)) (d1 x2 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (op h h) (d1 x2 x3)), (e452 x0 h x2 x3)⟩) (op (op (op (op (op x0 x4) x0) x0) (op (op (op x0 x4) x0) x0)) (d1 x2 x3)) x4 (e452 x0 (op (op (op x0 x4) x0) x0) x2 x3)
  obtain ⟨d5, e466⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op (op x0 x0) (d1 x0 x0)) := ⟨fun x0 => (op (op x0 x0) (d1 x0 x0)), fun x0 => rfl⟩
  have e467 : ∀ (x0 : M), (op (op x0 x0) (d1 x0 x0)) = (d5 x0) := fun x0 => ((e466 x0).symm : (op (op x0 x0) (d1 x0 x0)) = (d5 x0))
  have e469 : ∀ (x0 x1 : M), (d5 (op (op (op x0 x1) x0) x0)) = x1 := fun x0 x1 => (((e466 (op (op (op x0 x1) x0) x0)) : (d5 (op (op (op x0 x1) x0) x0)) = (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (d1 (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)))).trans ((e465 x0 (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0) x1) : (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (d1 (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0))) = x1))
  have e593 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (d1 x1 x2)) = (d5 x0) := fun x0 x1 x2 => (((e469 x0 (op (op x0 x0) (d1 x1 x2))).symm : (op (op x0 x0) (d1 x1 x2)) = (d5 (op (op (op x0 (op (op x0 x0) (d1 x1 x2))) x0) x0))).trans ((congrArg (fun (h : M) => (d5 h)) (e452 x0 x0 x1 x2)) : (d5 (op (op (op x0 (op (op x0 x0) (d1 x1 x2))) x0) x0)) = (d5 x0)))
  have e602 : ∀ (x0 : M), (d1 x0 (i3 x0 x0)) = (d5 (i1 x0)) := fun x0 => (((((e54 x0 x0).symm : (d1 x0 (i3 x0 x0)) = (op x0 (op x0 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e50 x0).symm) : (op x0 (op x0 x0)) = (op x0 (d1 (i1 x0) (i1 x0))))).trans ((congrArg (fun (h : M) => (op h (d1 (i1 x0) (i1 x0)))) (e15 x0).symm) : (op x0 (d1 (i1 x0) (i1 x0))) = (op (op (i1 x0) (i1 x0)) (d1 (i1 x0) (i1 x0))))).trans ((e467 (i1 x0)) : (op (op (i1 x0) (i1 x0)) (d1 (i1 x0) (i1 x0))) = (d5 (i1 x0))))
  have e843 : ∀ (x0 : M), (i4 (d5 (i1 x0)) (i3 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i4 h (i3 x0 x0))) (e602 x0).symm) : (i4 (d5 (i1 x0)) (i3 x0 x0)) = (i4 (d1 x0 (i3 x0 x0)) (i3 x0 x0))).trans ((e41 x0 (i3 x0 x0)) : (i4 (d1 x0 (i3 x0 x0)) (i3 x0 x0)) = x0))
  have e863 : ∀ (x0 : M), (i1 (i3 (d5 (i1 x0)) x0)) = x0 := fun x0 => (((((congrArg (fun (h : M) => (i1 (i3 (d5 (i1 x0)) h))) (e19 x0 x0).symm) : (i1 (i3 (d5 (i1 x0)) x0)) = (i1 (i3 (d5 (i1 x0)) (op x0 (i3 x0 x0))))).trans ((congrArg (fun (h : M) => (i1 (i3 (d5 (i1 x0)) (op h (i3 x0 x0))))) (e843 x0).symm) : (i1 (i3 (d5 (i1 x0)) (op x0 (i3 x0 x0)))) = (i1 (i3 (d5 (i1 x0)) (op (i4 (d5 (i1 x0)) (i3 x0 x0)) (i3 x0 x0)))))).trans ((e175 (d5 (i1 x0)) (i3 x0 x0)) : (i1 (i3 (d5 (i1 x0)) (op (i4 (d5 (i1 x0)) (i3 x0 x0)) (i3 x0 x0)))) = (i4 (d5 (i1 x0)) (i3 x0 x0)))).trans ((e843 x0) : (i4 (d5 (i1 x0)) (i3 x0 x0)) = x0))
  obtain ⟨d7, e876⟩ : ∃ d7 : M → M, ∀ (x0 : M), (d7 x0) = (i3 (d5 (i1 x0)) x0) := ⟨fun x0 => (i3 (d5 (i1 x0)) x0), fun x0 => rfl⟩
  have e877 : ∀ (x0 : M), (i3 (d5 (i1 x0)) x0) = (d7 x0) := fun x0 => ((e876 x0).symm : (i3 (d5 (i1 x0)) x0) = (d7 x0))
  have e878 : ∀ (x0 : M), (i1 (d7 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e876 x0)) : (i1 (d7 x0)) = (i1 (i3 (d5 (i1 x0)) x0))).trans ((e863 x0) : (i1 (i3 (d5 (i1 x0)) x0)) = x0))
  have e908 : ∀ (x0 : M), (op x0 x0) = (d7 x0) := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e878 x0).symm) : (op x0 x0) = (op x0 (i1 (d7 x0)))).trans ((congrArg (fun (h : M) => (op h (i1 (d7 x0)))) (e878 x0).symm) : (op x0 (i1 (d7 x0))) = (op (i1 (d7 x0)) (i1 (d7 x0))))).trans ((e15 (d7 x0)) : (op (i1 (d7 x0)) (i1 (d7 x0))) = (d7 x0)))
  have e949 : ∀ (x0 : M), (i3 (d5 x0) (d7 x0)) = (d7 (d7 x0)) := fun x0 => (((congrArg (fun (h : M) => (i3 (d5 h) (d7 x0))) (e878 x0).symm) : (i3 (d5 x0) (d7 x0)) = (i3 (d5 (i1 (d7 x0))) (d7 x0))).trans ((e877 (d7 x0)) : (i3 (d5 (i1 (d7 x0))) (d7 x0)) = (d7 (d7 x0))))
  have e1138 : ∀ (x0 x1 x2 : M), (op (d7 x0) (d1 x1 x2)) = (d5 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x1 x2))) (e908 x0).symm) : (op (d7 x0) (d1 x1 x2)) = (op (op x0 x0) (d1 x1 x2))).trans ((e593 x0 x1 x2) : (op (op x0 x0) (d1 x1 x2)) = (d5 x0)))
  have e1139 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d7 (d7 x2)) := fun x0 x1 x2 => ((((e20 (d7 x2) (d1 x0 x1)).symm : (d1 x0 x1) = (i3 (op (d7 x2) (d1 x0 x1)) (d7 x2))).trans ((congrArg (fun (h : M) => (i3 h (d7 x2))) (e1138 x2 x0 x1)) : (i3 (op (d7 x2) (d1 x0 x1)) (d7 x2)) = (i3 (d5 x2) (d7 x2)))).trans ((e949 x2) : (i3 (d5 x2) (d7 x2)) = (d7 (d7 x2))))
  have e1152 : ∀ (x0 x1 x2 : M), (i4 (d7 (d7 x0)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h x1)) (e1139 x2 x1 x0).symm) : (i4 (d7 (d7 x0)) x1) = (i4 (d1 x2 x1) x1)).trans ((e41 x2 x1) : (i4 (d1 x2 x1) x1) = x2))
  intro ua ub
  exact (e1152 ua ua ua).symm.trans (e1152 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op (op x2 x3) (op x2 x2)))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

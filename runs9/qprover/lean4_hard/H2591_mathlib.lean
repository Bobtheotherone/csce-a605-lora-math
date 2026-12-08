import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) x1) (op x1 (op (op x0 x2) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) x1) (op x1 (op (op x0 x2) x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 x2) x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) (op x0 (op h x0))))) (s2_3 x1 x2 x0).symm) : (op x0 (op (op (op x1 x0) x0) (op x0 (op x2 x0)))) = (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 (op (op (op x2 x1) x1) (op x1 (op (op x2 x0) x1)))) x0))))).trans ((s2_3 x0 x1 (op (op (op x2 x1) x1) (op x1 (op (op x2 x0) x1)))) : (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 (op (op (op x2 x1) x1) (op x1 (op (op x2 x0) x1)))) x0)))) = x1))
    have s2_8 : c900 = c901 := ((((s2_7 c910 c900 c900).symm : c900 = (op c910 (op (op (op c900 c910) c910) (op c910 (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op h c910) (op c910 (op c900 c910))))) s2_4) : (op c910 (op (op (op c900 c910) c910) (op c910 (op c900 c910)))) = (op c910 (op (op (op c901 c910) c910) (op c910 (op c900 c910)))))).trans ((s2_7 c910 c901 c900) : (op c910 (op (op (op c901 c910) c910) (op c910 (op c900 c910)))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 x2) x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_14 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) (op x0 (op h x0))))) (s4_5 x1 x2 x0).symm) : (op x0 (op (op (op x1 x0) x0) (op x0 (op x2 x0)))) = (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 (op (op (op x2 x1) x1) (op x1 (op (op x2 x0) x1)))) x0))))).trans ((s4_5 x0 x1 (op (op (op x2 x1) x1) (op x1 (op (op x2 x0) x1)))) : (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 (op (op (op x2 x1) x1) (op x1 (op (op x2 x0) x1)))) x0)))) = x1))
    have s4_16 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) (op x0 h)))) (s4_6 x2 x0).symm) : (op x0 (op (op (op x1 x0) x0) (op x0 x2))) = (op x0 (op (op (op x1 x0) x0) (op x0 (op (i1 x2 x0) x0))))).trans ((s4_14 x0 x1 (i1 x2 x0)) : (op x0 (op (op (op x1 x0) x0) (op x0 (op (i1 x2 x0) x0)))) = x1))
    have s4_25 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) h))) (s4_16 x0 x2 x0).symm) : (op x0 (op (op (op x1 x0) x0) x2)) = (op x0 (op (op (op x1 x0) x0) (op x0 (op (op (op x2 x0) x0) (op x0 x0)))))).trans ((s4_16 x0 x1 (op (op (op x2 x0) x0) (op x0 x0))) : (op x0 (op (op (op x1 x0) x0) (op x0 (op (op (op x2 x0) x0) (op x0 x0))))) = x1))
    have s4_29 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_25 (op (op x2 x0) x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op (op x2 x0) x0) (op (op (op x1 (op (op x2 x0) x0)) (op (op x2 x0) x0)) x0)))).trans ((s4_25 x0 x2 (op (op (op x1 (op (op x2 x0) x0)) (op (op x2 x0) x0)) x0)) : (op x0 (op (op (op x2 x0) x0) (op (op (op x1 (op (op x2 x0) x0)) (op (op x2 x0) x0)) x0))) = x2))
    exact (((s4_29 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_29 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c900) = (op (op c910 c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 x2) x0)))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_22 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) (op x0 (op h x0))))) (s6_10 x1 x2).symm) : (op x0 (op (op (op x1 x0) x0) (op x0 (op x2 x0)))) = (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 (i2 x2 x1)) x0))))).trans ((s6_7 x0 x1 (i2 x2 x1)) : (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 (i2 x2 x1)) x0)))) = x1))
    have s6_29 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) (op x0 h)))) (s6_8 x2 x0).symm) : (op x0 (op (op (op x1 x0) x0) (op x0 x2))) = (op x0 (op (op (op x1 x0) x0) (op x0 (op (i1 x2 x0) x0))))).trans ((s6_22 x0 x1 (i1 x2 x0)) : (op x0 (op (op (op x1 x0) x0) (op x0 (op (i1 x2 x0) x0)))) = x1))
    have s6_41 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) h))) (s6_10 x0 x2).symm) : (op x0 (op (op (op x1 x0) x0) x2)) = (op x0 (op (op (op x1 x0) x0) (op x0 (i2 x2 x0))))).trans ((s6_29 x0 x1 (i2 x2 x0)) : (op x0 (op (op (op x1 x0) x0) (op x0 (i2 x2 x0)))) = x1))
    have s6_49 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_10 (op (op x2 x0) x0) x1).symm) : (op x0 x1) = (op x0 (op (op (op x2 x0) x0) (i2 x1 (op (op x2 x0) x0))))).trans ((s6_41 x0 x2 (i2 x1 (op (op x2 x0) x0))) : (op x0 (op (op (op x2 x0) x0) (i2 x1 (op (op x2 x0) x0)))) = x2))
    exact (((s6_49 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_49 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i3 x2 x1)) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x1 x0) x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x1 x0) x0) x1) x0 (e6 x1 (op (op x1 x0) x0))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 x2) x0)))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e13 : ∀ (x0 x1 : M), (op (op x0 (i3 x1 x0)) (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 (i3 x1 x0)) (i3 x1 x0)) = x1)
  have e14 : ∀ (x0 x1 : M), (i3 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op (op x0 x1) x1) x0) = x1)
  have e24 : ∀ (x0 x1 : M), (i3 (op x0 x1) (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op h x1) (i1 x0 x1))) (e9 x0 x1).symm) : (i3 (op x0 x1) (i1 x0 x1)) = (i3 (op (op (i1 x0 x1) x1) x1) (i1 x0 x1))).trans ((e14 (i1 x0 x1) x1) : (i3 (op (op (i1 x0 x1) x1) x1) (i1 x0 x1)) = x1))
  have e26 : ∀ (x0 x1 : M), (i3 x0 (i1 (i1 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (i1 (i1 x0 x1) x1))) (e9 x0 x1).symm) : (i3 x0 (i1 (i1 x0 x1) x1)) = (i3 (op (i1 x0 x1) x1) (i1 (i1 x0 x1) x1))).trans ((e24 (i1 x0 x1) x1) : (i3 (op (i1 x0 x1) x1) (i1 (i1 x0 x1) x1)) = x1))
  have e28 : ∀ (x0 x2 : M), (i1 (i1 x0 (i3 x0 x2)) (i3 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i3 x0 h)) (fun (h : M) => ⟨(i1 (i1 x0 h) h), (e26 x0 h)⟩) (i1 (i1 x0 (i3 x0 x2)) (i3 x0 x2)) x2 (e26 x0 (i3 x0 x2))
  have e29 : ∀ (x0 x1 : M), (i1 (i1 x0 (i3 x0 x1)) (i3 x0 x1)) = x1 := fun x0 x1 => ((e28 x0 x1) : (i1 (i1 x0 (i3 x0 x1)) (i3 x0 x1)) = x1)
  have e40 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x3) x0) x0) (op x0 (op (op (op x0 x3) x2) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op (op h x0) x0) (op x0 (op (op h x2) x0))), (e8 x0 h x2)⟩) (op (op (op (op x0 x3) x0) x0) (op x0 (op (op (op x0 x3) x2) x0))) x3 (e8 x0 (op x0 x3) x2)
  obtain ⟨d1, e41⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x1) (op x1 (op (op x0 x0) x1))) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) (op x1 (op (op x0 x0) x1))), fun x0 x1 => rfl⟩
  have e43 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e41 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 x1) x0))))).trans ((e8 x0 x1 x1) : (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 x1) x0)))) = x1))
  have e44 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e41 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op (op x0 x1) x0) x0) (op x0 (op (op (op x0 x1) (op x0 x1)) x0)))).trans ((e40 x0 (op x0 x1) x1) : (op (op (op (op x0 x1) x0) x0) (op x0 (op (op (op x0 x1) (op x0 x1)) x0))) = x1))
  have e51 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) (op x0 (op h x0))))) (e11 x1 x2).symm) : (op x0 (op (op (op x1 x0) x0) (op x0 (op x2 x0)))) = (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 (i2 x2 x1)) x0))))).trans ((e8 x0 x1 (i2 x2 x1)) : (op x0 (op (op (op x1 x0) x0) (op x0 (op (op x1 (i2 x2 x1)) x0)))) = x1))
  have e57 : ∀ (x0 x1 : M), (op (i3 x0 x1) (op x0 (op (i3 x0 x1) x0))) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (i3 x0 x1) (op h (op (i3 x0 x1) x0)))) (e13 x1 x0).symm) : (op (i3 x0 x1) (op x0 (op (i3 x0 x1) x0))) = (op (i3 x0 x1) (op (op (op x1 (i3 x0 x1)) (i3 x0 x1)) (op (i3 x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op (i3 x0 x1) (op (op (op x1 (i3 x0 x1)) (i3 x0 x1)) (op (i3 x0 x1) h)))) (e13 x1 x0).symm) : (op (i3 x0 x1) (op (op (op x1 (i3 x0 x1)) (i3 x0 x1)) (op (i3 x0 x1) x0))) = (op (i3 x0 x1) (op (op (op x1 (i3 x0 x1)) (i3 x0 x1)) (op (i3 x0 x1) (op (op x1 (i3 x0 x1)) (i3 x0 x1))))))).trans ((e8 (i3 x0 x1) x1 (i3 x0 x1)) : (op (i3 x0 x1) (op (op (op x1 (i3 x0 x1)) (i3 x0 x1)) (op (i3 x0 x1) (op (op x1 (i3 x0 x1)) (i3 x0 x1))))) = x1))
  have e94 : ∀ (x0 x1 : M), (op x0 (op x1 (op x0 x1))) = (i1 (i1 x1 x0) x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x1 (op h x1)))) (e26 x1 x0).symm) : (op x0 (op x1 (op x0 x1))) = (op x0 (op x1 (op (i3 x1 (i1 (i1 x1 x0) x0)) x1)))).trans ((congrArg (fun (h : M) => (op h (op x1 (op (i3 x1 (i1 (i1 x1 x0) x0)) x1)))) (e26 x1 x0).symm) : (op x0 (op x1 (op (i3 x1 (i1 (i1 x1 x0) x0)) x1))) = (op (i3 x1 (i1 (i1 x1 x0) x0)) (op x1 (op (i3 x1 (i1 (i1 x1 x0) x0)) x1))))).trans ((e57 x1 (i1 (i1 x1 x0) x0)) : (op (i3 x1 (i1 (i1 x1 x0) x0)) (op x1 (op (i3 x1 (i1 (i1 x1 x0) x0)) x1))) = (i1 (i1 x1 x0) x0)))
  have e98 : ∀ (x0 x1 : M), (d1 x0 (i3 x1 x0)) = (op x1 (op (i3 x1 x0) x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (i3 x1 x0))) (e57 x1 x0).symm) : (d1 x0 (i3 x1 x0)) = (d1 (op (i3 x1 x0) (op x1 (op (i3 x1 x0) x1))) (i3 x1 x0))).trans ((e44 (i3 x1 x0) (op x1 (op (i3 x1 x0) x1))) : (d1 (op (i3 x1 x0) (op x1 (op (i3 x1 x0) x1))) (i3 x1 x0)) = (op x1 (op (i3 x1 x0) x1))))
  have e132 : ∀ (x0 x1 : M), (d1 (d1 x0 (i3 x1 x0)) x1) = (op (i3 x1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e98 x0 x1)) : (d1 (d1 x0 (i3 x1 x0)) x1) = (d1 (op x1 (op (i3 x1 x0) x1)) x1)).trans ((e44 x1 (op (i3 x1 x0) x1)) : (d1 (op x1 (op (i3 x1 x0) x1)) x1) = (op (i3 x1 x0) x1)))
  have e249 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op x3 (op x0 (op x2 x0)))) x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op x0 (op x2 x0))))) (fun (h : M) => ⟨(op (op h x0) x0), (e51 x0 h x2)⟩) (op (op (op x0 (op x3 (op x0 (op x2 x0)))) x0) x0) x3 (e51 x0 (op x0 (op x3 (op x0 (op x2 x0)))) x2)
  have e250 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (op x0 (op x2 x0)))) x0) x0) = x1 := fun x0 x1 x2 => ((e249 x0 x2 x1) : (op (op (op x0 (op x1 (op x0 (op x2 x0)))) x0) x0) = x1)
  obtain ⟨d2, e286⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op x0 (op x1 (op x0 x1)))) := ⟨fun x0 x1 => (op x1 (op x0 (op x1 (op x0 x1)))), fun x0 x1 => rfl⟩
  have e287 : ∀ (x0 x1 : M), (op x0 (i1 (i1 x0 x1) x1)) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e94 x1 x0).symm) : (op x0 (i1 (i1 x0 x1) x1)) = (op x0 (op x1 (op x0 (op x1 x0))))).trans ((e286 x1 x0).symm : (op x0 (op x1 (op x0 (op x1 x0)))) = (d2 x1 x0)))
  have e288 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e286 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op x1 (op x0 (op x1 (op x0 x1)))) x1) x1)).trans ((e250 x1 x0 x0) : (op (op (op x1 (op x0 (op x1 (op x0 x1)))) x1) x1) = x0))
  have e323 : ∀ (x0 x1 : M), (i3 x0 (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (d2 x0 x1))) (e288 x0 x1).symm) : (i3 x0 (d2 x0 x1)) = (i3 (op (op (d2 x0 x1) x1) x1) (d2 x0 x1))).trans ((e14 (d2 x0 x1) x1) : (i3 (op (op (d2 x0 x1) x1) x1) (d2 x0 x1)) = x1))
  have e353 : ∀ (x0 x1 : M), (d2 (i3 x0 x1) x0) = (op x0 x1) := fun x0 x1 => (((e287 x0 (i3 x0 x1)).symm : (d2 (i3 x0 x1) x0) = (op x0 (i1 (i1 x0 (i3 x0 x1)) (i3 x0 x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e29 x0 x1)) : (op x0 (i1 (i1 x0 (i3 x0 x1)) (i3 x0 x1))) = (op x0 x1)))
  have e427 : ∀ (x0 x1 : M), (i3 (i3 x0 x1) (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (i3 x0 x1) h)) (e353 x0 x1).symm) : (i3 (i3 x0 x1) (op x0 x1)) = (i3 (i3 x0 x1) (d2 (i3 x0 x1) x0))).trans ((e323 (i3 x0 x1) x0) : (i3 (i3 x0 x1) (d2 (i3 x0 x1) x0)) = x0))
  have e463 : ∀ (x0 x1 : M), (i3 (i3 x0 (d1 x1 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (i3 x0 (d1 x1 x0)) h)) (e43 x0 x1).symm) : (i3 (i3 x0 (d1 x1 x0)) x1) = (i3 (i3 x0 (d1 x1 x0)) (op x0 (d1 x1 x0)))).trans ((e427 x0 (d1 x1 x0)) : (i3 (i3 x0 (d1 x1 x0)) (op x0 (d1 x1 x0))) = x0))
  have e546 : ∀ (x1 x2 : M), (i3 (i3 x2 x1) (d1 x1 (i3 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i3 h x1)) (fun (h : M) => ⟨(i3 h (d1 x1 h)), (e463 h x1)⟩) (i3 (i3 x2 x1) (d1 x1 (i3 x2 x1))) x2 (e463 (i3 x2 x1) x1)
  have e547 : ∀ (x0 x1 : M), (i3 (i3 x0 x1) (d1 x1 (i3 x0 x1))) = x0 := fun x0 x1 => ((e546 x1 x0) : (i3 (i3 x0 x1) (d1 x1 (i3 x0 x1))) = x0)
  have e576 : ∀ (x0 x1 : M), (op x0 (i3 x0 x1)) = x0 := fun x0 x1 => ((((((congrArg (fun (h : M) => (op h (i3 x0 x1))) (e547 x0 x1).symm) : (op x0 (i3 x0 x1)) = (op (i3 (i3 x0 x1) (d1 x1 (i3 x0 x1))) (i3 x0 x1))).trans ((e132 (d1 x1 (i3 x0 x1)) (i3 x0 x1)).symm : (op (i3 (i3 x0 x1) (d1 x1 (i3 x0 x1))) (i3 x0 x1)) = (d1 (d1 (d1 x1 (i3 x0 x1)) (i3 (i3 x0 x1) (d1 x1 (i3 x0 x1)))) (i3 x0 x1)))).trans ((congrArg (fun (h : M) => (d1 (d1 (d1 x1 (i3 x0 x1)) h) (i3 x0 x1))) (e547 x0 x1)) : (d1 (d1 (d1 x1 (i3 x0 x1)) (i3 (i3 x0 x1) (d1 x1 (i3 x0 x1)))) (i3 x0 x1)) = (d1 (d1 (d1 x1 (i3 x0 x1)) x0) (i3 x0 x1)))).trans ((congrArg (fun (h : M) => (d1 h (i3 x0 x1))) (e132 x1 x0)) : (d1 (d1 (d1 x1 (i3 x0 x1)) x0) (i3 x0 x1)) = (d1 (op (i3 x0 x1) x0) (i3 x0 x1)))).trans ((e44 (i3 x0 x1) x0) : (d1 (op (i3 x0 x1) x0) (i3 x0 x1)) = x0))
  have e588 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e323 x0 x1).symm) : (op x0 x1) = (op x0 (i3 x0 (d2 x0 x1)))).trans ((e576 x0 (d2 x0 x1)) : (op x0 (i3 x0 (d2 x0 x1))) = x0))
  have e595 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e588 x0 (d1 x1 x0)).symm : x0 = (op x0 (d1 x1 x0))).trans ((e43 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  intro ua ub
  exact (e595 ua ua).symm.trans (e595 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) x1) (op x1 (op (op x0 x2) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

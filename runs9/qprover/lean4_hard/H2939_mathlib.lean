import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x2 (op x1 (op x3 (op x3 x1)))) (op x0 (op x0 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x2 (op x1 (op x3 (op x3 x1)))) (op x0 (op x0 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 (op x2 (op x2 x0)))) (op x3 (op x3 x0)))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op (op x1 (op x0 (op x2 (op x2 x0)))) (op x3 (op x3 x0)))) = x3)
    have s2_4 : (op c900 (op c900 c910)) = (op c901 (op c901 c910)) := (hyp : (op c900 (op c900 c910)) = (op c901 (op c901 c910)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op c910 (op (op c900 (op c910 (op c900 (op c900 c910)))) (op c900 (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c900 (op c910 (op c900 (op c900 c910)))) h))) s2_4) : (op c910 (op (op c900 (op c910 (op c900 (op c900 c910)))) (op c900 (op c900 c910)))) = (op c910 (op (op c900 (op c910 (op c900 (op c900 c910)))) (op c901 (op c901 c910)))))).trans ((s2_3 c910 c900 c900 c901) : (op c910 (op (op c900 (op c910 (op c900 (op c900 c910)))) (op c901 (op c901 c910)))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x0 x1)) x1) x0 (e2 x1 (op x0 (op x0 x1)))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 (op c910 c900)) = (op c910 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 (op x2 (op x2 x0)))) (op x3 (op x3 x0)))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op (op x1 (op x0 (op x2 (op x2 x0)))) (op x3 (op x3 x0)))) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
    have s4_13 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x2)) (op x3 (op x3 x0)))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 h)) (op x3 (op x3 x0))))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 (op x0 x2)) (op x3 (op x3 x0)))) = (op x0 (op (op x1 (op x0 (op (i1 x2 x0) (op (i1 x2 x0) x0)))) (op x3 (op x3 x0))))).trans ((s4_5 x0 x1 (i1 x2 x0) x3) : (op x0 (op (op x1 (op x0 (op (i1 x2 x0) (op (i1 x2 x0) x0)))) (op x3 (op x3 x0)))) = x3))
    have s4_29 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) (op x3 (op x3 x0)))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 h) (op x3 (op x3 x0))))) (s4_13 x0 x0 x0 x2).symm) : (op x0 (op (op x1 x2) (op x3 (op x3 x0)))) = (op x0 (op (op x1 (op x0 (op (op x0 (op x0 x0)) (op x2 (op x2 x0))))) (op x3 (op x3 x0))))).trans ((s4_13 x0 x1 (op (op x0 (op x0 x0)) (op x2 (op x2 x0))) x3) : (op x0 (op (op x1 (op x0 (op (op x0 (op x0 x0)) (op x2 (op x2 x0))))) (op x3 (op x3 x0)))) = x3))
    have s4_39 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 (op x2 x0)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 (op x2 x0))))) (s4_6 x1 x0).symm) : (op x0 (op x1 (op x2 (op x2 x0)))) = (op x0 (op (op (i1 x1 x0) (op (i1 x1 x0) x0)) (op x2 (op x2 x0))))).trans ((s4_29 x0 (i1 x1 x0) (op (i1 x1 x0) x0) x2) : (op x0 (op (op (i1 x1 x0) (op (i1 x1 x0) x0)) (op x2 (op x2 x0)))) = x2))
    have s4_61 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (s4_39 x1 x0 x0).symm) : (op (op x0 x1) x0) = (op (op x0 x1) (op x1 (op x0 (op x0 (op x0 x1)))))).trans ((s4_39 (op x0 x1) x1 x0) : (op (op x0 x1) (op x1 (op x0 (op x0 (op x0 x1))))) = x0))
    have s4_64 : ∀ (x0 x1 : M), (op x0 x1) = (i1 x0 x0) := fun x0 x1 => ((((s4_7 (op x0 x1) x0).symm : (op x0 x1) = (i1 (op (op x0 x1) (op (op x0 x1) x0)) x0)).trans ((congrArg (fun (h : M) => (i1 (op (op x0 x1) h) x0)) (s4_61 x0 x1)) : (i1 (op (op x0 x1) (op (op x0 x1) x0)) x0) = (i1 (op (op x0 x1) x0) x0))).trans ((congrArg (fun (h : M) => (i1 h x0)) (s4_61 x0 x1)) : (i1 (op (op x0 x1) x0) x0) = (i1 x0 x0)))
    have s4_70 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (s4_39 x1 x0 x0).symm) : (op x0 x1) = (op (op x1 (op x0 (op x0 (op x0 x1)))) x1)).trans ((s4_61 x1 (op x0 (op x0 (op x0 x1)))) : (op (op x1 (op x0 (op x0 (op x0 x1)))) x1) = x1))
    have s4_74 : ∀ (x0 x1 : M), (i1 x0 x0) = x1 := fun x0 x1 => (((s4_64 x0 x1).symm : (i1 x0 x0) = (op x0 x1)).trans ((s4_70 x0 x1) : (op x0 x1) = x1))
    exact (((s4_74 c900 c900).symm : c900 = (i1 c900 c900)).trans ((s4_74 c900 c901) : (i1 c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (op x1 (i2 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op x1 x0))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op x1 x0))) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op c900 (op c910 (op c910 c900))) = (op c901 (op c910 (op c910 c901))) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 (op x2 (op x2 x0)))) (op x3 (op x3 x0)))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op (op x1 (op x0 (op x2 (op x2 x0)))) (op x3 (op x3 x0)))) = x3)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
    have s6_9 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
    have s6_25 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x2)) (op x3 (op x3 x0)))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 h)) (op x3 (op x3 x0))))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 (op x0 x2)) (op x3 (op x3 x0)))) = (op x0 (op (op x1 (op x0 (op (i1 x2 x0) (op (i1 x2 x0) x0)))) (op x3 (op x3 x0))))).trans ((s6_7 x0 x1 (i1 x2 x0) x3) : (op x0 (op (op x1 (op x0 (op (i1 x2 x0) (op (i1 x2 x0) x0)))) (op x3 (op x3 x0)))) = x3))
    have s6_44 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) (op x3 (op x3 x0)))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 h) (op x3 (op x3 x0))))) (s6_25 x0 x0 x0 x2).symm) : (op x0 (op (op x1 x2) (op x3 (op x3 x0)))) = (op x0 (op (op x1 (op x0 (op (op x0 (op x0 x0)) (op x2 (op x2 x0))))) (op x3 (op x3 x0))))).trans ((s6_25 x0 x1 (op (op x0 (op x0 x0)) (op x2 (op x2 x0))) x3) : (op x0 (op (op x1 (op x0 (op (op x0 (op x0 x0)) (op x2 (op x2 x0))))) (op x3 (op x3 x0)))) = x3))
    have s6_60 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 (op x2 x0)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 (op x2 x0))))) (s6_8 x1 x0).symm) : (op x0 (op x1 (op x2 (op x2 x0)))) = (op x0 (op (op (i1 x1 x0) (op (i1 x1 x0) x0)) (op x2 (op x2 x0))))).trans ((s6_44 x0 (i1 x1 x0) (op (i1 x1 x0) x0) x2) : (op x0 (op (op (i1 x1 x0) (op (i1 x1 x0) x0)) (op x2 (op x2 x0)))) = x2))
    have s6_86 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (s6_60 x1 x0 x0).symm) : (op (op x0 x1) x0) = (op (op x0 x1) (op x1 (op x0 (op x0 (op x0 x1)))))).trans ((s6_60 (op x0 x1) x1 x0) : (op (op x0 x1) (op x1 (op x0 (op x0 (op x0 x1))))) = x0))
    have s6_89 : ∀ (x0 x1 : M), (op x0 x1) = (i1 x0 x0) := fun x0 x1 => ((((s6_9 (op x0 x1) x0).symm : (op x0 x1) = (i1 (op (op x0 x1) (op (op x0 x1) x0)) x0)).trans ((congrArg (fun (h : M) => (i1 (op (op x0 x1) h) x0)) (s6_86 x0 x1)) : (i1 (op (op x0 x1) (op (op x0 x1) x0)) x0) = (i1 (op (op x0 x1) x0) x0))).trans ((congrArg (fun (h : M) => (i1 h x0)) (s6_86 x0 x1)) : (i1 (op (op x0 x1) x0) x0) = (i1 x0 x0)))
    have s6_98 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (s6_60 x1 x0 x0).symm) : (op x0 x1) = (op (op x1 (op x0 (op x0 (op x0 x1)))) x1)).trans ((s6_86 x1 (op x0 (op x0 (op x0 x1)))) : (op (op x1 (op x0 (op x0 (op x0 x1)))) x1) = x1))
    have s6_102 : ∀ (x0 x1 : M), (i1 x0 x0) = x1 := fun x0 x1 => (((s6_89 x0 x1).symm : (i1 x0 x0) = (op x0 x1)).trans ((s6_98 x0 x1) : (op x0 x1) = x1))
    exact (((s6_102 c900 c900).symm : c900 = (i1 c900 c900)).trans ((s6_102 c900 c901) : (i1 c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (i3 x2 x1) (op x1 (op x1 (i3 x2 x1)))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 (op x1 x0)))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 (op x1 x0)))) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 (op x1 x0))) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x0 (op x1 (op x1 x0))) x1) x0 (e6 x1 (op x0 (op x1 (op x1 x0))))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 (op x2 (op x2 x0)))) (op x3 (op x3 x0)))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op (op x1 (op x0 (op x2 (op x2 x0)))) (op x3 (op x3 x0)))) = x3)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (op x0 (i2 x1 x0))) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (op x0 (i2 x1 x0))) = x1)
  have e14 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 (op x1 x0))) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op x0 (op x1 (op x1 x0))) x1) = x0)
  have e16 : ∀ (x0 x2 : M), (op x0 (i2 (op x0 x2) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (i2 h x0)), (e11 x0 h)⟩) (op x0 (i2 (op x0 x2) x0)) x2 (e11 x0 (op x0 x2))
  have e17 : ∀ (x0 x1 : M), (op x0 (i2 (op x0 x1) x0)) = x1 := fun x0 x1 => ((e16 x0 x1) : (op x0 (i2 (op x0 x1) x0)) = x1)
  have e19 : ∀ (x0 x1 : M), (i1 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (i2 x0 x1))) (e11 x1 x0).symm) : (i1 x0 (i2 x0 x1)) = (i1 (op x1 (op x1 (i2 x0 x1))) (i2 x0 x1))).trans ((e10 x1 (i2 x0 x1)) : (i1 (op x1 (op x1 (i2 x0 x1))) (i2 x0 x1)) = x1))
  obtain ⟨d1, e30⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x0 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e31 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 x0))) = (d1 x0 x1) := fun x0 x1 => ((e30 x0 x1).symm : (op x0 (op x1 (op x1 x0))) = (d1 x0 x1))
  have e32 : ∀ (x0 x1 : M), (i3 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h x1)) (e30 x0 x1)) : (i3 (d1 x0 x1) x1) = (i3 (op x0 (op x1 (op x1 x0))) x1)).trans ((e14 x0 x1) : (i3 (op x0 (op x1 (op x1 x0))) x1) = x0))
  have e37 : ∀ (x0 x1 : M), (i3 (op x0 x1) (i1 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op x0 h) (i1 x1 x0))) (e9 x1 x0).symm) : (i3 (op x0 x1) (i1 x1 x0)) = (i3 (op x0 (op (i1 x1 x0) (op (i1 x1 x0) x0))) (i1 x1 x0))).trans ((e14 x0 (i1 x1 x0)) : (i3 (op x0 (op (i1 x1 x0) (op (i1 x1 x0) x0))) (i1 x1 x0)) = x0))
  have e49 : ∀ (x0 x1 : M), (d1 x0 (i1 x1 x0)) = (op x0 x1) := fun x0 x1 => (((e31 x0 (i1 x1 x0)).symm : (d1 x0 (i1 x1 x0)) = (op x0 (op (i1 x1 x0) (op (i1 x1 x0) x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e9 x1 x0)) : (op x0 (op (i1 x1 x0) (op (i1 x1 x0) x0))) = (op x0 x1)))
  have e54 : ∀ (x0 x1 : M), (i3 x0 (i1 (i2 (op x1 x0) x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (i1 (i2 (op x1 x0) x1) x1))) (e17 x1 x0).symm) : (i3 x0 (i1 (i2 (op x1 x0) x1) x1)) = (i3 (op x1 (i2 (op x1 x0) x1)) (i1 (i2 (op x1 x0) x1) x1))).trans ((e37 x1 (i2 (op x1 x0) x1)) : (i3 (op x1 (i2 (op x1 x0) x1)) (i1 (i2 (op x1 x0) x1) x1)) = x1))
  have e65 : ∀ (x0 x2 : M), (i1 (i2 (op (i3 x0 x2) x0) (i3 x0 x2)) (i3 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i3 x0 h)) (fun (h : M) => ⟨(i1 (i2 (op h x0) h) h), (e54 x0 h)⟩) (i1 (i2 (op (i3 x0 x2) x0) (i3 x0 x2)) (i3 x0 x2)) x2 (e54 x0 (i3 x0 x2))
  have e66 : ∀ (x0 x1 : M), (i1 (i2 (op (i3 x0 x1) x0) (i3 x0 x1)) (i3 x0 x1)) = x1 := fun x0 x1 => ((e65 x0 x1) : (i1 (i2 (op (i3 x0 x1) x0) (i3 x0 x1)) (i3 x0 x1)) = x1)
  have e72 : ∀ (x0 x1 : M), (i1 (i2 (op x0 (d1 x0 x1)) x0) x0) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (i1 (i2 (op x0 (d1 x0 x1)) x0) h)) (e32 x0 x1).symm) : (i1 (i2 (op x0 (d1 x0 x1)) x0) x0) = (i1 (i2 (op x0 (d1 x0 x1)) x0) (i3 (d1 x0 x1) x1))).trans ((congrArg (fun (h : M) => (i1 (i2 (op x0 (d1 x0 x1)) h) (i3 (d1 x0 x1) x1))) (e32 x0 x1).symm) : (i1 (i2 (op x0 (d1 x0 x1)) x0) (i3 (d1 x0 x1) x1)) = (i1 (i2 (op x0 (d1 x0 x1)) (i3 (d1 x0 x1) x1)) (i3 (d1 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (i1 (i2 (op h (d1 x0 x1)) (i3 (d1 x0 x1) x1)) (i3 (d1 x0 x1) x1))) (e32 x0 x1).symm) : (i1 (i2 (op x0 (d1 x0 x1)) (i3 (d1 x0 x1) x1)) (i3 (d1 x0 x1) x1)) = (i1 (i2 (op (i3 (d1 x0 x1) x1) (d1 x0 x1)) (i3 (d1 x0 x1) x1)) (i3 (d1 x0 x1) x1)))).trans ((e66 (d1 x0 x1) x1) : (i1 (i2 (op (i3 (d1 x0 x1) x1) (d1 x0 x1)) (i3 (d1 x0 x1) x1)) (i3 (d1 x0 x1) x1)) = x1))
  have e73 : ∀ (x0 x2 : M), (i2 (op x0 (d1 x0 (i1 x2 x0))) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 h x0)) (fun (h : M) => ⟨(i2 (op x0 (d1 x0 h)) x0), (e72 x0 h)⟩) (i2 (op x0 (d1 x0 (i1 x2 x0))) x0) x2 (e72 x0 (i1 x2 x0))
  obtain ⟨d2, e74⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i2 (op x1 (d1 x1 x0)) x1) := ⟨fun x0 x1 => (i2 (op x1 (d1 x1 x0)) x1), fun x0 x1 => rfl⟩
  have e76 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e74 x0 x1)) : (i1 (d2 x0 x1) x1) = (i1 (i2 (op x1 (d1 x1 x0)) x1) x1)).trans ((e72 x1 x0) : (i1 (i2 (op x1 (d1 x1 x0)) x1) x1) = x0))
  have e77 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e74 (i1 x0 x1) x1) : (d2 (i1 x0 x1) x1) = (i2 (op x1 (d1 x1 (i1 x0 x1))) x1)).trans ((e73 x1 x0) : (i2 (op x1 (d1 x1 (i1 x0 x1))) x1) = x0))
  have e83 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d2 x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op h x1))) (e76 x0 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op (i1 (d2 x0 x1) x1) x1))).trans ((congrArg (fun (h : M) => (op h (op (i1 (d2 x0 x1) x1) x1))) (e76 x0 x1).symm) : (op x0 (op (i1 (d2 x0 x1) x1) x1)) = (op (i1 (d2 x0 x1) x1) (op (i1 (d2 x0 x1) x1) x1)))).trans ((e9 (d2 x0 x1) x1) : (op (i1 (d2 x0 x1) x1) (op (i1 (d2 x0 x1) x1) x1)) = (d2 x0 x1)))
  have e85 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x0 x1) := fun x0 x1 => (((e49 x0 (d2 x1 x0)).symm : (op x0 (d2 x1 x0)) = (d1 x0 (i1 (d2 x1 x0) x0))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e76 x1 x0)) : (d1 x0 (i1 (d2 x1 x0) x0)) = (d1 x0 x1)))
  have e87 : ∀ (x0 x1 : M), (d2 x0 (i2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i2 x1 x0))) (e19 x1 x0).symm) : (d2 x0 (i2 x1 x0)) = (d2 (i1 x1 (i2 x1 x0)) (i2 x1 x0))).trans ((e77 x1 (i2 x1 x0)) : (d2 (i1 x1 (i2 x1 x0)) (i2 x1 x0)) = x1))
  have e163 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (d1 x0 x2)) (d2 x3 x0))) = x3 := fun x0 x1 x2 x3 => (((((congrArg (fun (h : M) => (op x0 (op (op x1 (d1 x0 x2)) h))) (e83 x3 x0).symm) : (op x0 (op (op x1 (d1 x0 x2)) (d2 x3 x0))) = (op x0 (op (op x1 (d1 x0 x2)) (op x3 (op x3 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 h) (op x3 (op x3 x0))))) (e85 x0 x2).symm) : (op x0 (op (op x1 (d1 x0 x2)) (op x3 (op x3 x0)))) = (op x0 (op (op x1 (op x0 (d2 x2 x0))) (op x3 (op x3 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 h)) (op x3 (op x3 x0))))) (e83 x2 x0).symm) : (op x0 (op (op x1 (op x0 (d2 x2 x0))) (op x3 (op x3 x0)))) = (op x0 (op (op x1 (op x0 (op x2 (op x2 x0)))) (op x3 (op x3 x0)))))).trans ((e8 x0 x1 x2 x3) : (op x0 (op (op x1 (op x0 (op x2 (op x2 x0)))) (op x3 (op x3 x0)))) = x3))
  obtain ⟨d3, e165⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 (d1 x1 x0)) (d2 x0 x1)) := ⟨fun x0 x1 => (op (op x0 (d1 x1 x0)) (d2 x0 x1)), fun x0 x1 => rfl⟩
  have e167 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e165 x1 x0)) : (op x0 (d3 x1 x0)) = (op x0 (op (op x1 (d1 x0 x1)) (d2 x1 x0)))).trans ((e163 x0 x1 x1 x1) : (op x0 (op (op x1 (d1 x0 x1)) (d2 x1 x0))) = x1))
  have e174 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x2)) (d2 x3 x0))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 h) (d2 x3 x0)))) (e49 x0 x2).symm) : (op x0 (op (op x1 (op x0 x2)) (d2 x3 x0))) = (op x0 (op (op x1 (d1 x0 (i1 x2 x0))) (d2 x3 x0)))).trans ((e163 x0 x1 (i1 x2 x0) x3) : (op x0 (op (op x1 (d1 x0 (i1 x2 x0))) (d2 x3 x0))) = x3))
  have e195 : ∀ (x0 x1 : M), (i3 x0 (i1 (d3 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (i1 (d3 x0 x1) x1))) (e167 x1 x0).symm) : (i3 x0 (i1 (d3 x0 x1) x1)) = (i3 (op x1 (d3 x0 x1)) (i1 (d3 x0 x1) x1))).trans ((e37 x1 (d3 x0 x1)) : (i3 (op x1 (d3 x0 x1)) (i1 (d3 x0 x1) x1)) = x1))
  have e197 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = (op x0 x1) := fun x0 x1 => (((e83 x0 (d3 x1 x0)).symm : (d2 x0 (d3 x1 x0)) = (op x0 (op x0 (d3 x1 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e167 x0 x1)) : (op x0 (op x0 (d3 x1 x0))) = (op x0 x1)))
  have e288 : ∀ (x0 x2 : M), (i1 (d3 x0 (i3 x0 x2)) (i3 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i3 x0 h)) (fun (h : M) => ⟨(i1 (d3 x0 h) h), (e195 x0 h)⟩) (i1 (d3 x0 (i3 x0 x2)) (i3 x0 x2)) x2 (e195 x0 (i3 x0 x2))
  have e289 : ∀ (x0 x1 : M), (i1 (d3 x0 (i3 x0 x1)) (i3 x0 x1)) = x1 := fun x0 x1 => ((e288 x0 x1) : (i1 (d3 x0 (i3 x0 x1)) (i3 x0 x1)) = x1)
  have e295 : ∀ (x0 x1 : M), (d2 x0 (i3 x1 x0)) = (d3 x1 (i3 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i3 x1 x0))) (e289 x1 x0).symm) : (d2 x0 (i3 x1 x0)) = (d2 (i1 (d3 x1 (i3 x1 x0)) (i3 x1 x0)) (i3 x1 x0))).trans ((e77 (d3 x1 (i3 x1 x0)) (i3 x1 x0)) : (d2 (i1 (d3 x1 (i3 x1 x0)) (i3 x1 x0)) (i3 x1 x0)) = (d3 x1 (i3 x1 x0))))
  have e386 : ∀ (x0 x1 x2 : M), (op x0 (op (d2 x0 x1) (d2 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (d2 x2 x0)))) (e83 x0 x1).symm) : (op x0 (op (d2 x0 x1) (d2 x2 x0))) = (op x0 (op (op x0 (op x0 x1)) (d2 x2 x0)))).trans ((e174 x0 x0 x1 x2) : (op x0 (op (op x0 (op x0 x1)) (d2 x2 x0))) = x2))
  have e421 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d2 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (d2 x2 x0)))) (e87 x0 x1).symm) : (op x0 (op x1 (d2 x2 x0))) = (op x0 (op (d2 x0 (i2 x1 x0)) (d2 x2 x0)))).trans ((e386 x0 (i2 x1 x0) x2) : (op x0 (op (d2 x0 (i2 x1 x0)) (d2 x2 x0))) = x2))
  have e518 : ∀ (x0 x1 : M), (d2 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((e83 x0 (d2 x1 x0)).symm : (d2 x0 (d2 x1 x0)) = (op x0 (op x0 (d2 x1 x0)))).trans ((e421 x0 x0 x1) : (op x0 (op x0 (d2 x1 x0))) = x1))
  have e560 : ∀ (x0 x1 : M), (op (i3 x0 x1) x0) = x1 := fun x0 x1 => ((((e197 (i3 x0 x1) x0).symm : (op (i3 x0 x1) x0) = (d2 (i3 x0 x1) (d3 x0 (i3 x0 x1)))).trans ((congrArg (fun (h : M) => (d2 (i3 x0 x1) h)) (e295 x1 x0).symm) : (d2 (i3 x0 x1) (d3 x0 (i3 x0 x1))) = (d2 (i3 x0 x1) (d2 x1 (i3 x0 x1))))).trans ((e518 (i3 x0 x1) x1) : (d2 (i3 x0 x1) (d2 x1 (i3 x0 x1))) = x1))
  have e607 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e560 (d2 x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (i3 (d2 x2 x0) x1) (d2 x2 x0)))).trans ((e421 x0 (i3 (d2 x2 x0) x1) x2) : (op x0 (op (i3 (d2 x2 x0) x1) (d2 x2 x0))) = x2))
  intro ua ub
  exact (e607 ua ua ua).symm.trans (e607 ua ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x0) x0) (op (op (op (op x1 x2) x2) x1) x3)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 x3 : M) => hL x0 x1 x3 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x0) x0) (op (op (op (op x1 x2) x2) x1) x3)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

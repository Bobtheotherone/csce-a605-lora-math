import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x2) (op x1 (op (op (op x0 x3) x1) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x2) (op x1 (op (op (op x0 x3) x1) (op x0 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) (op x0 (op (op (op x1 x3) x0) (op x1 x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x2) (op x0 (op (op (op x1 x3) x0) (op x1 x0))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op (op (op x2 x3) x0) (op x2 x0))))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 (op (op (op x2 x3) x0) (op x2 x0)))))) (s2_3 x2 x1 x0 x0).symm) : (op x0 (op x1 (op x0 (op (op (op x2 x3) x0) (op x2 x0))))) = (op x0 (op (op x2 (op (op x1 x0) (op x2 (op (op (op x1 x0) x2) (op x1 x2))))) (op x0 (op (op (op x2 x3) x0) (op x2 x0)))))).trans ((s2_3 x0 x2 (op (op x1 x0) (op x2 (op (op (op x1 x0) x2) (op x1 x2)))) x3) : (op x0 (op (op x2 (op (op x1 x0) (op x2 (op (op (op x1 x0) x2) (op x1 x2))))) (op x0 (op (op (op x2 x3) x0) (op x2 x0))))) = x2))
    have s2_12 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op (op x2 x0) (op x3 x0))))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x1 (op x0 (op (op h x0) (op x3 x0)))))) (s2_8 x3 x0 x2 x0).symm) : (op x0 (op x1 (op x0 (op (op x2 x0) (op x3 x0))))) = (op x0 (op x1 (op x0 (op (op (op x3 (op x0 (op x3 (op (op (op x2 x0) x3) (op x2 x3))))) x0) (op x3 x0)))))).trans ((s2_8 x0 x1 x3 (op x0 (op x3 (op (op (op x2 x0) x3) (op x2 x3))))) : (op x0 (op x1 (op x0 (op (op (op x3 (op x0 (op x3 (op (op (op x2 x0) x3) (op x2 x3))))) x0) (op x3 x0))))) = x3))
    have s2_13 : c900 = c901 := ((((s2_12 c910 c900 c900 c900).symm : c900 = (op c910 (op c900 (op c910 (op (op c900 c910) (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c900 (op c910 (op (op c900 c910) h))))) s2_4) : (op c910 (op c900 (op c910 (op (op c900 c910) (op c900 c910))))) = (op c910 (op c900 (op c910 (op (op c900 c910) (op c901 c910))))))).trans ((s2_12 c910 c900 c900 c901) : (op c910 (op c900 (op c910 (op (op c900 c910) (op c901 c910))))) = c901))
    exact (s2_13 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) (op x0 (op (op (op x1 x3) x0) (op x1 x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x2) (op x0 (op (op (op x1 x3) x0) (op x1 x0))))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_15 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op (op (op x2 x3) x0) (op x2 x0))))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 (op (op (op x2 x3) x0) (op x2 x0)))))) (s4_5 x2 x1 x0 x0).symm) : (op x0 (op x1 (op x0 (op (op (op x2 x3) x0) (op x2 x0))))) = (op x0 (op (op x2 (op (op x1 x0) (op x2 (op (op (op x1 x0) x2) (op x1 x2))))) (op x0 (op (op (op x2 x3) x0) (op x2 x0)))))).trans ((s4_5 x0 x2 (op (op x1 x0) (op x2 (op (op (op x1 x0) x2) (op x1 x2)))) x3) : (op x0 (op (op x2 (op (op x1 x0) (op x2 (op (op (op x1 x0) x2) (op x1 x2))))) (op x0 (op (op (op x2 x3) x0) (op x2 x0))))) = x2))
    have s4_17 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_6 x1 (op x0 (op (op (op x2 x0) x0) (op x2 x0)))).symm) : (op x0 x1) = (op x0 (op (i1 x1 (op x0 (op (op (op x2 x0) x0) (op x2 x0)))) (op x0 (op (op (op x2 x0) x0) (op x2 x0)))))).trans ((s4_15 x0 (i1 x1 (op x0 (op (op (op x2 x0) x0) (op x2 x0)))) x2 x0) : (op x0 (op (i1 x1 (op x0 (op (op (op x2 x0) x0) (op x2 x0)))) (op x0 (op (op (op x2 x0) x0) (op x2 x0))))) = x2))
    exact (((s4_17 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_17 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op (op c900 c911) c910) (op c900 c910)) = (op (op (op c901 c911) c910) (op c901 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) (op x0 (op (op (op x1 x3) x0) (op x1 x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x2) (op x0 (op (op (op x1 x3) x0) (op x1 x0))))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_19 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op (op (op x2 x3) x0) (op x2 x0))))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 (op (op (op x2 x3) x0) (op x2 x0)))))) (s6_10 x2 x1).symm) : (op x0 (op x1 (op x0 (op (op (op x2 x3) x0) (op x2 x0))))) = (op x0 (op (op x2 (i2 x1 x2)) (op x0 (op (op (op x2 x3) x0) (op x2 x0)))))).trans ((s6_7 x0 x2 (i2 x1 x2) x3) : (op x0 (op (op x2 (i2 x1 x2)) (op x0 (op (op (op x2 x3) x0) (op x2 x0))))) = x2))
    have s6_24 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_8 x1 (op x0 (op (op (op x2 x0) x0) (op x2 x0)))).symm) : (op x0 x1) = (op x0 (op (i1 x1 (op x0 (op (op (op x2 x0) x0) (op x2 x0)))) (op x0 (op (op (op x2 x0) x0) (op x2 x0)))))).trans ((s6_19 x0 (i1 x1 (op x0 (op (op (op x2 x0) x0) (op x2 x0)))) x2 x0) : (op x0 (op (i1 x1 (op x0 (op (op (op x2 x0) x0) (op x2 x0)))) (op x0 (op (op (op x2 x0) x0) (op x2 x0))))) = x2))
    exact (((s6_24 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_24 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op (i3 x3 x1 x2) x2) x1) (op (i3 x3 x1 x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x2) x1) (op x0 x1))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x2) x1) (op x0 x1))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op (op x0 x2) x1) (op x0 x1)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op (op x0 x2) x1) (op x0 x1)) x1 x2) x0 (e6 x1 x2 (op (op (op x0 x2) x1) (op x0 x1)))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) (op x0 (op (op (op x1 x3) x0) (op x1 x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x2) (op x0 (op (op (op x1 x3) x0) (op x1 x0))))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e14 : ∀ (x0 x1 x2 : M), (i3 (op (op (op x0 x1) x2) (op x0 x2)) x2 x1) = x0 := fun x0 x1 x2 => ((e7 x0 x2 x1) : (i3 (op (op (op x0 x1) x2) (op x0 x2)) x2 x1) = x0)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x0 x1) x2) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (op (op x0 x1) x2) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op x0 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e24 x0 x1 x2).symm : (op (op (op x0 x1) x2) (op x0 x2)) = (d1 x0 x1 x2))
  have e26 : ∀ (x0 x1 x2 : M), (i3 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x2 x1)) (e24 x0 x1 x2)) : (i3 (d1 x0 x1 x2) x2 x1) = (i3 (op (op (op x0 x1) x2) (op x0 x2)) x2 x1)).trans ((e14 x0 x1 x2) : (i3 (op (op (op x0 x1) x2) (op x0 x2)) x2 x1) = x0))
  have e31 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x2 x1)) x1 (i2 x0 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op (op h x1) (op x2 x1)) x1 (i2 x0 x2))) (e11 x2 x0).symm) : (i3 (op (op x0 x1) (op x2 x1)) x1 (i2 x0 x2)) = (i3 (op (op (op x2 (i2 x0 x2)) x1) (op x2 x1)) x1 (i2 x0 x2))).trans ((e14 x2 (i2 x0 x2) x1) : (i3 (op (op (op x2 (i2 x0 x2)) x1) (op x2 x1)) x1 (i2 x0 x2)) = x2))
  have e37 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) (op x0 x2)) = (op (op x0 x1) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x0 x2))) (e25 x0 x1 x2).symm) : (i1 (d1 x0 x1 x2) (op x0 x2)) = (i1 (op (op (op x0 x1) x2) (op x0 x2)) (op x0 x2))).trans ((e10 (op (op x0 x1) x2) (op x0 x2)) : (i1 (op (op (op x0 x1) x2) (op x0 x2)) (op x0 x2)) = (op (op x0 x1) x2)))
  have e45 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x2)) x2 (i2 (i1 x0 x2) x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h (op x1 x2)) x2 (i2 (i1 x0 x2) x1))) (e9 x0 x2).symm) : (i3 (op x0 (op x1 x2)) x2 (i2 (i1 x0 x2) x1)) = (i3 (op (op (i1 x0 x2) x2) (op x1 x2)) x2 (i2 (i1 x0 x2) x1))).trans ((e31 (i1 x0 x2) x2 x1) : (i3 (op (op (i1 x0 x2) x2) (op x1 x2)) x2 (i2 (i1 x0 x2) x1)) = x1))
  have e76 : ∀ (x0 x1 x2 : M), (i3 x0 x1 (i2 (i1 (i1 x0 (op x2 x1)) x1) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x1 (i2 (i1 (i1 x0 (op x2 x1)) x1) x2))) (e9 x0 (op x2 x1)).symm) : (i3 x0 x1 (i2 (i1 (i1 x0 (op x2 x1)) x1) x2)) = (i3 (op (i1 x0 (op x2 x1)) (op x2 x1)) x1 (i2 (i1 (i1 x0 (op x2 x1)) x1) x2))).trans ((e45 (i1 x0 (op x2 x1)) x2 x1) : (i3 (op (i1 x0 (op x2 x1)) (op x2 x1)) x1 (i2 (i1 (i1 x0 (op x2 x1)) x1) x2)) = x2))
  have e87 : ∀ (x0 x1 x3 : M), (i2 (i1 (i1 x0 (op (i3 x0 x1 x3) x1)) x1) (i3 x0 x1 x3)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i3 x0 x1 h)) (fun (h : M) => ⟨(i2 (i1 (i1 x0 (op h x1)) x1) h), (e76 x0 x1 h)⟩) (i2 (i1 (i1 x0 (op (i3 x0 x1 x3) x1)) x1) (i3 x0 x1 x3)) x3 (e76 x0 x1 (i3 x0 x1 x3))
  have e88 : ∀ (x0 x1 x2 : M), (i2 (i1 (i1 x0 (op (i3 x0 x1 x2) x1)) x1) (i3 x0 x1 x2)) = x2 := fun x0 x1 x2 => ((e87 x0 x1 x2) : (i2 (i1 (i1 x0 (op (i3 x0 x1 x2) x1)) x1) (i3 x0 x1 x2)) = x2)
  have e93 : ∀ (x0 x1 x2 : M), (op (i3 x0 x1 x2) x2) = (i1 (i1 x0 (op (i3 x0 x1 x2) x1)) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i3 x0 x1 x2) h)) (e88 x0 x1 x2).symm) : (op (i3 x0 x1 x2) x2) = (op (i3 x0 x1 x2) (i2 (i1 (i1 x0 (op (i3 x0 x1 x2) x1)) x1) (i3 x0 x1 x2)))).trans ((e11 (i3 x0 x1 x2) (i1 (i1 x0 (op (i3 x0 x1 x2) x1)) x1)) : (op (i3 x0 x1 x2) (i2 (i1 (i1 x0 (op (i3 x0 x1 x2) x1)) x1) (i3 x0 x1 x2))) = (i1 (i1 x0 (op (i3 x0 x1 x2) x1)) x1)))
  have e1231 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) (op x0 (d1 x1 x3 x0)))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x2) (op x0 h)))) (e25 x1 x3 x0).symm) : (op x0 (op (op x1 x2) (op x0 (d1 x1 x3 x0)))) = (op x0 (op (op x1 x2) (op x0 (op (op (op x1 x3) x0) (op x1 x0)))))).trans ((e8 x0 x1 x2 x3) : (op x0 (op (op x1 x2) (op x0 (op (op (op x1 x3) x0) (op x1 x0))))) = x1))
  have e1232 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 x4) x2) (op x0 (d1 (op x0 x4) x3 x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x2) (op x0 (d1 h x3 x0))), (e1231 x0 h x2 x3)⟩) (op (op (op x0 x4) x2) (op x0 (d1 (op x0 x4) x3 x0))) x4 (e1231 x0 (op x0 x4) x2 x3)
  obtain ⟨d2, e1233⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x0) (op x1 (d1 x0 x0 x1))) := ⟨fun x0 x1 => (op (op x0 x0) (op x1 (d1 x0 x0 x1))), fun x0 x1 => rfl⟩
  have e1235 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e1233 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (op x1 x1) (op x0 (d1 x1 x1 x0))))).trans ((e1231 x0 x1 x1 x1) : (op x0 (op (op x1 x1) (op x0 (d1 x1 x1 x0)))) = x1))
  have e1237 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) x2) (op x0 (d1 (op x0 x1) x3 x0))) = x1 := fun x0 x1 x2 x3 => ((e1232 x0 x2 x3 x1) : (op (op (op x0 x1) x2) (op x0 (d1 (op x0 x1) x3 x0))) = x1)
  have e1416 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d1 (op x0 x1) x2 x0)) = x1 := fun x0 x1 x2 => (((e25 x0 x1 (d1 (op x0 x1) x2 x0)).symm : (d1 x0 x1 (d1 (op x0 x1) x2 x0)) = (op (op (op x0 x1) (d1 (op x0 x1) x2 x0)) (op x0 (d1 (op x0 x1) x2 x0)))).trans ((e1237 x0 x1 (d1 (op x0 x1) x2 x0) x2) : (op (op (op x0 x1) (d1 (op x0 x1) x2 x0)) (op x0 (d1 (op x0 x1) x2 x0))) = x1))
  have e1461 : ∀ (x0 x1 x2 : M), (i3 x0 (d1 (op x1 x0) x2 x1) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (d1 (op x1 x0) x2 x1) x0)) (e1416 x1 x0 x2).symm) : (i3 x0 (d1 (op x1 x0) x2 x1) x0) = (i3 (d1 x1 x0 (d1 (op x1 x0) x2 x1)) (d1 (op x1 x0) x2 x1) x0)).trans ((e26 x1 x0 (d1 (op x1 x0) x2 x1)) : (i3 (d1 x1 x0 (d1 (op x1 x0) x2 x1)) (d1 (op x1 x0) x2 x1) x0) = x1))
  have e1480 : ∀ (x0 x2 x3 : M), (d1 (op (i3 x0 x3 x0) x0) x2 (i3 x0 x3 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i3 x0 h x0)) (fun (h : M) => ⟨(d1 (op h x0) x2 h), (e1461 x0 h x2)⟩) (d1 (op (i3 x0 x3 x0) x0) x2 (i3 x0 x3 x0)) x3 (e1461 x0 (i3 x0 x3 x0) x2)
  obtain ⟨d3, e1481⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x0 x1) x0 x0) := ⟨fun x0 x1 => (d1 (op x0 x1) x0 x0), fun x0 x1 => rfl⟩
  have e1482 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0 x0) = (d3 x0 x1) := fun x0 x1 => ((e1481 x0 x1).symm : (d1 (op x0 x1) x0 x0) = (d3 x0 x1))
  have e1484 : ∀ (x0 x1 : M), (d3 (i3 x0 x1 x0) x0) = x1 := fun x0 x1 => (((e1481 (i3 x0 x1 x0) x0) : (d3 (i3 x0 x1 x0) x0) = (d1 (op (i3 x0 x1 x0) x0) (i3 x0 x1 x0) (i3 x0 x1 x0))).trans ((e1480 x0 (i3 x0 x1 x0) x1) : (d1 (op (i3 x0 x1 x0) x0) (i3 x0 x1 x0) (i3 x0 x1 x0)) = x1))
  have e1510 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2 x0) = (d3 x0 x1) := fun x0 x1 x2 => (((e1484 x1 (d1 (op x0 x1) x2 x0)).symm : (d1 (op x0 x1) x2 x0) = (d3 (i3 x1 (d1 (op x0 x1) x2 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e1461 x1 x0 x2)) : (d3 (i3 x1 (d1 (op x0 x1) x2 x0) x1) x1) = (d3 x0 x1)))
  have e1527 : ∀ (x0 x1 : M), (d3 x0 (d2 x1 x0)) = (d1 x1 x0 x0) := fun x0 x1 => (((e1482 x0 (d2 x1 x0)).symm : (d3 x0 (d2 x1 x0)) = (d1 (op x0 (d2 x1 x0)) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e1235 x0 x1)) : (d1 (op x0 (d2 x1 x0)) x0 x0) = (d1 x1 x0 x0)))
  have e1540 : ∀ (x0 x1 x2 : M), (i3 (d3 x0 x1) x0 x2) = (op x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x0 x2)) (e1510 x0 x1 x2).symm) : (i3 (d3 x0 x1) x0 x2) = (i3 (d1 (op x0 x1) x2 x0) x0 x2)).trans ((e26 (op x0 x1) x2 x0) : (i3 (d1 (op x0 x1) x2 x0) x0 x2) = (op x0 x1)))
  have e1565 : ∀ (x0 x1 x2 : M), (i3 (d1 x0 x1 x1) x1 x2) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i3 h x1 x2)) (e1527 x1 x0).symm) : (i3 (d1 x0 x1 x1) x1 x2) = (i3 (d3 x1 (d2 x0 x1)) x1 x2)).trans ((e1540 x1 (d2 x0 x1) x2) : (i3 (d3 x1 (d2 x0 x1)) x1 x2) = (op x1 (d2 x0 x1)))).trans ((e1235 x1 x0) : (op x1 (d2 x0 x1)) = x0))
  have e1610 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (op h x1)) (e1565 x0 x2 x1).symm) : (op x0 x1) = (op (i3 (d1 x0 x2 x2) x2 x1) x1)).trans ((e93 (d1 x0 x2 x2) x2 x1) : (op (i3 (d1 x0 x2 x2) x2 x1) x1) = (i1 (i1 (d1 x0 x2 x2) (op (i3 (d1 x0 x2 x2) x2 x1) x2)) x2))).trans ((congrArg (fun (h : M) => (i1 (i1 (d1 x0 x2 x2) (op h x2)) x2)) (e1565 x0 x2 x1)) : (i1 (i1 (d1 x0 x2 x2) (op (i3 (d1 x0 x2 x2) x2 x1) x2)) x2) = (i1 (i1 (d1 x0 x2 x2) (op x0 x2)) x2))).trans ((congrArg (fun (h : M) => (i1 h x2)) (e37 x0 x2 x2)) : (i1 (i1 (d1 x0 x2 x2) (op x0 x2)) x2) = (i1 (op (op x0 x2) x2) x2))).trans ((e10 (op x0 x2) x2) : (i1 (op (op x0 x2) x2) x2) = (op x0 x2)))
  have e1656 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e1610 x0 (op (op x2 x0) (op x0 (d1 x2 x0 x0))) x1).symm : (op x0 x1) = (op x0 (op (op x2 x0) (op x0 (d1 x2 x0 x0))))).trans ((e1231 x0 x2 x0 x0) : (op x0 (op (op x2 x0) (op x0 (d1 x2 x0 x0)))) = x2))
  intro ua ub
  exact (e1656 ua ua ua).symm.trans (e1656 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x2) (op x1 (op (op (op x0 x3) x1) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

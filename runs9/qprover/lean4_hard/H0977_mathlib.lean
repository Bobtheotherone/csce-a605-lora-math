import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x3 x2))) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x3 x2))) (op x1 x0)) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x2 x1))) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 (op x2 x1))) (op x0 x3)) x0) (op x0 x0)) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op c910 (op c900 (op c900 c900))) (op c910 c900)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c900 (op c900 c900))) h) c910) (op c910 c910))) s2_4) : (op (op (op (op c910 (op c900 (op c900 c900))) (op c910 c900)) c910) (op c910 c910)) = (op (op (op (op c910 (op c900 (op c900 c900))) (op c910 c901)) c910) (op c910 c910)))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op (op c910 (op c900 (op c900 c900))) (op c910 c901)) c910) (op c910 c910)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x2 x1))) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 (op x2 x1))) (op x0 x3)) x0) (op x0 x0)) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_8 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s4_15 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op (op x1 x1) x2)) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op (op x1 x1) h)) (op x0 x3)) x0) (op x0 x0))) (s4_5 x1 x0 x0 x2).symm) : (op (op (op (op x0 (op (op x1 x1) x2)) (op x0 x3)) x0) (op x0 x0)) = (op (op (op (op x0 (op (op x1 x1) (op (op (op (op x1 (op x0 (op x0 x0))) (op x1 x2)) x1) (op x1 x1)))) (op x0 x3)) x0) (op x0 x0))).trans ((s4_5 x0 (op x1 x1) (op (op (op x1 (op x0 (op x0 x0))) (op x1 x2)) x1) x3) : (op (op (op (op x0 (op (op x1 x1) (op (op (op (op x1 (op x0 (op x0 x0))) (op x1 x2)) x1) (op x1 x1)))) (op x0 x3)) x0) (op x0 x0)) = x3))
    have s4_28 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x0 x2)) x0) (op x0 x0))) (s4_6 (op x0 x0) x1).symm) : (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = (op (op (op (op x0 (op (op x0 x0) (i1 x1 (op x0 x0)))) (op x0 x2)) x0) (op x0 x0))).trans ((s4_15 x0 x0 (i1 x1 (op x0 x0)) x2) : (op (op (op (op x0 (op (op x0 x0) (i1 x1 (op x0 x0)))) (op x0 x2)) x0) (op x0 x0)) = x2))
    have s4_30 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) (op x1 x1))) (s4_6 x1 x0).symm) : (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1))).trans ((s4_28 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1)) = x2))
    have s4_38 : c900 = c901 := ((((s4_30 c900 c910 c900).symm : c900 = (op (op (op c900 (op c910 c900)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op h c910) (op c910 c910))) s4_8) : (op (op (op c900 (op c910 c900)) c910) (op c910 c910)) = (op (op (op c901 (op c910 c901)) c910) (op c910 c910)))).trans ((s4_30 c901 c910 c901) : (op (op (op c901 (op c910 c901)) c910) (op c910 c910)) = c901))
    exact (s4_38 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 (i2 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x2 x1))) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 (op x2 x1))) (op x0 x3)) x0) (op x0 x0)) = x3)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x1 (i2 x0 x1))) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op x1 (i2 x0 x1))) = x0)
  have e19 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 (op x1 (op x2 x1))) (op x0 (op x4 (op x0 x0)))) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 (op x1 (op x2 x1))) (op x0 h)) x0), (e6 x0 x1 x2 h)⟩) (op (op (op x0 (op x1 (op x2 x1))) (op x0 (op x4 (op x0 x0)))) x0) x4 (e6 x0 x1 x2 (op x4 (op x0 x0)))
  obtain ⟨d1, e20⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e20 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) x1) (op x1 x1))).trans ((e6 x1 x0 x0 x0) : (op (op (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e23 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e20 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) (op x0 (op x1 x1))))) (op x1 (op x0 (op x1 x1)))) x1)).trans ((e19 x1 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x0) : (op (op (op x1 (op (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) (op x0 (op x1 x1))))) (op x1 (op x0 (op x1 x1)))) x1) = x0))
  have e24 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 (op x2 x1))) (op x0 (op x3 (op x0 x0)))) x0) = x3 := fun x0 x1 x2 x3 => ((e19 x0 x1 x2 x3) : (op (op (op x0 (op x1 (op x2 x1))) (op x0 (op x3 (op x0 x0)))) x0) = x3)
  obtain ⟨d2, e26⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x0 (op x0 x0))) (op x1 x0)), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (e26 x0 x1)) : (op (op (d2 x0 x1) x1) (op x1 x1)) = (op (op (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) x1) (op x1 x1))).trans ((e6 x1 x0 x0 x0) : (op (op (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e43 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e8 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e22 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e48 : ∀ (x1 x2 : M), (op (d2 (op x2 (op x1 x1)) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (d2 h x1) x1), (e28 h x1)⟩) (op (d2 (op x2 (op x1 x1)) x1) x1) x2 (e28 (op x2 (op x1 x1)) x1)
  have e49 : ∀ (x0 x1 : M), (op (d2 (op x0 (op x1 x1)) x1) x1) = x0 := fun x0 x1 => ((e48 x1 x0) : (op (d2 (op x0 (op x1 x1)) x1) x1) = x0)
  obtain ⟨d3, e56⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e57 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e56 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d3 x0 x1))
  have e76 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e57 x0 x1).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x0 x1) (op x1 x1)) x1)).trans ((e23 (op x0 x1) x1) : (d1 (op (op x0 x1) (op x1 x1)) x1) = (op x0 x1)))
  have e80 : ∀ (x0 x1 : M), (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (op x0 (op x1 x1)) x1))) (e49 x0 x1).symm) : (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = (i1 (op (d2 (op x0 (op x1 x1)) x1) x1) (d2 (op x0 (op x1 x1)) x1))).trans ((e8 (d2 (op x0 (op x1 x1)) x1) x1) : (i1 (op (d2 (op x0 (op x1 x1)) x1) x1) (d2 (op x0 (op x1 x1)) x1)) = x1))
  have e104 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e43 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e23 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  obtain ⟨d4, e140⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 (op x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (d2 (op x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e142 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e140 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (d2 (op x0 (op x1 x1)) x1))).trans ((e80 x0 x1) : (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = x1))
  have e149 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e142 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (i1 x1 (d4 x0 x1)))).trans ((e7 (d4 x0 x1) x1) : (op (d4 x0 x1) (i1 x1 (d4 x0 x1))) = x1))
  have e197 : ∀ (x1 x2 x3 : M), (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (d1 x1 x2))), (e104 h x1 x2)⟩) (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) x3 (e104 (d1 x3 x2) x1 x2)
  obtain ⟨d5, e198⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e200 : ∀ (x0 x1 : M), (d1 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e198 x0 x1)) : (d1 (d5 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e104 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e201 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e198 (d1 x0 x1) x1) : (d5 (d1 x0 x1) x1) = (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)))).trans ((e197 (d1 x0 x1) x1 x0) : (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1))) = x0))
  have e206 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e200 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d5 x0 x1) x1) (op x1 x1))).trans ((e22 (d5 x0 x1) x1) : (op (d1 (d5 x0 x1) x1) (op x1 x1)) = (d5 x0 x1)))
  have e218 : ∀ (x0 x1 : M), (d5 (op x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e76 x0 x1).symm) : (d5 (op x0 x1) x1) = (d5 (d1 (d3 x0 x1) x1) x1)).trans ((e201 (d3 x0 x1) x1) : (d5 (d1 (d3 x0 x1) x1) x1) = (d3 x0 x1)))
  have e4276 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 (op x2 x1))) (op x0 (d5 x3 x0))) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 (op x2 x1))) (op x0 h)) x0)) (e206 x3 x0).symm) : (op (op (op x0 (op x1 (op x2 x1))) (op x0 (d5 x3 x0))) x0) = (op (op (op x0 (op x1 (op x2 x1))) (op x0 (op x3 (op x0 x0)))) x0)).trans ((e24 x0 x1 x2 x3) : (op (op (op x0 (op x1 (op x2 x1))) (op x0 (op x3 (op x0 x0)))) x0) = x3))
  have e4277 : ∀ (x0 x1 x2 x4 : M), (op (op x0 (op x1 (op x2 x1))) (op x0 (d5 (op x4 x0) x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x1 (op x2 x1))) (op x0 (d5 h x0))), (e4276 x0 x1 x2 h)⟩) (op (op x0 (op x1 (op x2 x1))) (op x0 (d5 (op x4 x0) x0))) x4 (e4276 x0 x1 x2 (op x4 x0))
  have e4278 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 (op x2 x1))) (op x0 (d3 x3 x0))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x1 (op x2 x1))) (op x0 h))) (e218 x3 x0).symm) : (op (op x0 (op x1 (op x2 x1))) (op x0 (d3 x3 x0))) = (op (op x0 (op x1 (op x2 x1))) (op x0 (d5 (op x3 x0) x0)))).trans ((e4277 x0 x1 x2 x3) : (op (op x0 (op x1 (op x2 x1))) (op x0 (d5 (op x3 x0) x0))) = x3))
  have e4326 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (d3 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x0 (d3 x2 x0)))) (e9 x1 x0).symm) : (op (op x0 x1) (op x0 (d3 x2 x0))) = (op (op x0 (op (i2 x1 x0) (op x0 (i2 x1 x0)))) (op x0 (d3 x2 x0)))).trans ((e4278 x0 (i2 x1 x0) x0 x2) : (op (op x0 (op (i2 x1 x0) (op x0 (i2 x1 x0)))) (op x0 (d3 x2 x0))) = x2))
  have e4448 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d3 x2 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (d3 x2 x1)))) (e7 x1 x0).symm) : (op x0 (op x1 (d3 x2 x1))) = (op (op x1 (i1 x0 x1)) (op x1 (d3 x2 x1)))).trans ((e4326 x1 (i1 x0 x1) x2) : (op (op x1 (i1 x0 x1)) (op x1 (d3 x2 x1))) = x2))
  have e4556 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e149 (op x0 (d3 x1 x0)) x0).symm : x0 = (op (d4 (op x0 (d3 x1 x0)) x0) (op x0 (d3 x1 x0)))).trans ((e4448 (d4 (op x0 (d3 x1 x0)) x0) x0 x1) : (op (d4 (op x0 (d3 x1 x0)) x0) (op x0 (d3 x1 x0))) = x1))
  intro ua ub
  exact (e4556 ua ua).symm.trans (e4556 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x3 x2))) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

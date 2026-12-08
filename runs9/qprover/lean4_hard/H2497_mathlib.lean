import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x2 x2) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x2 x2) (op x0 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x2) (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x2) (op x1 x0))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 c910) (op c910 (op (op c900 c910) (op (op c900 c900) (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op c910 (op h (op (op c900 c900) (op c900 c910)))))) s2_4) : (op (op c910 c910) (op c910 (op (op c900 c910) (op (op c900 c900) (op c900 c910))))) = (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c900 c900) (op c900 c910))))))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c900 c900) h))))) s2_4) : (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c900 c900) (op c900 c910))))) = (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c900 c900) (op c901 c910))))))).trans ((s2_3 c910 c901 c900) : (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c900 c900) (op c901 c910))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) (op (op c911 c911) (op c900 c910))) = (op (op c901 c910) (op (op c911 c911) (op c901 c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x2) (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x2) (op x1 x0))))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
    have s4_8 : (op (op c900 c910) (op (op c911 c911) (op c900 c910))) = (op (op c901 c910) (op (op c911 c911) (op c901 c910))) := (hyp : (op (op c900 c910) (op (op c911 c911) (op c900 c910))) = (op (op c901 c910) (op (op c911 c911) (op c901 c910))))
    have s4_9 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op x1 (op (op x2 x2) x1)))) = (i1 x1 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op x1 (op (op x2 x2) h))))) (s4_6 x1 x0).symm) : (op (op x0 x0) (op x0 (op x1 (op (op x2 x2) x1)))) = (op (op x0 x0) (op x0 (op x1 (op (op x2 x2) (op (i1 x1 x0) x0)))))).trans ((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op h (op (op x2 x2) (op (i1 x1 x0) x0)))))) (s4_6 x1 x0).symm) : (op (op x0 x0) (op x0 (op x1 (op (op x2 x2) (op (i1 x1 x0) x0))))) = (op (op x0 x0) (op x0 (op (op (i1 x1 x0) x0) (op (op x2 x2) (op (i1 x1 x0) x0))))))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op (op x0 x0) (op x0 (op (op (i1 x1 x0) x0) (op (op x2 x2) (op (i1 x1 x0) x0))))) = (i1 x1 x0)))
    have s4_21 : ∀ (x0 : M), (i1 (op c900 c910) x0) = (i1 (op c901 c910) x0) := fun x0 => ((((s4_9 x0 (op c900 c910) c911).symm : (i1 (op c900 c910) x0) = (op (op x0 x0) (op x0 (op (op c900 c910) (op (op c911 c911) (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) s4_8) : (op (op x0 x0) (op x0 (op (op c900 c910) (op (op c911 c911) (op c900 c910))))) = (op (op x0 x0) (op x0 (op (op c901 c910) (op (op c911 c911) (op c901 c910))))))).trans ((s4_9 x0 (op c901 c910) c911) : (op (op x0 x0) (op x0 (op (op c901 c910) (op (op c911 c911) (op c901 c910))))) = (i1 (op c901 c910) x0)))
    have s4_25 : c900 = c901 := ((((s4_7 c900 c910).symm : c900 = (i1 (op c900 c910) c910)).trans ((s4_21 c910) : (i1 (op c900 c910) c910) = (i1 (op c901 c910) c910))).trans ((s4_7 c901 c910) : (i1 (op c901 c910) c910) = c901))
    exact (s4_25 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x1) (op (op x2 x2) (op (i2 x3 x1 x2) x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op (op x2 x2) (op x0 x1)))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op (op x2 x2) (op x0 x1)))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) (op (op x2 x2) (op x0 x1))) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x0 x1) (op (op x2 x2) (op x0 x1))) x1 x2) x0 (e4 x1 x2 (op (op x0 x1) (op (op x2 x2) (op x0 x1))))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x2) (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x2) (op x1 x0))))) = x1)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) (op (op x2 x2) (op x0 x1))) x1 x2) = x0 := fun x0 x1 x2 => ((e5 x0 x1 x2) : (i2 (op (op x0 x1) (op (op x2 x2) (op x0 x1))) x1 x2) = x0)
  have e13 : ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x1) (op (op x2 x2) (op (i2 x3 x1 x2) x1))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i2 h x1 x2)) (fun (h : M) => ⟨(op (op h x1) (op (op x2 x2) (op h x1))), (e10 h x1 x2)⟩) (op (op (i2 x3 x1 x2) x1) (op (op x2 x2) (op (i2 x3 x1 x2) x1))) x3 (e10 (i2 x3 x1 x2) x1 x2)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op (op x2 x2) (op x0 x1))) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op (op x2 x2) (op x0 x1))), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x2 x2) (op x0 x1))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e14 x0 x1 x2).symm : (op (op x0 x1) (op (op x2 x2) (op x0 x1))) = (d1 x0 x1 x2))
  have e17 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e14 (i2 x0 x1 x2) x1 x2) : (d1 (i2 x0 x1 x2) x1 x2) = (op (op (i2 x0 x1 x2) x1) (op (op x2 x2) (op (i2 x0 x1 x2) x1)))).trans ((e13 x1 x2 x0) : (op (op (i2 x0 x1 x2) x1) (op (op x2 x2) (op (i2 x0 x1 x2) x1))) = x0))
  have e18 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op (op x1 x1) x0)) x2 x1) = (i1 x0 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i2 (op x0 (op (op x1 x1) h)) x2 x1)) (e7 x0 x2).symm) : (i2 (op x0 (op (op x1 x1) x0)) x2 x1) = (i2 (op x0 (op (op x1 x1) (op (i1 x0 x2) x2))) x2 x1)).trans ((congrArg (fun (h : M) => (i2 (op h (op (op x1 x1) (op (i1 x0 x2) x2))) x2 x1)) (e7 x0 x2).symm) : (i2 (op x0 (op (op x1 x1) (op (i1 x0 x2) x2))) x2 x1) = (i2 (op (op (i1 x0 x2) x2) (op (op x1 x1) (op (i1 x0 x2) x2))) x2 x1))).trans ((e10 (i1 x0 x2) x2 x1) : (i2 (op (op (i1 x0 x2) x2) (op (op x1 x1) (op (i1 x0 x2) x2))) x2 x1) = (i1 x0 x2)))
  have e25 : ∀ (x0 x1 x2 x3 : M), (i2 (d1 x0 x1 x2) x3 x2) = (i1 (op x0 x1) x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i2 h x3 x2)) (e15 x0 x1 x2).symm) : (i2 (d1 x0 x1 x2) x3 x2) = (i2 (op (op x0 x1) (op (op x2 x2) (op x0 x1))) x3 x2)).trans ((e18 (op x0 x1) x2 x3) : (i2 (op (op x0 x1) (op (op x2 x2) (op x0 x1))) x3 x2) = (i1 (op x0 x1) x3)))
  have e28 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 (op x0 x1) x2) x2 x3) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x2 x3)) (e25 x0 x1 x3 x2).symm) : (d1 (i1 (op x0 x1) x2) x2 x3) = (d1 (i2 (d1 x0 x1 x3) x2 x3) x2 x3)).trans ((e17 (d1 x0 x1 x3) x2 x3) : (d1 (i2 (d1 x0 x1 x3) x2 x3) x2 x3) = (d1 x0 x1 x3)))
  have e30 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1) x1 x2) = (d1 (i1 x0 x3) x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 (i1 h x1) x1 x2)) (e7 x0 x3).symm) : (d1 (i1 x0 x1) x1 x2) = (d1 (i1 (op (i1 x0 x3) x3) x1) x1 x2)).trans ((e28 (i1 x0 x3) x3 x1 x2) : (d1 (i1 (op (i1 x0 x3) x3) x1) x1 x2) = (d1 (i1 x0 x3) x3 x2)))
  have e47 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (d1 x1 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (e15 x1 x0 x2).symm) : (op (op x0 x0) (op x0 (d1 x1 x0 x2))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x2) (op x1 x0)))))).trans ((e6 x0 x1 x2) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x2) (op x1 x0))))) = x1))
  have e48 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op (op x0 x0) x3) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e47 x0 h x2)⟩) (op x0 (d1 (op (op x0 x0) x3) x0 x2)) x3 (e47 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d2, e49⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e51 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e49 x1 x0)) : (op (op x0 x0) (d2 x1 x0)) = (op (op x0 x0) (op x0 (d1 x1 x0 x1)))).trans ((e47 x0 x1 x1) : (op (op x0 x0) (op x0 (d1 x1 x0 x1))) = x1))
  have e52 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e49 (op (op x0 x0) x1) x0) : (d2 (op (op x0 x0) x1) x0) = (op x0 (d1 (op (op x0 x0) x1) x0 (op (op x0 x0) x1)))).trans ((e48 x0 (op (op x0 x0) x1) x1) : (op x0 (d1 (op (op x0 x0) x1) x0 (op (op x0 x0) x1))) = x1))
  have e54 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x0) (op x0 x3)) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op x0 h))) (fun (h : M) => ⟨(d1 h x0 x2), (e47 x0 h x2)⟩) (d1 (op (op x0 x0) (op x0 x3)) x0 x2) x3 (e47 x0 (op (op x0 x0) (op x0 x3)) x2)
  have e55 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x0) (op x0 x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e54 x0 x2 x1) : (d1 (op (op x0 x0) (op x0 x1)) x0 x2) = x1)
  have e69 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d2 x1 x0)) := fun x0 x1 => (((e8 (op x0 x0) (d2 x1 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (d2 x1 x0)) (d2 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d2 x1 x0))) (e51 x0 x1)) : (i1 (op (op x0 x0) (d2 x1 x0)) (d2 x1 x0)) = (i1 x1 (d2 x1 x0))))
  have e78 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x0 x2)) = (d2 x1 x0) := fun x0 x1 x2 => (((e52 x0 (op x0 (d1 x1 x0 x2))).symm : (op x0 (d1 x1 x0 x2)) = (d2 (op (op x0 x0) (op x0 (d1 x1 x0 x2))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e47 x0 x1 x2)) : (d2 (op (op x0 x0) (op x0 (d1 x1 x0 x2))) x0) = (d2 x1 x0)))
  have e111 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e47 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op x1 x1) (op x1 (d1 x0 x1 x3))) x1 x2)).trans ((e55 x1 (d1 x0 x1 x3) x2) : (d1 (op (op x1 x1) (op x1 (d1 x0 x1 x3))) x1 x2) = (d1 x0 x1 x3)))
  have e130 : ∀ (x0 x1 x2 : M), (op (i1 x0 (d2 x0 x1)) (d2 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d2 x2 x1))) (e69 x1 x0).symm) : (op (i1 x0 (d2 x0 x1)) (d2 x2 x1)) = (op (op x1 x1) (d2 x2 x1))).trans ((e51 x1 x2) : (op (op x1 x1) (d2 x2 x1)) = x2))
  have e132 : ∀ (x0 x1 x2 : M), (d2 (op (i1 x0 (d2 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op h x2) x1)) (e69 x1 x0).symm) : (d2 (op (i1 x0 (d2 x0 x1)) x2) x1) = (d2 (op (op x1 x1) x2) x1)).trans ((e52 x1 x2) : (d2 (op (op x1 x1) x2) x1) = x2))
  have e135 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 (d2 x0 (op x1 x1))) x1 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e69 (op x1 x1) x0).symm) : (d1 (i1 x0 (d2 x0 (op x1 x1))) x1 x2) = (d1 (op (op x1 x1) (op x1 x1)) x1 x2)).trans ((e55 x1 x1 x2) : (d1 (op (op x1 x1) (op x1 x1)) x1 x2) = x1))
  have e138 : ∀ (x0 x1 x2 x3 : M), (d1 (i2 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e111 (i2 x0 x1 x2) x1 x2 x3).symm : (d1 (i2 x0 x1 x2) x1 x3) = (d1 (i2 x0 x1 x2) x1 x2)).trans ((e17 x0 x1 x2) : (d1 (i2 x0 x1 x2) x1 x2) = x0))
  have e160 : ∀ (x1 x2 x3 x4 : M), (i2 (d1 x4 x1 x3) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d1 h x1 x3)) (fun (h : M) => ⟨(i2 h x1 x2), (e138 h x1 x2 x3)⟩) (i2 (d1 x4 x1 x3) x1 x2) x4 (e138 (d1 x4 x1 x3) x1 x2 x3)
  have e161 : ∀ (x0 x1 x2 x3 : M), (i2 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e160 x1 x3 x2 x0) : (i2 (d1 x0 x1 x2) x1 x3) = x0)
  have e170 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1) (d1 x0 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d1 x0 x1 x2))) (e78 x1 x0 x2).symm) : (i1 (d2 x0 x1) (d1 x0 x1 x2)) = (i1 (op x1 (d1 x0 x1 x2)) (d1 x0 x1 x2))).trans ((e8 x1 (d1 x0 x1 x2)) : (i1 (op x1 (d1 x0 x1 x2)) (d1 x0 x1 x2)) = x1))
  obtain ⟨d3, e202⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (i1 x0 (d2 x0 x1)) x0) := ⟨fun x0 x1 => (op (i1 x0 (d2 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e204 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e202 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (i1 x0 (d2 x0 x1)) x0) x1)).trans ((e132 x0 x1 x0) : (d2 (op (i1 x0 (d2 x0 x1)) x0) x1) = x0))
  have e214 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e204 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d2 (d3 x1 x0) x0))).trans ((e51 x0 (d3 x1 x0)) : (op (op x0 x0) (d2 (d3 x1 x0) x0)) = (d3 x1 x0)))
  have e217 : ∀ (x0 x1 x2 : M), (i1 x0 (d1 (d3 x0 x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d1 (d3 x0 x1) x1 x2))) (e204 x0 x1).symm) : (i1 x0 (d1 (d3 x0 x1) x1 x2)) = (i1 (d2 (d3 x0 x1) x1) (d1 (d3 x0 x1) x1 x2))).trans ((e170 (d3 x0 x1) x1 x2) : (i1 (d2 (d3 x0 x1) x1) (d1 (d3 x0 x1) x1 x2)) = x1))
  have e219 : ∀ (x0 x1 x2 : M), (op (i1 x0 (d2 x0 x1)) x2) = (d3 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i1 x0 (d2 x0 x1)) h)) (e204 x2 x1).symm) : (op (i1 x0 (d2 x0 x1)) x2) = (op (i1 x0 (d2 x0 x1)) (d2 (d3 x2 x1) x1))).trans ((e130 x0 x1 (d3 x2 x1)) : (op (i1 x0 (d2 x0 x1)) (d2 (d3 x2 x1) x1)) = (d3 x2 x1)))
  have e242 : ∀ (x0 x2 x3 : M), (d1 (d3 x0 (i1 x0 x3)) (i1 x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d1 (d3 x0 h) h x2), (e217 x0 h x2)⟩) (d1 (d3 x0 (i1 x0 x3)) (i1 x0 x3) x2) x3 (e217 x0 (i1 x0 x3) x2)
  obtain ⟨d4, e243⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (d3 x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (d3 x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e245 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e243 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (d1 (d3 x0 x1) x1 x1))).trans ((e217 x0 x1 x1) : (i1 x0 (d1 (d3 x0 x1) x1 x1)) = x1))
  have e246 : ∀ (x0 x1 : M), (d4 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e243 (i1 x0 x1) x0) : (d4 (i1 x0 x1) x0) = (d1 (d3 x0 (i1 x0 x1)) (i1 x0 x1) (i1 x0 x1))).trans ((e242 x0 (i1 x0 x1) x1) : (d1 (d3 x0 (i1 x0 x1)) (i1 x0 x1) (i1 x0 x1)) = x1))
  have e252 : ∀ (x0 x1 : M), (op x0 (d4 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d4 x0 x1))) (e245 x1 x0).symm) : (op x0 (d4 x0 x1)) = (op (i1 x1 (d4 x0 x1)) (d4 x0 x1))).trans ((e7 x1 (d4 x0 x1)) : (op (i1 x1 (d4 x0 x1)) (d4 x0 x1)) = x1))
  have e257 : ∀ (x0 x1 : M), (d4 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (op x0 x1))) (e8 x0 x1).symm) : (d4 x0 (op x0 x1)) = (d4 (i1 (op x0 x1) x1) (op x0 x1))).trans ((e246 (op x0 x1) x1) : (d4 (i1 (op x0 x1) x1) (op x0 x1)) = x1))
  have e352 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (i1 (d3 x0 (op x0 x0)) x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i2 h x1 x2)) (e135 x0 x0 x2).symm) : (i2 x0 x1 x2) = (i2 (d1 (i1 x0 (d2 x0 (op x0 x0))) x0 x2) x1 x2)).trans ((e25 (i1 x0 (d2 x0 (op x0 x0))) x0 x2 x1) : (i2 (d1 (i1 x0 (d2 x0 (op x0 x0))) x0 x2) x1 x2) = (i1 (op (i1 x0 (d2 x0 (op x0 x0))) x0) x1))).trans ((congrArg (fun (h : M) => (i1 h x1)) (e219 x0 (op x0 x0) x0)) : (i1 (op (i1 x0 (d2 x0 (op x0 x0))) x0) x1) = (i1 (d3 x0 (op x0 x0)) x1)))
  have e389 : ∀ (x0 x1 x2 : M), (d1 (i1 (d3 x0 (op x0 x0)) x1) x1 x2) = x0 := fun x0 x1 x2 => ((((e30 (d3 x0 (op x0 x0)) x0 x2 x1).symm : (d1 (i1 (d3 x0 (op x0 x0)) x1) x1 x2) = (d1 (i1 (d3 x0 (op x0 x0)) x0) x0 x2)).trans ((congrArg (fun (h : M) => (d1 h x0 x2)) (e352 x0 x0 x0).symm) : (d1 (i1 (d3 x0 (op x0 x0)) x0) x0 x2) = (d1 (i2 x0 x0 x0) x0 x2))).trans ((e138 x0 x0 x0 x2) : (d1 (i2 x0 x0 x0) x0 x2) = x0))
  have e443 : ∀ (x1 x2 x3 : M), (i1 (d3 (d1 x3 x1 x2) (op (d1 x3 x1 x2) (d1 x3 x1 x2))) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x1 x2)) (fun (h : M) => ⟨(i1 (d3 h (op h h)) x1), (e389 h x1 x2)⟩) (i1 (d3 (d1 x3 x1 x2) (op (d1 x3 x1 x2) (d1 x3 x1 x2))) x1) x3 (e389 (d1 x3 x1 x2) x1 x2)
  obtain ⟨d5, e444⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (i1 (d3 x0 (op x0 x0)) x1) := ⟨fun x0 x1 => (i1 (d3 x0 (op x0 x0)) x1), fun x0 x1 => rfl⟩
  have e446 : ∀ (x0 x1 x2 : M), (d1 (d5 x0 x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e444 x0 x1)) : (d1 (d5 x0 x1) x1 x2) = (d1 (i1 (d3 x0 (op x0 x0)) x1) x1 x2)).trans ((e389 x0 x1 x2) : (d1 (i1 (d3 x0 (op x0 x0)) x1) x1 x2) = x0))
  have e447 : ∀ (x0 x1 x2 : M), (d5 (d1 x0 x1 x2) x1) = x0 := fun x0 x1 x2 => (((e444 (d1 x0 x1 x2) x1) : (d5 (d1 x0 x1 x2) x1) = (i1 (d3 (d1 x0 x1 x2) (op (d1 x0 x1 x2) (d1 x0 x1 x2))) x1)).trans ((e443 x1 x2 x0) : (i1 (d3 (d1 x0 x1 x2) (op (d1 x0 x1 x2) (d1 x0 x1 x2))) x1) = x0))
  have e448 : ∀ (x1 x2 x3 : M), (d3 (d1 (i1 x3 x1) x1 x2) (op (d1 (i1 x3 x1) x1 x2) (d1 (i1 x3 x1) x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 (i1 h x1) x1 x2)) (fun (h : M) => ⟨(d3 h (op h h)), (e389 h x1 x2)⟩) (d3 (d1 (i1 x3 x1) x1 x2) (op (d1 (i1 x3 x1) x1 x2) (d1 (i1 x3 x1) x1 x2))) x3 (e389 (d1 (i1 x3 x1) x1 x2) x1 x2)
  obtain ⟨d6, e449⟩ : ∃ d6 : M → M, ∀ (x0 : M), (d6 x0) = (d3 x0 (op x0 x0)) := ⟨fun x0 => (d3 x0 (op x0 x0)), fun x0 => rfl⟩
  have e450 : ∀ (x0 : M), (d3 x0 (op x0 x0)) = (d6 x0) := fun x0 => ((e449 x0).symm : (d3 x0 (op x0 x0)) = (d6 x0))
  have e451 : ∀ (x0 x1 x2 : M), (d1 (i1 (d6 x0) x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (i1 h x1) x1 x2)) (e449 x0)) : (d1 (i1 (d6 x0) x1) x1 x2) = (d1 (i1 (d3 x0 (op x0 x0)) x1) x1 x2)).trans ((e389 x0 x1 x2) : (d1 (i1 (d3 x0 (op x0 x0)) x1) x1 x2) = x0))
  have e452 : ∀ (x0 x1 x2 : M), (d6 (d1 (i1 x0 x1) x1 x2)) = x0 := fun x0 x1 x2 => (((e449 (d1 (i1 x0 x1) x1 x2)) : (d6 (d1 (i1 x0 x1) x1 x2)) = (d3 (d1 (i1 x0 x1) x1 x2) (op (d1 (i1 x0 x1) x1 x2) (d1 (i1 x0 x1) x1 x2)))).trans ((e448 x1 x2 x0) : (d3 (d1 (i1 x0 x1) x1 x2) (op (d1 (i1 x0 x1) x1 x2) (d1 (i1 x0 x1) x1 x2))) = x0))
  have e464 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (d5 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x1 x2)) (e446 x0 x1 x0).symm) : (i2 x0 x1 x2) = (i2 (d1 (d5 x0 x1) x1 x0) x1 x2)).trans ((e161 (d5 x0 x1) x1 x0 x2) : (i2 (d1 (d5 x0 x1) x1 x0) x1 x2) = (d5 x0 x1)))
  have e465 : ∀ (x0 x1 : M), (d2 (d5 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e78 x1 (d5 x0 x1) x0).symm : (d2 (d5 x0 x1) x1) = (op x1 (d1 (d5 x0 x1) x1 x0))).trans ((congrArg (fun (h : M) => (op x1 h)) (e446 x0 x1 x0)) : (op x1 (d1 (d5 x0 x1) x1 x0)) = (op x1 x0)))
  have e482 : ∀ (x0 x1 : M), (i1 (d6 x0) x1) = (d5 x0 x1) := fun x0 x1 => (((e447 (i1 (d6 x0) x1) x1 x0).symm : (i1 (d6 x0) x1) = (d5 (d1 (i1 (d6 x0) x1) x1 x0) x1)).trans ((congrArg (fun (h : M) => (d5 h x1)) (e451 x0 x1 x0)) : (d5 (d1 (i1 (d6 x0) x1) x1 x0) x1) = (d5 x0 x1)))
  have e483 : ∀ (x1 x2 x3 : M), (d1 (i1 (d6 x3) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d6 h)) (fun (h : M) => ⟨(d1 (i1 h x1) x1 x2), (e452 h x1 x2)⟩) (d1 (i1 (d6 x3) x1) x1 x2) x3 (e452 (d6 x3) x1 x2)
  obtain ⟨d7, e484⟩ : ∃ d7 : M → M, ∀ (x0 : M), (d7 x0) = (d1 (i1 x0 x0) x0 x0) := ⟨fun x0 => (d1 (i1 x0 x0) x0 x0), fun x0 => rfl⟩
  have e486 : ∀ (x0 : M), (d6 (d7 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d6 h)) (e484 x0)) : (d6 (d7 x0)) = (d6 (d1 (i1 x0 x0) x0 x0))).trans ((e452 x0 x0 x0) : (d6 (d1 (i1 x0 x0) x0 x0)) = x0))
  have e487 : ∀ (x0 : M), (d7 (d6 x0)) = x0 := fun x0 => (((e484 (d6 x0)) : (d7 (d6 x0)) = (d1 (i1 (d6 x0) (d6 x0)) (d6 x0) (d6 x0))).trans ((e483 (d6 x0) (d6 x0) x0) : (d1 (i1 (d6 x0) (d6 x0)) (d6 x0) (d6 x0)) = x0))
  have e502 : ∀ (x0 : M), (d2 (d6 x0) (op x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h (op x0 x0))) (e450 x0).symm) : (d2 (d6 x0) (op x0 x0)) = (d2 (d3 x0 (op x0 x0)) (op x0 x0))).trans ((e204 x0 (op x0 x0)) : (d2 (d3 x0 (op x0 x0)) (op x0 x0)) = x0))
  have e522 : ∀ (x0 x1 : M), (op (d5 x0 x1) x1) = (d6 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e482 x0 x1).symm) : (op (d5 x0 x1) x1) = (op (i1 (d6 x0) x1) x1)).trans ((e7 (d6 x0) x1) : (op (i1 (d6 x0) x1) x1) = (d6 x0)))
  have e526 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) (d6 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d6 x0))) (e482 x0 x1).symm) : (d4 (d5 x0 x1) (d6 x0)) = (d4 (i1 (d6 x0) x1) (d6 x0))).trans ((e246 (d6 x0) x1) : (d4 (i1 (d6 x0) x1) (d6 x0)) = x1))
  have e541 : ∀ (x0 x1 : M), (op (d5 x0 x0) x1) = (d3 x1 (op x0 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h x1)) (e482 x0 x0).symm) : (op (d5 x0 x0) x1) = (op (i1 (d6 x0) x0) x1)).trans ((congrArg (fun (h : M) => (op (i1 (d6 x0) h) x1)) (e502 x0).symm) : (op (i1 (d6 x0) x0) x1) = (op (i1 (d6 x0) (d2 (d6 x0) (op x0 x0))) x1))).trans ((e219 (d6 x0) (op x0 x0) x1) : (op (i1 (d6 x0) (d2 (d6 x0) (op x0 x0))) x1) = (d3 x1 (op x0 x0))))
  have e693 : ∀ (x0 x1 : M), (d4 (d5 x0 x0) (d3 x1 (op x0 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (d5 x0 x0) h)) (e541 x0 x1).symm) : (d4 (d5 x0 x0) (d3 x1 (op x0 x0))) = (d4 (d5 x0 x0) (op (d5 x0 x0) x1))).trans ((e257 (d5 x0 x0) x1) : (d4 (d5 x0 x0) (op (d5 x0 x0) x1)) = x1))
  have e789 : ∀ (x0 x1 x2 : M), (d4 (d5 x0 x0) (d3 x1 (i1 x2 (d2 x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 (d5 x0 x0) (d3 x1 h))) (e69 x0 x2).symm) : (d4 (d5 x0 x0) (d3 x1 (i1 x2 (d2 x2 x0)))) = (d4 (d5 x0 x0) (d3 x1 (op x0 x0)))).trans ((e693 x0 x1) : (d4 (d5 x0 x0) (d3 x1 (op x0 x0))) = x1))
  have e1382 : ∀ (x0 x2 x3 : M), (d3 (d4 (d5 x0 x0) x3) (i1 x2 (d2 x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d4 (d5 x0 x0) h)) (fun (h : M) => ⟨(d3 h (i1 x2 (d2 x2 x0))), (e789 x0 h x2)⟩) (d3 (d4 (d5 x0 x0) x3) (i1 x2 (d2 x2 x0))) x3 (e789 x0 (d4 (d5 x0 x0) x3) x2)
  obtain ⟨d8, e1383⟩ : ∃ d8 : M → M → M, ∀ (x0 x1 : M), (d8 x0 x1) = (d3 x0 (i1 x0 (d2 x0 x1))) := ⟨fun x0 x1 => (d3 x0 (i1 x0 (d2 x0 x1))), fun x0 x1 => rfl⟩
  have e1385 : ∀ (x0 x1 : M), (d4 (d5 x0 x0) (d8 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (d5 x0 x0) h)) (e1383 x1 x0)) : (d4 (d5 x0 x0) (d8 x1 x0)) = (d4 (d5 x0 x0) (d3 x1 (i1 x1 (d2 x1 x0))))).trans ((e789 x0 x1 x1) : (d4 (d5 x0 x0) (d3 x1 (i1 x1 (d2 x1 x0)))) = x1))
  have e1386 : ∀ (x0 x1 : M), (d8 (d4 (d5 x0 x0) x1) x0) = x1 := fun x0 x1 => (((e1383 (d4 (d5 x0 x0) x1) x0) : (d8 (d4 (d5 x0 x0) x1) x0) = (d3 (d4 (d5 x0 x0) x1) (i1 (d4 (d5 x0 x0) x1) (d2 (d4 (d5 x0 x0) x1) x0)))).trans ((e1382 x0 (d4 (d5 x0 x0) x1) x1) : (d3 (d4 (d5 x0 x0) x1) (i1 (d4 (d5 x0 x0) x1) (d2 (d4 (d5 x0 x0) x1) x0))) = x1))
  have e1403 : ∀ (x0 x1 : M), (d3 x0 (op x1 x1)) = (d8 x0 x1) := fun x0 x1 => ((((e541 x1 x0).symm : (d3 x0 (op x1 x1)) = (op (d5 x1 x1) x0)).trans ((congrArg (fun (h : M) => (op (d5 x1 x1) h)) (e1385 x1 x0).symm) : (op (d5 x1 x1) x0) = (op (d5 x1 x1) (d4 (d5 x1 x1) (d8 x0 x1))))).trans ((e252 (d5 x1 x1) (d8 x0 x1)) : (op (d5 x1 x1) (d4 (d5 x1 x1) (d8 x0 x1))) = (d8 x0 x1)))
  have e1414 : ∀ (x0 : M), (d8 x0 x0) = (d6 x0) := fun x0 => (((congrArg (fun (h : M) => (d8 h x0)) (e526 x0 x0).symm) : (d8 x0 x0) = (d8 (d4 (d5 x0 x0) (d6 x0)) x0)).trans ((e1386 x0 (d6 x0)) : (d8 (d4 (d5 x0 x0) (d6 x0)) x0) = (d6 x0)))
  have e9632 : ∀ (x0 x1 x2 : M), (d5 (op x0 (d3 x0 x1)) x2) = (i1 x0 x2) := fun x0 x1 x2 => ((((e464 (op x0 (d3 x0 x1)) x2 x1).symm : (d5 (op x0 (d3 x0 x1)) x2) = (i2 (op x0 (d3 x0 x1)) x2 x1)).trans ((congrArg (fun (h : M) => (i2 (op x0 h) x2 x1)) (e214 x1 x0).symm) : (i2 (op x0 (d3 x0 x1)) x2 x1) = (i2 (op x0 (op (op x1 x1) x0)) x2 x1))).trans ((e18 x0 x1 x2) : (i2 (op x0 (op (op x1 x1) x0)) x2 x1) = (i1 x0 x2)))
  have e9636 : ∀ (x0 x1 : M), (d6 (op x0 (d3 x0 x1))) = x0 := fun x0 x1 => ((((e522 (op x0 (d3 x0 x1)) x0).symm : (d6 (op x0 (d3 x0 x1))) = (op (d5 (op x0 (d3 x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e9632 x0 x1 x0)) : (op (d5 (op x0 (d3 x0 x1)) x0) x0) = (op (i1 x0 x0) x0))).trans ((e7 x0 x0) : (op (i1 x0 x0) x0) = x0))
  have e9769 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = (d7 x0) := fun x0 x1 => (((e487 (op x0 (d3 x0 x1))).symm : (op x0 (d3 x0 x1)) = (d7 (d6 (op x0 (d3 x0 x1))))).trans ((congrArg (fun (h : M) => (d7 h)) (e9636 x0 x1)) : (d7 (d6 (op x0 (d3 x0 x1)))) = (d7 x0)))
  have e9785 : ∀ (x0 x1 : M), (d6 (op x0 (d8 x0 x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 (op x0 h))) (e1403 x0 x1).symm) : (d6 (op x0 (d8 x0 x1))) = (d6 (op x0 (d3 x0 (op x1 x1))))).trans ((e9636 x0 (op x1 x1)) : (d6 (op x0 (d3 x0 (op x1 x1)))) = x0))
  have e9883 : ∀ (x0 x1 : M), (i1 (d7 x0) (d3 x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d3 x0 x1))) (e9769 x0 x1).symm) : (i1 (d7 x0) (d3 x0 x1)) = (i1 (op x0 (d3 x0 x1)) (d3 x0 x1))).trans ((e8 x0 (d3 x0 x1)) : (i1 (op x0 (d3 x0 x1)) (d3 x0 x1)) = x0))
  have e9942 : ∀ (x0 : M), (d6 (op x0 (d6 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d6 (op x0 h))) (e1414 x0).symm) : (d6 (op x0 (d6 x0))) = (d6 (op x0 (d8 x0 x0)))).trans ((e9785 x0 x0) : (d6 (op x0 (d8 x0 x0))) = x0))
  have e10006 : ∀ (x0 : M), (op x0 (d6 x0)) = (d7 x0) := fun x0 => (((e487 (op x0 (d6 x0))).symm : (op x0 (d6 x0)) = (d7 (d6 (op x0 (d6 x0))))).trans ((congrArg (fun (h : M) => (d7 h)) (e9942 x0)) : (d7 (d6 (op x0 (d6 x0)))) = (d7 x0)))
  have e10163 : ∀ (x0 : M), (d4 x0 (d7 x0)) = (d6 x0) := fun x0 => (((congrArg (fun (h : M) => (d4 x0 h)) (e10006 x0).symm) : (d4 x0 (d7 x0)) = (d4 x0 (op x0 (d6 x0)))).trans ((e257 x0 (d6 x0)) : (d4 x0 (op x0 (d6 x0))) = (d6 x0)))
  have e10298 : ∀ (x0 x1 : M), (d3 x0 x1) = (d6 x0) := fun x0 x1 => ((((e246 (d7 x0) (d3 x0 x1)).symm : (d3 x0 x1) = (d4 (i1 (d7 x0) (d3 x0 x1)) (d7 x0))).trans ((congrArg (fun (h : M) => (d4 h (d7 x0))) (e9883 x0 x1)) : (d4 (i1 (d7 x0) (d3 x0 x1)) (d7 x0)) = (d4 x0 (d7 x0)))).trans ((e10163 x0) : (d4 x0 (d7 x0)) = (d6 x0)))
  have e10343 : ∀ (x0 x1 : M), (d2 (d6 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e10298 x0 x1).symm) : (d2 (d6 x0) x1) = (d2 (d3 x0 x1) x1)).trans ((e204 x0 x1) : (d2 (d3 x0 x1) x1) = x0))
  have e10344 : ∀ (x1 x2 : M), (d6 (d2 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(d6 h), (e10343 h x1)⟩) (d6 (d2 x2 x1)) x2 (e10343 (d2 x2 x1) x1)
  have e10345 : ∀ (x0 x1 : M), (d6 (d2 x0 x1)) = x0 := fun x0 x1 => ((e10344 x1 x0) : (d6 (d2 x0 x1)) = x0)
  have e10346 : ∀ (x0 x1 : M), (op x0 x0) = (d5 x1 x1) := fun x0 x1 => ((((e69 x0 (d6 x1)) : (op x0 x0) = (i1 (d6 x1) (d2 (d6 x1) x0))).trans ((congrArg (fun (h : M) => (i1 (d6 x1) h)) (e10343 x1 x0)) : (i1 (d6 x1) (d2 (d6 x1) x0)) = (i1 (d6 x1) x1))).trans ((e482 x1 x1) : (i1 (d6 x1) x1) = (d5 x1 x1)))
  have e10412 : ∀ (x0 x1 : M), (d6 (op x0 x1)) = (d5 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h)) (e465 x1 x0).symm) : (d6 (op x0 x1)) = (d6 (d2 (d5 x1 x0) x0))).trans ((e10345 (d5 x1 x0) x0) : (d6 (d2 (d5 x1 x0) x0)) = (d5 x1 x0)))
  have e10696 : ∀ (x0 : M), (d5 (d6 x0) x0) = x0 := fun x0 => ((((e10412 x0 (d6 x0)).symm : (d5 (d6 x0) x0) = (d6 (op x0 (d6 x0)))).trans ((congrArg (fun (h : M) => (d6 h)) (e10006 x0)) : (d6 (op x0 (d6 x0))) = (d6 (d7 x0)))).trans ((e486 x0) : (d6 (d7 x0)) = x0))
  have e10700 : ∀ (x0 : M), (op x0 x0) = (d6 (d6 x0)) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e10696 x0).symm) : (op x0 x0) = (op (d5 (d6 x0) x0) x0)).trans ((e522 (d6 x0) x0) : (op (d5 (d6 x0) x0) x0) = (d6 (d6 x0))))
  have e10712 : ∀ (x0 x1 : M), (d5 x0 x0) = (d6 (d6 x1)) := fun x0 x1 => (((e10346 x1 x0).symm : (d5 x0 x0) = (op x1 x1)).trans ((e10700 x1) : (op x1 x1) = (d6 (d6 x1))))
  have e10713 : ∀ (x0 x1 : M), (d6 x0) = (d5 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h)) (e486 x0).symm) : (d6 x0) = (d6 (d6 (d7 x0)))).trans ((e10712 x1 (d7 x0)).symm : (d6 (d6 (d7 x0))) = (d5 x1 x1)))
  have e10727 : ∀ (x0 x1 : M), (d5 x0 x0) = x1 := fun x0 x1 => (((e10713 (d7 x1) x0).symm : (d5 x0 x0) = (d6 (d7 x1))).trans ((e486 x1) : (d6 (d7 x1)) = x1))
  intro ua ub
  exact (e10727 ua ua).symm.trans (e10727 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x2 x2) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

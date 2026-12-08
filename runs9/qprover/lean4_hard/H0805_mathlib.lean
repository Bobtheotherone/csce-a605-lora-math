import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 x1) (op (op (op x1 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 x1) (op (op (op x1 x2) x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x2) x0) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 c910) (op (op c900 c910) (op (op (op c910 c900) c910) c910)))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op h (op (op (op c910 c900) c910) c910)))) s2_4) : (op (op c910 c910) (op (op c900 c910) (op (op (op c910 c900) c910) c910))) = (op (op c910 c910) (op (op c901 c910) (op (op (op c910 c900) c910) c910))))).trans ((s2_3 c910 c901 c900) : (op (op c910 c910) (op (op c901 c910) (op (op (op c910 c900) c910) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c910 c910) c900) = (op (op c910 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x2) x0) x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_8 : (op (op c910 c910) c900) = (op (op c910 c910) c901) := (hyp : (op (op c910 c910) c900) = (op (op c910 c910) c901))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 (op (op (op x0 x2) x0) x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h (op (op (op x0 x2) x0) x0)))) (s4_6 x1 x0).symm) : (op (op x0 x0) (op x1 (op (op (op x0 x2) x0) x0))) = (op (op x0 x0) (op (op (i1 x1 x0) x0) (op (op (op x0 x2) x0) x0)))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op (op x0 x0) (op (op (i1 x1 x0) x0) (op (op (op x0 x2) x0) x0))) = (i1 x1 x0)))
    have s4_15 : ∀ (x0 x1 x2 : M), (i1 (i1 x0 (op (op (op x1 x2) x1) x1)) x1) = (op (op x1 x1) x0) := fun x0 x1 x2 => (((s4_10 x1 (i1 x0 (op (op (op x1 x2) x1) x1)) x2).symm : (i1 (i1 x0 (op (op (op x1 x2) x1) x1)) x1) = (op (op x1 x1) (op (i1 x0 (op (op (op x1 x2) x1) x1)) (op (op (op x1 x2) x1) x1)))).trans ((congrArg (fun (h : M) => (op (op x1 x1) h)) (s4_6 x0 (op (op (op x1 x2) x1) x1))) : (op (op x1 x1) (op (i1 x0 (op (op (op x1 x2) x1) x1)) (op (op (op x1 x2) x1) x1))) = (op (op x1 x1) x0)))
    have s4_23 : ∀ (x0 x1 x2 : M), (i1 x0 (op (op (op x1 x2) x1) x1)) = (op (op (op x1 x1) x0) x1) := fun x0 x1 x2 => (((s4_6 (i1 x0 (op (op (op x1 x2) x1) x1)) x1).symm : (i1 x0 (op (op (op x1 x2) x1) x1)) = (op (i1 (i1 x0 (op (op (op x1 x2) x1) x1)) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (s4_15 x0 x1 x2)) : (op (i1 (i1 x0 (op (op (op x1 x2) x1) x1)) x1) x1) = (op (op (op x1 x1) x0) x1)))
    have s4_29 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) x0) (op (op (op x0 x2) x0) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (op (op x0 x2) x0) x0))) (s4_23 x1 x0 x2).symm) : (op (op (op (op x0 x0) x1) x0) (op (op (op x0 x2) x0) x0)) = (op (i1 x1 (op (op (op x0 x2) x0) x0)) (op (op (op x0 x2) x0) x0))).trans ((s4_6 x1 (op (op (op x0 x2) x0) x0)) : (op (i1 x1 (op (op (op x0 x2) x0) x0)) (op (op (op x0 x2) x0) x0)) = x1))
    have s4_32 : c900 = c901 := ((((s4_29 c910 c900 c900).symm : c900 = (op (op (op (op c910 c910) c900) c910) (op (op (op c910 c900) c910) c910))).trans ((congrArg (fun (h : M) => (op (op h c910) (op (op (op c910 c900) c910) c910))) s4_8) : (op (op (op (op c910 c910) c900) c910) (op (op (op c910 c900) c910) c910)) = (op (op (op (op c910 c910) c901) c910) (op (op (op c910 c900) c910) c910)))).trans ((s4_29 c910 c901 c900) : (op (op (op (op c910 c910) c901) c910) (op (op (op c910 c900) c910) c910)) = c901))
    exact (s4_32 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op x1 x1) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x1 x1) x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x1 x1) x0) x1) x0 (e4 x1 (op (op x1 x1) x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x2) x0) x0))) = x1)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e9 : ∀ (x0 x1 : M), (op (op x0 x0) (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op (op x0 x0) (i2 x1 x0)) = x1)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op (op x0 x0) x1) x0) = x1)
  have e14 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (i2 x1 x0)) := fun x0 x1 => (((e8 (op x0 x0) (i2 x1 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (i2 x1 x0)) (i2 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (i2 x1 x0))) (e9 x0 x1)) : (i1 (op (op x0 x0) (i2 x1 x0)) (i2 x1 x0)) = (i1 x1 (i2 x1 x0))))
  have e17 : ∀ (x0 x1 x2 : M), (op (i1 x0 (i2 x0 x1)) (i2 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i2 x2 x1))) (e14 x1 x0).symm) : (op (i1 x0 (i2 x0 x1)) (i2 x2 x1)) = (op (op x1 x1) (i2 x2 x1))).trans ((e9 x1 x2) : (op (op x1 x1) (i2 x2 x1)) = x2))
  have e19 : ∀ (x0 x1 x2 : M), (i2 (op (i1 x0 (i2 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op h x2) x1)) (e14 x1 x0).symm) : (i2 (op (i1 x0 (i2 x0 x1)) x2) x1) = (i2 (op (op x1 x1) x2) x1)).trans ((e10 x1 x2) : (i2 (op (op x1 x1) x2) x1) = x2))
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (i1 x0 (i2 x0 x1)) x0) := ⟨fun x0 x1 => (op (i1 x0 (i2 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (i2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e24 x0 x1)) : (i2 (d1 x0 x1) x1) = (i2 (op (i1 x0 (i2 x0 x1)) x0) x1)).trans ((e19 x0 x1 x0) : (i2 (op (i1 x0 (i2 x0 x1)) x0) x1) = x0))
  have e31 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e26 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (i2 (d1 x1 x0) x0))).trans ((e9 x0 (d1 x1 x0)) : (op (op x0 x0) (i2 (d1 x1 x0) x0)) = (d1 x1 x0)))
  have e35 : ∀ (x0 x1 x2 : M), (op (i1 x0 (i2 x0 x1)) x2) = (d1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i1 x0 (i2 x0 x1)) h)) (e26 x2 x1).symm) : (op (i1 x0 (i2 x0 x1)) x2) = (op (i1 x0 (i2 x0 x1)) (i2 (d1 x2 x1) x1))).trans ((e17 x0 x1 (d1 x2 x1)) : (op (i1 x0 (i2 x0 x1)) (i2 (d1 x2 x1) x1)) = (d1 x2 x1)))
  have e15516 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) (op (op (op x1 x2) x1) x1)) x1) = x0 := fun x0 x1 x2 => (((e31 x1 (op (op x0 x1) (op (op (op x1 x2) x1) x1))).symm : (d1 (op (op x0 x1) (op (op (op x1 x2) x1) x1)) x1) = (op (op x1 x1) (op (op x0 x1) (op (op (op x1 x2) x1) x1)))).trans ((e6 x1 x0 x2) : (op (op x1 x1) (op (op x0 x1) (op (op (op x1 x2) x1) x1))) = x0))
  have e15524 : ∀ (x0 x1 : M), (d1 (d1 (op (op (op x0 x1) x0) x0) x0) x0) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 h x0)) (e35 x0 x0 (op (op (op x0 x1) x0) x0)).symm) : (d1 (d1 (op (op (op x0 x1) x0) x0) x0) x0) = (d1 (op (i1 x0 (i2 x0 x0)) (op (op (op x0 x1) x0) x0)) x0)).trans ((congrArg (fun (h : M) => (d1 (op h (op (op (op x0 x1) x0) x0)) x0)) (e14 x0 x0).symm) : (d1 (op (i1 x0 (i2 x0 x0)) (op (op (op x0 x1) x0) x0)) x0) = (d1 (op (op x0 x0) (op (op (op x0 x1) x0) x0)) x0))).trans ((e15516 x0 x0 x1) : (d1 (op (op x0 x0) (op (op (op x0 x1) x0) x0)) x0) = x0))
  have e15525 : ∀ (x0 x1 : M), (d1 (op (op x0 x1) (op (d1 x1 x1) x1)) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 (op (op x0 x1) (op h x1)) x1)) (e35 x0 x1 x1).symm) : (d1 (op (op x0 x1) (op (d1 x1 x1) x1)) x1) = (d1 (op (op x0 x1) (op (op (i1 x0 (i2 x0 x1)) x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d1 (op (op x0 x1) (op (op h x1) x1)) x1)) (e14 x1 x0).symm) : (d1 (op (op x0 x1) (op (op (i1 x0 (i2 x0 x1)) x1) x1)) x1) = (d1 (op (op x0 x1) (op (op (op x1 x1) x1) x1)) x1))).trans ((e15516 x0 x1 x1) : (d1 (op (op x0 x1) (op (op (op x1 x1) x1) x1)) x1) = x0))
  have e15638 : ∀ (x0 : M), (d1 (d1 (op (d1 x0 x0) x0) x0) x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d1 (d1 (op h x0) x0) x0)) (e35 x0 x0 x0).symm) : (d1 (d1 (op (d1 x0 x0) x0) x0) x0) = (d1 (d1 (op (op (i1 x0 (i2 x0 x0)) x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 (d1 (op (op h x0) x0) x0) x0)) (e14 x0 x0).symm) : (d1 (d1 (op (op (i1 x0 (i2 x0 x0)) x0) x0) x0) x0) = (d1 (d1 (op (op (op x0 x0) x0) x0) x0) x0))).trans ((e15524 x0 x0) : (d1 (d1 (op (op (op x0 x0) x0) x0) x0) x0) = x0))
  have e15639 : ∀ (x0 x1 : M), (d1 (op (op (op x0 x1) x0) x0) x0) = (i2 x0 x0) := fun x0 x1 => (((e26 (d1 (op (op (op x0 x1) x0) x0) x0) x0).symm : (d1 (op (op (op x0 x1) x0) x0) x0) = (i2 (d1 (d1 (op (op (op x0 x1) x0) x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e15524 x0 x1)) : (i2 (d1 (d1 (op (op (op x0 x1) x0) x0) x0) x0) x0) = (i2 x0 x0)))
  have e15671 : ∀ (x0 : M), (d1 (op (d1 x0 x0) x0) x0) = (i2 x0 x0) := fun x0 => (((e26 (d1 (op (d1 x0 x0) x0) x0) x0).symm : (d1 (op (d1 x0 x0) x0) x0) = (i2 (d1 (d1 (op (d1 x0 x0) x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e15638 x0)) : (i2 (d1 (d1 (op (d1 x0 x0) x0) x0) x0) x0) = (i2 x0 x0)))
  have e15706 : ∀ (x0 : M), (op (d1 x0 x0) x0) = (i2 (i2 x0 x0) x0) := fun x0 => (((e26 (op (d1 x0 x0) x0) x0).symm : (op (d1 x0 x0) x0) = (i2 (d1 (op (d1 x0 x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e15671 x0)) : (i2 (d1 (op (d1 x0 x0) x0) x0) x0) = (i2 (i2 x0 x0) x0)))
  have e15782 : ∀ (x0 x1 : M), (d1 (op (op x0 x1) (i2 (i2 x1 x1) x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op (op x0 x1) h) x1)) (e15706 x1).symm) : (d1 (op (op x0 x1) (i2 (i2 x1 x1) x1)) x1) = (d1 (op (op x0 x1) (op (d1 x1 x1) x1)) x1)).trans ((e15525 x0 x1) : (d1 (op (op x0 x1) (op (d1 x1 x1) x1)) x1) = x0))
  have e15783 : ∀ (x1 x2 : M), (op (op (d1 x2 x1) x1) (i2 (i2 x1 x1) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op (op h x1) (i2 (i2 x1 x1) x1)), (e15782 h x1)⟩) (op (op (d1 x2 x1) x1) (i2 (i2 x1 x1) x1)) x2 (e15782 (d1 x2 x1) x1)
  have e15784 : ∀ (x0 x1 : M), (op (op (d1 x0 x1) x1) (i2 (i2 x1 x1) x1)) = x0 := fun x0 x1 => ((e15783 x1 x0) : (op (op (d1 x0 x1) x1) (i2 (i2 x1 x1) x1)) = x0)
  have e15875 : ∀ (x0 : M), (op (i2 (i2 x0 x0) x0) (i2 (i2 x0 x0) x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h (i2 (i2 x0 x0) x0))) (e15706 x0).symm) : (op (i2 (i2 x0 x0) x0) (i2 (i2 x0 x0) x0)) = (op (op (d1 x0 x0) x0) (i2 (i2 x0 x0) x0))).trans ((e15784 x0 x0) : (op (op (d1 x0 x0) x0) (i2 (i2 x0 x0) x0)) = x0))
  have e16108 : ∀ (x0 x1 : M), (i1 x0 (i2 x0 (i2 (i2 x1 x1) x1))) = x1 := fun x0 x1 => (((e14 (i2 (i2 x1 x1) x1) x0).symm : (i1 x0 (i2 x0 (i2 (i2 x1 x1) x1))) = (op (i2 (i2 x1 x1) x1) (i2 (i2 x1 x1) x1))).trans ((e15875 x1) : (op (i2 (i2 x1 x1) x1) (i2 (i2 x1 x1) x1)) = x1))
  have e16230 : ∀ (x0 x1 : M), (op x0 (i2 x1 (i2 (i2 x0 x0) x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (i2 x1 (i2 (i2 x0 x0) x0)))) (e16108 x1 x0).symm) : (op x0 (i2 x1 (i2 (i2 x0 x0) x0))) = (op (i1 x1 (i2 x1 (i2 (i2 x0 x0) x0))) (i2 x1 (i2 (i2 x0 x0) x0)))).trans ((e7 x1 (i2 x1 (i2 (i2 x0 x0) x0))) : (op (i1 x1 (i2 x1 (i2 (i2 x0 x0) x0))) (i2 x1 (i2 (i2 x0 x0) x0))) = x1))
  have e16906 : ∀ (x0 x1 : M), (d1 (op (op x0 x1) x1) x1) = (i2 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op (op h x1) x1) x1)) (e16230 x1 x0).symm) : (d1 (op (op x0 x1) x1) x1) = (d1 (op (op (op x1 (i2 x0 (i2 (i2 x1 x1) x1))) x1) x1) x1)).trans ((e15639 x1 (i2 x0 (i2 (i2 x1 x1) x1))) : (d1 (op (op (op x1 (i2 x0 (i2 (i2 x1 x1) x1))) x1) x1) x1) = (i2 x1 x1)))
  have e17027 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = (i2 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op h x1) x1)) (e7 x0 x1).symm) : (d1 (op x0 x1) x1) = (d1 (op (op (i1 x0 x1) x1) x1) x1)).trans ((e16906 (i1 x0 x1) x1) : (d1 (op (op (i1 x0 x1) x1) x1) x1) = (i2 x1 x1)))
  have e17067 : ∀ (x0 x1 : M), (d1 x0 x1) = (i2 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e7 x0 x1).symm) : (d1 x0 x1) = (d1 (op (i1 x0 x1) x1) x1)).trans ((e17027 (i1 x0 x1) x1) : (d1 (op (i1 x0 x1) x1) x1) = (i2 x1 x1)))
  have e17105 : ∀ (x0 x1 : M), (i2 (i2 x0 x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x0)) (e17067 x1 x0).symm) : (i2 (i2 x0 x0) x0) = (i2 (d1 x1 x0) x0)).trans ((e26 x1 x0) : (i2 (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e17105 ua ua).symm.trans (e17105 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 x1) (op (op (op x1 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

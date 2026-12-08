import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 x3))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 x3)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) (op x0 x3)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) (op x0 x3)) = x2)
    have s2_4 : (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901) := (hyp : (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900 c900).symm : c900 = (op (op (op (op (op c910 c911) c910) c900) (op c910 c900)) (op c910 c900))).trans ((congrArg (fun (h : M) => (op (op h (op c910 c900)) (op c910 c900))) s2_4) : (op (op (op (op (op c910 c911) c910) c900) (op c910 c900)) (op c910 c900)) = (op (op (op (op (op c910 c911) c910) c901) (op c910 c900)) (op c910 c900)))).trans ((s2_3 c910 c911 c901 c900) : (op (op (op (op (op c910 c911) c910) c901) (op c910 c900)) (op c910 c900)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) x1) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 x2) x1) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 x2) x1) x0) x1 x2) x0 (e2 x1 x2 (op (op (op x1 x2) x1) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) (op x0 x3)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) (op x0 x3)) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x1) x0) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op (op x0 x1) x0) x2) x0 x1) = x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x1) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x1) x0), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e10 x2 x0 x1).symm : (op (op (op x0 x1) x0) x2) = (d1 x2 x0 x1))
  have e12 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e10 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op x1 x2) x1) x0) x1 x2)).trans ((e6 x1 x2 x0) : (i1 (op (op (op x1 x2) x1) x0) x1 x2) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0 x1) x2) = (d1 x2 (op x0 x1) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e11 x0 x1 (op x0 x1)).symm) : (op (d1 (op x0 x1) x0 x1) x2) = (op (op (op (op x0 x1) x0) (op x0 x1)) x2)).trans ((e11 (op x0 x1) x0 x2) : (op (op (op (op x0 x1) x0) (op x0 x1)) x2) = (d1 x2 (op x0 x1) x0)))
  have e22 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 x1 x2) (op x1 x3)) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 x3)) (op x1 x3))) (e11 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) (op x1 x3)) (op x1 x3)) = (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 x3))).trans ((e4 x1 x2 x0 x3) : (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 x3)) = x0))
  have e23 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op x4 (op x1 x3)) x1 x2) (op x1 x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x1 x3))) (fun (h : M) => ⟨(op (d1 h x1 x2) (op x1 x3)), (e22 h x1 x2 x3)⟩) (op (d1 (op x4 (op x1 x3)) x1 x2) (op x1 x3)) x4 (e22 (op x4 (op x1 x3)) x1 x2 x3)
  obtain ⟨d2, e24⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (d1 x0 x1 x0) (op x1 x2)) := ⟨fun x0 x1 x2 => (op (d1 x0 x1 x0) (op x1 x2)), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x0) (op x1 x2)) = (d2 x0 x1 x2) := fun x0 x1 x2 => ((e24 x0 x1 x2).symm : (op (d1 x0 x1 x0) (op x1 x2)) = (d2 x0 x1 x2))
  have e26 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e24 x0 x1 x2)) : (op (d2 x0 x1 x2) (op x1 x2)) = (op (op (d1 x0 x1 x0) (op x1 x2)) (op x1 x2))).trans ((e22 x0 x1 x0 x2) : (op (op (d1 x0 x1 x0) (op x1 x2)) (op x1 x2)) = x0))
  have e27 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => (((e24 (op x0 (op x1 x2)) x1 x2) : (d2 (op x0 (op x1 x2)) x1 x2) = (op (d1 (op x0 (op x1 x2)) x1 (op x0 (op x1 x2))) (op x1 x2))).trans ((e23 x1 (op x0 (op x1 x2)) x2 x0) : (op (d1 (op x0 (op x1 x2)) x1 (op x0 (op x1 x2))) (op x1 x2)) = x0))
  have e28 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 (op x1 x2)) x1 x3) (op x1 x2)) = x0 := fun x0 x1 x2 x3 => ((e23 x1 x3 x2 x0) : (op (d1 (op x0 (op x1 x2)) x1 x3) (op x1 x2)) = x0)
  have e29 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op x4 (op x1 x3)) (op x1 x3)) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x1 x3)) (op x1 x3))) (fun (h : M) => ⟨(d1 h x1 x2), (e22 h x1 x2 x3)⟩) (d1 (op (op x4 (op x1 x3)) (op x1 x3)) x1 x2) x4 (e22 (op (op x4 (op x1 x3)) (op x1 x3)) x1 x2 x3)
  have e30 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 (op x1 x2)) (op x1 x2)) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e29 x1 x3 x2 x0) : (d1 (op (op x0 (op x1 x2)) (op x1 x2)) x1 x3) = x0)
  have e44 : ∀ (x0 x1 x2 x3 x4 : M), (op (op (d1 x0 (d2 x1 x2 x3) x4) x1) x1) = x0 := fun x0 x1 x2 x3 x4 => ((((congrArg (fun (h : M) => (op (op (d1 x0 (d2 x1 x2 x3) x4) x1) h)) (e26 x1 x2 x3).symm) : (op (op (d1 x0 (d2 x1 x2 x3) x4) x1) x1) = (op (op (d1 x0 (d2 x1 x2 x3) x4) x1) (op (d2 x1 x2 x3) (op x2 x3)))).trans ((congrArg (fun (h : M) => (op (op (d1 x0 (d2 x1 x2 x3) x4) h) (op (d2 x1 x2 x3) (op x2 x3)))) (e26 x1 x2 x3).symm) : (op (op (d1 x0 (d2 x1 x2 x3) x4) x1) (op (d2 x1 x2 x3) (op x2 x3))) = (op (op (d1 x0 (d2 x1 x2 x3) x4) (op (d2 x1 x2 x3) (op x2 x3))) (op (d2 x1 x2 x3) (op x2 x3))))).trans ((e22 x0 (d2 x1 x2 x3) x4 (op x2 x3)) : (op (op (d1 x0 (d2 x1 x2 x3) x4) (op (d2 x1 x2 x3) (op x2 x3))) (op (d2 x1 x2 x3) (op x2 x3))) = x0))
  have e62 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d2 (d2 x0 x1 x2) x1 x2) := fun x0 x1 x2 => (((e27 (d1 x0 x1 x0) x1 x2).symm : (d1 x0 x1 x0) = (d2 (op (d1 x0 x1 x0) (op x1 x2)) x1 x2)).trans ((congrArg (fun (h : M) => (d2 h x1 x2)) (e25 x0 x1 x2)) : (d2 (op (d1 x0 x1 x0) (op x1 x2)) x1 x2) = (d2 (d2 x0 x1 x2) x1 x2)))
  have e69 : ∀ (x0 x1 : M), (d1 (op x0 x1) (op x0 (op x0 x1)) x0) = x0 := fun x0 x1 => (((e17 x0 (op x0 x1) (op x0 x1)).symm : (d1 (op x0 x1) (op x0 (op x0 x1)) x0) = (op (d1 (op x0 (op x0 x1)) x0 (op x0 x1)) (op x0 x1))).trans ((e28 x0 x0 x1 (op x0 x1)) : (op (d1 (op x0 (op x0 x1)) x0 (op x0 x1)) (op x0 x1)) = x0))
  have e90 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e22 x0 x1 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) (op x1 x0)) (op x1 x0)) x1 x2)).trans ((e30 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (op (d1 x0 x1 x3) (op x1 x0)) (op x1 x0)) x1 x2) = (d1 x0 x1 x3)))
  have e94 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e30 (d1 x0 x1 x0) x1 x0 x2).symm : (d1 x0 x1 x0) = (d1 (op (op (d1 x0 x1 x0) (op x1 x0)) (op x1 x0)) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h (op x1 x0)) x1 x2)) (e25 x0 x1 x0)) : (d1 (op (op (d1 x0 x1 x0) (op x1 x0)) (op x1 x0)) x1 x2) = (d1 (op (d2 x0 x1 x0) (op x1 x0)) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e26 x0 x1 x0)) : (d1 (op (d2 x0 x1 x0) (op x1 x0)) x1 x2) = (d1 x0 x1 x2)))
  have e99 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e90 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e12 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e113 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d2 (d2 x0 x1 x3) x1 x3) := fun x0 x1 x2 x3 => (((e90 x0 x1 x0 x2).symm : (d1 x0 x1 x2) = (d1 x0 x1 x0)).trans ((e62 x0 x1 x3) : (d1 x0 x1 x0) = (d2 (d2 x0 x1 x3) x1 x3)))
  have e114 : ∀ (x0 x1 x2 x3 : M), (i1 (d2 (d2 x0 x1 x2) x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e62 x0 x1 x2).symm) : (i1 (d2 (d2 x0 x1 x2) x1 x2) x1 x3) = (i1 (d1 x0 x1 x0) x1 x3)).trans ((e99 x0 x1 x0 x3) : (i1 (d1 x0 x1 x0) x1 x3) = x0))
  have e132 : ∀ (x1 x2 x3 x4 : M), (d2 (i1 (d2 x4 x1 x2) x1 x3) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (i1 (d2 h x1 x2) x1 x3)) (fun (h : M) => ⟨(d2 h x1 x2), (e114 h x1 x2 x3)⟩) (d2 (i1 (d2 x4 x1 x2) x1 x3) x1 x2) x4 (e114 (i1 (d2 x4 x1 x2) x1 x3) x1 x2 x3)
  have e133 : ∀ (x0 x1 x2 x3 : M), (d2 (i1 (d2 x0 x1 x2) x1 x3) x1 x2) = x0 := fun x0 x1 x2 x3 => ((e132 x1 x2 x3 x0) : (d2 (i1 (d2 x0 x1 x2) x1 x3) x1 x2) = x0)
  have e137 : ∀ (x1 x2 x3 x4 : M), (i1 (d2 (d2 x4 x1 x2) x1 x2) x1 x3) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d2 h x1 x2)) (fun (h : M) => ⟨(i1 (d2 h x1 x2) x1 x3), (e133 h x1 x2 x3)⟩) (i1 (d2 (d2 x4 x1 x2) x1 x2) x1 x3) x4 (e133 (d2 x4 x1 x2) x1 x2 x3)
  obtain ⟨d3, e138⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (i1 (d2 x0 x1 x2) x1 x0) := ⟨fun x0 x1 x2 => (i1 (d2 x0 x1 x2) x1 x0), fun x0 x1 x2 => rfl⟩
  have e140 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e138 x0 x1 x2)) : (d2 (d3 x0 x1 x2) x1 x2) = (d2 (i1 (d2 x0 x1 x2) x1 x0) x1 x2)).trans ((e133 x0 x1 x2 x0) : (d2 (i1 (d2 x0 x1 x2) x1 x0) x1 x2) = x0))
  have e141 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e138 (d2 x0 x1 x2) x1 x2) : (d3 (d2 x0 x1 x2) x1 x2) = (i1 (d2 (d2 x0 x1 x2) x1 x2) x1 (d2 x0 x1 x2))).trans ((e137 x1 x2 (d2 x0 x1 x2) x0) : (i1 (d2 (d2 x0 x1 x2) x1 x2) x1 (d2 x0 x1 x2)) = x0))
  have e145 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d3 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e140 x0 x1 x2).symm) : (op x0 (op x1 x2)) = (op (d2 (d3 x0 x1 x2) x1 x2) (op x1 x2))).trans ((e26 (d3 x0 x1 x2) x1 x2) : (op (d2 (d3 x0 x1 x2) x1 x2) (op x1 x2)) = (d3 x0 x1 x2)))
  have e152 : ∀ (x0 x1 x2 x3 : M), (d3 (d1 x0 x1 x2) x1 x3) = (d2 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d3 h x1 x3)) (e113 x0 x1 x2 x3)) : (d3 (d1 x0 x1 x2) x1 x3) = (d3 (d2 (d2 x0 x1 x3) x1 x3) x1 x3)).trans ((e141 (d2 x0 x1 x3) x1 x3) : (d3 (d2 (d2 x0 x1 x3) x1 x3) x1 x3) = (d2 x0 x1 x3)))
  have e164 : ∀ (x0 x1 : M), (d1 (op x0 x1) (d3 x0 x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 x1) h x0)) (e145 x0 x0 x1).symm) : (d1 (op x0 x1) (d3 x0 x0 x1) x0) = (d1 (op x0 x1) (op x0 (op x0 x1)) x0)).trans ((e69 x0 x1) : (d1 (op x0 x1) (op x0 (op x0 x1)) x0) = x0))
  have e167 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) (d3 x0 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e90 (op x0 x1) (d3 x0 x0 x1) x0 x2).symm : (d1 (op x0 x1) (d3 x0 x0 x1) x2) = (d1 (op x0 x1) (d3 x0 x0 x1) x0)).trans ((e164 x0 x1) : (d1 (op x0 x1) (d3 x0 x0 x1) x0) = x0))
  obtain ⟨d4, e187⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (d1 x0 (d2 x1 x0 x0) x0) x1) := ⟨fun x0 x1 => (op (d1 x0 (d2 x1 x0 x0) x0) x1), fun x0 x1 => rfl⟩
  have e189 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e187 x0 x1)) : (op (d4 x0 x1) x1) = (op (op (d1 x0 (d2 x1 x0 x0) x0) x1) x1)).trans ((e44 x0 x1 x0 x0 x0) : (op (op (d1 x0 (d2 x1 x0 x0) x0) x1) x1) = x0))
  have e191 : ∀ (x1 x2 x3 x4 x5 : M), (d1 (op (op x5 x1) x1) (d2 x1 x2 x3) x4) = x5 := by
    intro x1 x2 x3 x4 x5
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h (d2 x1 x2 x3) x4), (e44 h x1 x2 x3 x4)⟩) (d1 (op (op x5 x1) x1) (d2 x1 x2 x3) x4) x5 (e44 (op (op x5 x1) x1) x1 x2 x3 x4)
  obtain ⟨d5, e192⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 x0 (d2 x1 x0 x0) x0) := ⟨fun x0 x1 => (d1 x0 (d2 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e195 : ∀ (x0 x1 : M), (d5 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e192 (op (op x0 x1) x1) x1) : (d5 (op (op x0 x1) x1) x1) = (d1 (op (op x0 x1) x1) (d2 x1 (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op x0 x1) x1))).trans ((e191 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (d1 (op (op x0 x1) x1) (d2 x1 (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op x0 x1) x1)) = x0))
  have e229 : ∀ (x0 x1 : M), (d5 (d1 x0 x0 x1) x0) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x0)) (e11 x0 x1 x0).symm) : (d5 (d1 x0 x0 x1) x0) = (d5 (op (op (op x0 x1) x0) x0) x0)).trans ((e195 (op x0 x1) x0) : (d5 (op (op (op x0 x1) x0) x0) x0) = (op x0 x1)))
  have e287 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e229 x0 x1).symm : (op x0 x1) = (d5 (d1 x0 x0 x1) x0)).trans ((congrArg (fun (h : M) => (d5 h x0)) (e90 x0 x0 x2 x1).symm) : (d5 (d1 x0 x0 x1) x0) = (d5 (d1 x0 x0 x2) x0))).trans ((e229 x0 x2) : (d5 (d1 x0 x0 x2) x0) = (op x0 x2)))
  have e288 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((e229 x0 x0).symm : (op x0 x0) = (d5 (d1 x0 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d5 h x0)) (e94 x0 x0 x1)) : (d5 (d1 x0 x0 x0) x0) = (d5 (d1 x0 x0 x1) x0))).trans ((e229 x0 x1) : (d5 (d1 x0 x0 x1) x0) = (op x0 x1)))
  have e294 : ∀ (x0 x1 x2 x3 : M), (op x0 x1) = (d3 x0 x2 x3) := fun x0 x1 x2 x3 => (((e287 x0 (op x2 x3) x1).symm : (op x0 x1) = (op x0 (op x2 x3))).trans ((e145 x0 x2 x3) : (op x0 (op x2 x3)) = (d3 x0 x2 x3)))
  have e299 : ∀ (x0 x1 x2 : M), (op (d4 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e287 (d4 x0 x1) x1 x2).symm : (op (d4 x0 x1) x2) = (op (d4 x0 x1) x1)).trans ((e189 x0 x1) : (op (d4 x0 x1) x1) = x0))
  have e311 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d3 x0 x1 x2) := fun x0 x1 x2 => (((e288 x0 (op x1 x2)) : (op x0 x0) = (op x0 (op x1 x2))).trans ((e145 x0 x1 x2) : (op x0 (op x1 x2)) = (d3 x0 x1 x2)))
  have e326 : ∀ (x0 x1 x2 x3 : M), (d3 (d4 x0 x1) x2 x3) = x0 := fun x0 x1 x2 x3 => (((e145 (d4 x0 x1) x2 x3).symm : (d3 (d4 x0 x1) x2 x3) = (op (d4 x0 x1) (op x2 x3))).trans ((e299 x0 x1 (op x2 x3)) : (op (d4 x0 x1) (op x2 x3)) = x0))
  have e344 : ∀ (x0 x1 x2 x3 : M), (d2 (op x0 x1) x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x2 x3)) (e294 x0 x1 x2 x3)) : (d2 (op x0 x1) x2 x3) = (d2 (d3 x0 x2 x3) x2 x3)).trans ((e140 x0 x2 x3) : (d2 (d3 x0 x2 x3) x2 x3) = x0))
  have e379 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = (d1 x0 x0 x2) := fun x0 x1 x2 => ((((e167 (d4 x0 x1) x0 x2).symm : (d4 x0 x1) = (d1 (op (d4 x0 x1) x0) (d3 (d4 x0 x1) (d4 x0 x1) x0) x2)).trans ((congrArg (fun (h : M) => (d1 (op (d4 x0 x1) x0) h x2)) (e326 x0 x1 (d4 x0 x1) x0)) : (d1 (op (d4 x0 x1) x0) (d3 (d4 x0 x1) (d4 x0 x1) x0) x2) = (d1 (op (d4 x0 x1) x0) x0 x2))).trans ((congrArg (fun (h : M) => (d1 h x0 x2)) (e299 x0 x1 x0)) : (d1 (op (d4 x0 x1) x0) x0 x2) = (d1 x0 x0 x2)))
  have e409 : ∀ (x0 x1 : M), (d2 x0 x0 x1) = x0 := fun x0 x1 => ((((e152 x0 x0 x0 x1).symm : (d2 x0 x0 x1) = (d3 (d1 x0 x0 x0) x0 x1)).trans ((congrArg (fun (h : M) => (d3 h x0 x1)) (e379 x0 x0 x0).symm) : (d3 (d1 x0 x0 x0) x0 x1) = (d3 (d4 x0 x0) x0 x1))).trans ((e326 x0 x0 x0 x1) : (d3 (d4 x0 x0) x0 x1) = x0))
  have e418 : ∀ (x0 : M), (d1 x0 x0 x0) = x0 := fun x0 => ((((e62 x0 x0 x0) : (d1 x0 x0 x0) = (d2 (d2 x0 x0 x0) x0 x0)).trans ((congrArg (fun (h : M) => (d2 h x0 x0)) (e409 x0 x0)) : (d2 (d2 x0 x0 x0) x0 x0) = (d2 x0 x0 x0))).trans ((e409 x0 x0) : (d2 x0 x0 x0) = x0))
  have e420 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => ((((e311 x0 x0 x0) : (op x0 x0) = (d3 x0 x0 x0)).trans ((congrArg (fun (h : M) => (d3 h x0 x0)) (e409 x0 x0).symm) : (d3 x0 x0 x0) = (d3 (d2 x0 x0 x0) x0 x0))).trans ((e141 x0 x0 x0) : (d3 (d2 x0 x0 x0) x0 x0) = x0))
  have e424 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((e409 (op x0 x1) x0).symm : (op x0 x1) = (d2 (op x0 x1) (op x0 x1) x0)).trans ((e344 x0 x1 (op x0 x1) x0) : (d2 (op x0 x1) (op x0 x1) x0) = x0))
  have e427 : ∀ (x0 x1 : M), (d1 x0 x1 x1) = (op x1 x0) := fun x0 x1 => ((((e11 x1 x1 x0).symm : (d1 x0 x1 x1) = (op (op (op x1 x1) x1) x0)).trans ((congrArg (fun (h : M) => (op (op h x1) x0)) (e420 x1)) : (op (op (op x1 x1) x1) x0) = (op (op x1 x1) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e420 x1)) : (op (op x1 x1) x0) = (op x1 x0)))
  have e435 : ∀ (x0 x1 : M), (i1 x0 x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0 x1)) (e418 x0).symm) : (i1 x0 x0 x1) = (i1 (d1 x0 x0 x0) x0 x1)).trans ((e99 x0 x0 x0 x1) : (i1 (d1 x0 x0 x0) x0 x1) = x0))
  have e438 : ∀ (x0 x1 : M), (d1 x0 x1 x1) = x1 := fun x0 x1 => (((e427 x0 x1) : (d1 x0 x1 x1) = (op x1 x0)).trans ((e424 x1 x0) : (op x1 x0) = x1))
  have e441 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e435 x0 x0).symm : x0 = (i1 x0 x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e438 x1 x0).symm) : (i1 x0 x0 x0) = (i1 (d1 x1 x0 x0) x0 x0))).trans ((e99 x1 x0 x0 x0) : (i1 (d1 x1 x0 x0) x0 x0) = x1))
  intro ua ub
  exact (e441 ua ua).symm.trans (e441 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 x3))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

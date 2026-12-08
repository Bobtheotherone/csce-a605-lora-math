import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x1 x2) x3)) x0) x1) (op x1 x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x1 x2) x3)) x0) x1) (op x1 x1)) x1) := e0
  have j2 : ∀ (c910 c911 c912 c900 c901 : M), (op (op c910 (op (op c910 c911) c912)) c900) = (op (op c910 (op (op c910 c911) c912)) c901) → c900 = c901 := by
    intro c910 c911 c912 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op (op x0 x1) x2)) x3) x0) (op x0 x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 (op (op x0 x1) x2)) x3) x0) (op x0 x0)) x0) = x3)
    have s2_4 : (op (op c910 (op (op c910 c911) c912)) c900) = (op (op c910 (op (op c910 c911) c912)) c901) := (hyp : (op (op c910 (op (op c910 c911) c912)) c900) = (op (op c910 (op (op c910 c911) c912)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c912 c900).symm : c900 = (op (op (op (op (op c910 (op (op c910 c911) c912)) c900) c910) (op c910 c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op h c910) (op c910 c910)) c910)) s2_4) : (op (op (op (op (op c910 (op (op c910 c911) c912)) c900) c910) (op c910 c910)) c910) = (op (op (op (op (op c910 (op (op c910 c911) c912)) c901) c910) (op c910 c910)) c910))).trans ((s2_3 c910 c911 c912 c901) : (op (op (op (op (op c910 (op (op c910 c911) c912)) c901) c910) (op c910 c910)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M → M, ∀ (x1 x2 x3 x4 : M), (op (op x1 (op (op x1 x2) x3)) (i1 x4 x1 x2 x3)) = x4 :=
    ⟨fun x4 x1 x2 x3 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op (op x1 x2) x3)) x0)) (fun a b h => j2 x1 x2 x3 a b h) x4), fun x1 x2 x3 x4 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op (op x1 x2) x3)) x0)) (fun a b h => j2 x1 x2 x3 a b h) x4)⟩
  have e3 : ∀ (x0 x1 x2 x3 : M), (i1 (op (op x1 (op (op x1 x2) x3)) x0) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => j2 x1 x2 x3 (i1 (op (op x1 (op (op x1 x2) x3)) x0) x1 x2 x3) x0 (e2 x1 x2 x3 (op (op x1 (op (op x1 x2) x3)) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op (op x0 x1) x2)) x3) x0) (op x0 x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 (op (op x0 x1) x2)) x3) x0) (op x0 x0)) x0) = x3)
  have e6 : ∀ (x0 x1 x2 x3 : M), (i1 (op (op x0 (op (op x0 x1) x2)) x3) x0 x1 x2) = x3 := fun x0 x1 x2 x3 => ((e3 x3 x0 x1 x2) : (i1 (op (op x0 (op (op x0 x1) x2)) x3) x0 x1 x2) = x3)
  have e10 : ∀ (x0 x1 x2 x4 : M), (op (op x0 (op (op x0 x1) x2)) (i1 x4 x0 x1 x2)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (i1 h x0 x1 x2)) (fun (h : M) => ⟨(op (op x0 (op (op x0 x1) x2)) h), (e6 x0 x1 x2 h)⟩) (op (op x0 (op (op x0 x1) x2)) (i1 x4 x0 x1 x2)) x4 (e6 x0 x1 x2 (i1 x4 x0 x1 x2))
  obtain ⟨d1, e11⟩ : ∃ d1 : M → M → M → M → M, ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (op (op x1 (op (op x1 x2) x3)) x0) := ⟨fun x0 x1 x2 x3 => (op (op x1 (op (op x1 x2) x3)) x0), fun x0 x1 x2 x3 => rfl⟩
  have e12 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x0 x1) x2)) x3) = (d1 x3 x0 x1 x2) := fun x0 x1 x2 x3 => ((e11 x3 x0 x1 x2).symm : (op (op x0 (op (op x0 x1) x2)) x3) = (d1 x3 x0 x1 x2))
  have e14 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2 x3) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => (((e11 (i1 x0 x1 x2 x3) x1 x2 x3) : (d1 (i1 x0 x1 x2 x3) x1 x2 x3) = (op (op x1 (op (op x1 x2) x3)) (i1 x0 x1 x2 x3))).trans ((e10 x1 x2 x3 x0) : (op (op x1 (op (op x1 x2) x3)) (i1 x0 x1 x2 x3)) = x0))
  have e21 : ∀ (x0 x1 x2 x3 : M), (op (op (op (d1 x0 x1 x2 x3) x1) (op x1 x1)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op h x1) (op x1 x1)) x1)) (e12 x1 x2 x3 x0).symm) : (op (op (op (d1 x0 x1 x2 x3) x1) (op x1 x1)) x1) = (op (op (op (op (op x1 (op (op x1 x2) x3)) x0) x1) (op x1 x1)) x1)).trans ((e4 x1 x2 x3 x0) : (op (op (op (op (op x1 (op (op x1 x2) x3)) x0) x1) (op x1 x1)) x1) = x0))
  have e22 : ∀ (x1 x2 x3 x4 : M), (op (op (d1 (op x4 x1) x1 x2 x3) x1) (op x1 x1)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (d1 h x1 x2 x3) x1) (op x1 x1)), (e21 h x1 x2 x3)⟩) (op (op (d1 (op x4 x1) x1 x2 x3) x1) (op x1 x1)) x4 (e21 (op x4 x1) x1 x2 x3)
  obtain ⟨d2, e23⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x0 x1 x0 x0) x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op (d1 x0 x1 x0 x0) x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e23 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (d1 x0 x1 x0 x0) x1) (op x1 x1)) x1)).trans ((e21 x0 x1 x0 x0) : (op (op (op (d1 x0 x1 x0 x0) x1) (op x1 x1)) x1) = x0))
  have e26 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e23 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (d1 (op x0 x1) x1 (op x0 x1) (op x0 x1)) x1) (op x1 x1))).trans ((e22 x1 (op x0 x1) (op x0 x1) x0) : (op (op (d1 (op x0 x1) x1 (op x0 x1) (op x0 x1)) x1) (op x1 x1)) = x0))
  have e27 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 (op x0 x1) x1 x2 x3) x1) (op x1 x1)) = x0 := fun x0 x1 x2 x3 => ((e22 x1 x2 x3 x0) : (op (op (d1 (op x0 x1) x1 x2 x3) x1) (op x1 x1)) = x0)
  obtain ⟨d3, e29⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0 x0) x1), fun x0 x1 => rfl⟩
  have e30 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0 x0) x1) = (d3 x0 x1) := fun x0 x1 => ((e29 x0 x1).symm : (op (d1 x0 x1 x0 x0) x1) = (d3 x0 x1))
  obtain ⟨d4, e53⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 (op x1 x1)) x1) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) x1), fun x0 x1 => rfl⟩
  have e54 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) x1) = (d4 x0 x1) := fun x0 x1 => ((e53 x0 x1).symm : (op (op x0 (op x1 x1)) x1) = (d4 x0 x1))
  have e67 : ∀ (x0 x1 : M), (d1 x0 x1 x0 x0) = (d2 (d3 x0 x1) x1) := fun x0 x1 => (((e26 (d1 x0 x1 x0 x0) x1).symm : (d1 x0 x1 x0 x0) = (d2 (op (d1 x0 x1 x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e30 x0 x1)) : (d2 (op (d1 x0 x1 x0 x0) x1) x1) = (d2 (d3 x0 x1) x1)))
  have e75 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 (d4 x0 x1) x1) := fun x0 x1 => (((e26 (op x0 (op x1 x1)) x1).symm : (op x0 (op x1 x1)) = (d2 (op (op x0 (op x1 x1)) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e54 x0 x1)) : (d2 (op (op x0 (op x1 x1)) x1) x1) = (d2 (d4 x0 x1) x1)))
  have e82 : ∀ (x1 x2 x3 x4 : M), (op (op (op (d1 x4 x1 x2 x3) x1) (op x1 x1)) x1) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (d1 h x1 x2 x3) x1) (op x1 x1))) (fun (h : M) => ⟨(op h x1), (e27 h x1 x2 x3)⟩) (op (op (op (d1 x4 x1 x2 x3) x1) (op x1 x1)) x1) x4 (e27 (op (op (d1 x4 x1 x2 x3) x1) (op x1 x1)) x1 x2 x3)
  have e83 : ∀ (x0 x1 x2 x3 : M), (d4 (op (d1 x0 x1 x2 x3) x1) x1) = x0 := fun x0 x1 x2 x3 => (((e54 (op (d1 x0 x1 x2 x3) x1) x1).symm : (d4 (op (d1 x0 x1 x2 x3) x1) x1) = (op (op (op (d1 x0 x1 x2 x3) x1) (op x1 x1)) x1)).trans ((e82 x1 x2 x3 x0) : (op (op (op (d1 x0 x1 x2 x3) x1) (op x1 x1)) x1) = x0))
  have e94 : ∀ (x1 x2 x3 x4 : M), (op (d1 (d4 x4 x1) x1 x2 x3) x1) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d4 h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2 x3) x1), (e83 h x1 x2 x3)⟩) (op (d1 (d4 x4 x1) x1 x2 x3) x1) x4 (e83 (d4 x4 x1) x1 x2 x3)
  obtain ⟨d5, e95⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (d1 x0 x1 x0 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0 x0) x1), fun x0 x1 => rfl⟩
  have e96 : ∀ (x0 x1 : M), (d3 x0 x1) = (d5 x0 x1) := fun x0 x1 => (((e30 x0 x1).symm : (d3 x0 x1) = (op (d1 x0 x1 x0 x0) x1)).trans ((e95 x0 x1).symm : (op (d1 x0 x1 x0 x0) x1) = (d5 x0 x1)))
  have e97 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e95 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (op (d1 x0 x1 x0 x0) x1) x1)).trans ((e83 x0 x1 x0 x0) : (d4 (op (d1 x0 x1 x0 x0) x1) x1) = x0))
  have e98 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((e95 (d4 x0 x1) x1) : (d5 (d4 x0 x1) x1) = (op (d1 (d4 x0 x1) x1 (d4 x0 x1) (d4 x0 x1)) x1)).trans ((e94 x1 (d4 x0 x1) (d4 x0 x1) x0) : (op (d1 (d4 x0 x1) x1 (d4 x0 x1) (d4 x0 x1)) x1) = x0))
  have e100 : ∀ (x1 x2 x3 x4 : M), (d1 (d4 (op x4 x1) x1) x1 x2 x3) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d4 (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2 x3), (e83 h x1 x2 x3)⟩) (d1 (d4 (op x4 x1) x1) x1 x2 x3) x4 (e83 (d4 (op x4 x1) x1) x1 x2 x3)
  have e101 : ∀ (x0 x1 x2 x3 : M), (d1 (d4 (op x0 x1) x1) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => ((e100 x1 x2 x3 x0) : (d1 (d4 (op x0 x1) x1) x1 x2 x3) = x0)
  have e102 : ∀ (x0 x1 x2 x3 : M), (d4 (op x0 x1) x1) = (i1 x0 x1 x2 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d4 (op h x1) x1)) (e14 x0 x1 x2 x3).symm) : (d4 (op x0 x1) x1) = (d4 (op (d1 (i1 x0 x1 x2 x3) x1 x2 x3) x1) x1)).trans ((e83 (i1 x0 x1 x2 x3) x1 x2 x3) : (d4 (op (d1 (i1 x0 x1 x2 x3) x1 x2 x3) x1) x1) = (i1 x0 x1 x2 x3)))
  have e105 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 x1 x2 x3) x1) = (d5 x0 x1) := fun x0 x1 x2 x3 => (((e98 (op (d1 x0 x1 x2 x3) x1) x1).symm : (op (d1 x0 x1 x2 x3) x1) = (d5 (d4 (op (d1 x0 x1 x2 x3) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d5 h x1)) (e83 x0 x1 x2 x3)) : (d5 (d4 (op (d1 x0 x1 x2 x3) x1) x1) x1) = (d5 x0 x1)))
  have e132 : ∀ (x0 x1 : M), (d1 x0 x1 x0 x0) = (d2 (d5 x0 x1) x1) := fun x0 x1 => (((e67 x0 x1) : (d1 x0 x1 x0 x0) = (d2 (d3 x0 x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e96 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (d5 x0 x1) x1)))
  have e149 : ∀ (x0 x1 x2 x3 : M), (i1 (d2 x0 x1) x1 x2 x3) = (d4 x0 x1) := fun x0 x1 x2 x3 => (((e102 (d2 x0 x1) x1 x2 x3).symm : (i1 (d2 x0 x1) x1 x2 x3) = (d4 (op (d2 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d4 h x1)) (e25 x0 x1)) : (d4 (op (d2 x0 x1) x1) x1) = (d4 x0 x1)))
  have e150 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x0 x0) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => (((((e102 (d1 x0 x1 x0 x0) x1 x2 x3).symm : (i1 (d1 x0 x1 x0 x0) x1 x2 x3) = (d4 (op (d1 x0 x1 x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d4 h x1)) (e30 x0 x1)) : (d4 (op (d1 x0 x1 x0 x0) x1) x1) = (d4 (d3 x0 x1) x1))).trans ((congrArg (fun (h : M) => (d4 h x1)) (e96 x0 x1)) : (d4 (d3 x0 x1) x1) = (d4 (d5 x0 x1) x1))).trans ((e97 x0 x1) : (d4 (d5 x0 x1) x1) = x0))
  have e155 : ∀ (x0 x1 x2 x3 x4 x5 : M), (d1 (i1 x0 x1 x2 x3) x1 x4 x5) = x0 := fun x0 x1 x2 x3 x4 x5 => (((congrArg (fun (h : M) => (d1 h x1 x4 x5)) (e102 x0 x1 x2 x3).symm) : (d1 (i1 x0 x1 x2 x3) x1 x4 x5) = (d1 (d4 (op x0 x1) x1) x1 x4 x5)).trans ((e101 x0 x1 x4 x5) : (d1 (d4 (op x0 x1) x1) x1 x4 x5) = x0))
  have e158 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (d2 (d5 x0 x1) x1) := fun x0 x1 x2 x3 => (((e26 (d1 x0 x1 x2 x3) x1).symm : (d1 x0 x1 x2 x3) = (d2 (op (d1 x0 x1 x2 x3) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e105 x0 x1 x2 x3)) : (d2 (op (d1 x0 x1 x2 x3) x1) x1) = (d2 (d5 x0 x1) x1)))
  have e167 : ∀ (x1 x2 x3 x4 : M), (d1 (i1 x4 x1 x2 x3) x1 (i1 x4 x1 x2 x3) (i1 x4 x1 x2 x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (i1 h x1 x2 x3)) (fun (h : M) => ⟨(d1 h x1 h h), (e150 h x1 x2 x3)⟩) (d1 (i1 x4 x1 x2 x3) x1 (i1 x4 x1 x2 x3) (i1 x4 x1 x2 x3)) x4 (e150 (i1 x4 x1 x2 x3) x1 x2 x3)
  have e168 : ∀ (x0 x1 x2 x3 : M), (d2 (d5 (i1 x0 x1 x2 x3) x1) x1) = x0 := fun x0 x1 x2 x3 => (((e132 (i1 x0 x1 x2 x3) x1).symm : (d2 (d5 (i1 x0 x1 x2 x3) x1) x1) = (d1 (i1 x0 x1 x2 x3) x1 (i1 x0 x1 x2 x3) (i1 x0 x1 x2 x3))).trans ((e167 x1 x2 x3 x0) : (d1 (i1 x0 x1 x2 x3) x1 (i1 x0 x1 x2 x3) (i1 x0 x1 x2 x3)) = x0))
  have e169 : ∀ (x1 x2 x3 x4 : M), (d5 (i1 (d2 x4 x1) x1 x2 x3) x1) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(d5 (i1 h x1 x2 x3) x1), (e168 h x1 x2 x3)⟩) (d5 (i1 (d2 x4 x1) x1 x2 x3) x1) x4 (e168 (d2 x4 x1) x1 x2 x3)
  obtain ⟨d6, e170⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d5 (i1 x0 x1 x0 x0) x1) := ⟨fun x0 x1 => (d5 (i1 x0 x1 x0 x0) x1), fun x0 x1 => rfl⟩
  have e172 : ∀ (x0 x1 : M), (d2 (d6 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e170 x0 x1)) : (d2 (d6 x0 x1) x1) = (d2 (d5 (i1 x0 x1 x0 x0) x1) x1)).trans ((e168 x0 x1 x0 x0) : (d2 (d5 (i1 x0 x1 x0 x0) x1) x1) = x0))
  have e173 : ∀ (x0 x1 : M), (d6 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e170 (d2 x0 x1) x1) : (d6 (d2 x0 x1) x1) = (d5 (i1 (d2 x0 x1) x1 (d2 x0 x1) (d2 x0 x1)) x1)).trans ((e169 x1 (d2 x0 x1) (d2 x0 x1) x0) : (d5 (i1 (d2 x0 x1) x1 (d2 x0 x1) (d2 x0 x1)) x1) = x0))
  have e178 : ∀ (x0 x1 : M), (op x0 x1) = (d6 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e172 x0 x1).symm) : (op x0 x1) = (op (d2 (d6 x0 x1) x1) x1)).trans ((e25 (d6 x0 x1) x1) : (op (d2 (d6 x0 x1) x1) x1) = (d6 x0 x1)))
  have e186 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (d6 x0 (d6 x1 x1)) := fun x0 x1 => ((((e75 x0 x1).symm : (d2 (d4 x0 x1) x1) = (op x0 (op x1 x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e178 x1 x1)) : (op x0 (op x1 x1)) = (op x0 (d6 x1 x1)))).trans ((e178 x0 (d6 x1 x1)) : (op x0 (d6 x1 x1)) = (d6 x0 (d6 x1 x1))))
  have e189 : ∀ (x0 x1 : M), (d6 (d6 x0 (d6 x1 x1)) x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h x1)) (e186 x0 x1).symm) : (d6 (d6 x0 (d6 x1 x1)) x1) = (d6 (d2 (d4 x0 x1) x1) x1)).trans ((e173 (d4 x0 x1) x1) : (d6 (d2 (d4 x0 x1) x1) x1) = (d4 x0 x1)))
  have e207 : ∀ (x0 x1 x2 x3 : M), (d6 (d6 x0 (d6 (d6 x0 x1) x2)) x3) = (d1 x3 x0 x1 x2) := fun x0 x1 x2 x3 => ((((((e178 (d6 x0 (d6 (d6 x0 x1) x2)) x3).symm : (d6 (d6 x0 (d6 (d6 x0 x1) x2)) x3) = (op (d6 x0 (d6 (d6 x0 x1) x2)) x3)).trans ((congrArg (fun (h : M) => (op h x3)) (e178 x0 (d6 (d6 x0 x1) x2)).symm) : (op (d6 x0 (d6 (d6 x0 x1) x2)) x3) = (op (op x0 (d6 (d6 x0 x1) x2)) x3))).trans ((congrArg (fun (h : M) => (op (op x0 h) x3)) (e178 (d6 x0 x1) x2).symm) : (op (op x0 (d6 (d6 x0 x1) x2)) x3) = (op (op x0 (op (d6 x0 x1) x2)) x3))).trans ((congrArg (fun (h : M) => (op (op x0 (op h x2)) x3)) (e178 x0 x1).symm) : (op (op x0 (op (d6 x0 x1) x2)) x3) = (op (op x0 (op (op x0 x1) x2)) x3))).trans ((e12 x0 x1 x2 x3) : (op (op x0 (op (op x0 x1) x2)) x3) = (d1 x3 x0 x1 x2)))
  have e217 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d6 x2 x2) x2) = (d6 (d6 x1 (d4 x1 x2)) x0) := fun x0 x1 x2 => (((e207 x1 (d6 x2 x2) x2 x0).symm : (d1 x0 x1 (d6 x2 x2) x2) = (d6 (d6 x1 (d6 (d6 x1 (d6 x2 x2)) x2)) x0)).trans ((congrArg (fun (h : M) => (d6 (d6 x1 h) x0)) (e189 x1 x2)) : (d6 (d6 x1 (d6 (d6 x1 (d6 x2 x2)) x2)) x0) = (d6 (d6 x1 (d4 x1 x2)) x0)))
  have e374 : ∀ (x0 x1 x2 x3 x4 : M), (d6 (d6 x0 (d4 x0 x1)) (i1 x2 x0 x3 x4)) = x2 := fun x0 x1 x2 x3 x4 => (((e217 (i1 x2 x0 x3 x4) x0 x1).symm : (d6 (d6 x0 (d4 x0 x1)) (i1 x2 x0 x3 x4)) = (d1 (i1 x2 x0 x3 x4) x0 (d6 x1 x1) x1)).trans ((e155 x2 x0 x3 x4 (d6 x1 x1) x1) : (d1 (i1 x2 x0 x3 x4) x0 (d6 x1 x1) x1) = x2))
  have e539 : ∀ (x0 x1 x2 : M), (d2 (d5 x0 x1) x1) = (d6 (d6 x1 x2) x0) := fun x0 x1 x2 => ((((e158 x0 x1 (d4 x1 x0) (i1 x2 x1 x0 x0)).symm : (d2 (d5 x0 x1) x1) = (d1 x0 x1 (d4 x1 x0) (i1 x2 x1 x0 x0))).trans ((e207 x1 (d4 x1 x0) (i1 x2 x1 x0 x0) x0).symm : (d1 x0 x1 (d4 x1 x0) (i1 x2 x1 x0 x0)) = (d6 (d6 x1 (d6 (d6 x1 (d4 x1 x0)) (i1 x2 x1 x0 x0))) x0))).trans ((congrArg (fun (h : M) => (d6 (d6 x1 h) x0)) (e374 x1 x0 x2 x0 x0)) : (d6 (d6 x1 (d6 (d6 x1 (d4 x1 x0)) (i1 x2 x1 x0 x0))) x0) = (d6 (d6 x1 x2) x0)))
  have e565 : ∀ (x0 x1 : M), (d2 (d5 x0 x1) x1) = (d4 x1 x0) := fun x0 x1 => (((e539 x0 x1 (d6 x0 x0)) : (d2 (d5 x0 x1) x1) = (d6 (d6 x1 (d6 x0 x0)) x0)).trans ((e189 x1 x0) : (d6 (d6 x1 (d6 x0 x0)) x0) = (d4 x1 x0)))
  have e613 : ∀ (x0 x1 x2 x3 : M), (i1 (d4 x0 x1) x0 x2 x3) = x1 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (i1 h x0 x2 x3)) (e565 x1 x0).symm) : (i1 (d4 x0 x1) x0 x2 x3) = (i1 (d2 (d5 x1 x0) x0) x0 x2 x3)).trans ((e149 (d5 x1 x0) x0 x2 x3) : (i1 (d2 (d5 x1 x0) x0) x0 x2 x3) = (d4 (d5 x1 x0) x0))).trans ((e97 x1 x0) : (d4 (d5 x1 x0) x0) = x1))
  have e677 : ∀ (x0 x1 x2 : M), (d6 (d6 x0 x1) x2) = (d4 x0 x2) := fun x0 x1 x2 => (((e539 x2 x0 x1).symm : (d6 (d6 x0 x1) x2) = (d2 (d5 x2 x0) x0)).trans ((e565 x2 x0) : (d2 (d5 x2 x0) x0) = (d4 x0 x2)))
  have e678 : ∀ (x0 x1 x2 : M), (d6 x0 x1) = (d6 x0 (d6 x2 x2)) := fun x0 x1 x2 => ((((e172 (d6 x0 x1) x2).symm : (d6 x0 x1) = (d2 (d6 (d6 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e677 x0 x1 x2)) : (d2 (d6 (d6 x0 x1) x2) x2) = (d2 (d4 x0 x2) x2))).trans ((e186 x0 x2) : (d2 (d4 x0 x2) x2) = (d6 x0 (d6 x2 x2))))
  have e687 : ∀ (x0 x1 x2 : M), (d2 (d6 x0 (d6 x1 x1)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e678 x0 x2 x1).symm) : (d2 (d6 x0 (d6 x1 x1)) x2) = (d2 (d6 x0 x2) x2)).trans ((e172 x0 x2) : (d2 (d6 x0 x2) x2) = x0))
  have e726 : ∀ (x0 x1 x2 : M), (d2 (d6 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e678 x0 x1 x0)) : (d2 (d6 x0 x1) x2) = (d2 (d6 x0 (d6 x0 x0)) x2)).trans ((e687 x0 x0 x2) : (d2 (d6 x0 (d6 x0 x0)) x2) = x0))
  have e728 : ∀ (x1 x2 x3 : M), (d6 (d2 x3 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h x2)) (fun (h : M) => ⟨(d6 h x1), (e726 h x1 x2)⟩) (d6 (d2 x3 x2) x1) x3 (e726 (d2 x3 x2) x1 x2)
  have e729 : ∀ (x0 x1 x2 : M), (d6 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => ((e728 x2 x1 x0) : (d6 (d2 x0 x1) x2) = x0)
  have e737 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = (d4 x0 x2) := fun x0 x1 x2 => ((((e677 x0 (d6 x2 x2) x1).symm : (d4 x0 x1) = (d6 (d6 x0 (d6 x2 x2)) x1)).trans ((congrArg (fun (h : M) => (d6 h x1)) (e186 x0 x2).symm) : (d6 (d6 x0 (d6 x2 x2)) x1) = (d6 (d2 (d4 x0 x2) x2) x1))).trans ((e729 (d4 x0 x2) x2 x1) : (d6 (d2 (d4 x0 x2) x2) x1) = (d4 x0 x2)))
  have e758 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e613 x0 x0 x0 x0).symm : x0 = (i1 (d4 x0 x0) x0 x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0 x0)) (e737 x0 x1 x0).symm) : (i1 (d4 x0 x0) x0 x0 x0) = (i1 (d4 x0 x1) x0 x0 x0))).trans ((e613 x0 x1 x0 x0) : (i1 (d4 x0 x1) x0 x0 x0) = x1))
  intro ua ub
  exact (e758 ua ua).symm.trans (e758 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x1 x2) x3)) x0) x1) (op x1 x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op (op x2 x3) x2) x1)) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op (op x2 x3) x2) x1)) x0)) x1) := e0
  have j2 : ∀ (c910 c911 c912 c900 c901 : M), (op (op c900 (op (op (op c911 c912) c911) c910)) c900) = (op (op c901 (op (op (op c911 c912) c911) c910)) c901) → c900 = c901 := by
    intro c910 c911 c912 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x0) (op (op x1 (op (op (op x2 x3) x2) x0)) x1)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 x0) (op (op x1 (op (op (op x2 x3) x2) x0)) x1)) x0) = x1)
    have s2_4 : (op (op c900 (op (op (op c911 c912) c911) c910)) c900) = (op (op c901 (op (op (op c911 c912) c911) c910)) c901) := (hyp : (op (op c900 (op (op (op c911 c912) c911) c910)) c900) = (op (op c901 (op (op (op c911 c912) c911) c910)) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c911 c912).symm : c900 = (op (op (op c910 c910) (op (op c900 (op (op (op c911 c912) c911) c910)) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 c910) h) c910)) s2_4) : (op (op (op c910 c910) (op (op c900 (op (op (op c911 c912) c911) c910)) c900)) c910) = (op (op (op c910 c910) (op (op c901 (op (op (op c911 c912) c911) c910)) c901)) c910))).trans ((s2_3 c910 c901 c911 c912) : (op (op (op c910 c910) (op (op c901 (op (op (op c911 c912) c911) c910)) c901)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M → M, ∀ (x1 x2 x3 x4 : M), (op (op (i1 x4 x1 x2 x3) (op (op (op x2 x3) x2) x1)) (i1 x4 x1 x2 x3)) = x4 :=
    ⟨fun x4 x1 x2 x3 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op (op (op x2 x3) x2) x1)) x0)) (fun a b h => j2 x1 x2 x3 a b h) x4), fun x1 x2 x3 x4 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op (op (op x2 x3) x2) x1)) x0)) (fun a b h => j2 x1 x2 x3 a b h) x4)⟩
  have e3 : ∀ (x0 x1 x2 x3 : M), (i1 (op (op x0 (op (op (op x2 x3) x2) x1)) x0) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => j2 x1 x2 x3 (i1 (op (op x0 (op (op (op x2 x3) x2) x1)) x0) x1 x2 x3) x0 (e2 x1 x2 x3 (op (op x0 (op (op (op x2 x3) x2) x1)) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x0) (op (op x1 (op (op (op x2 x3) x2) x0)) x1)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 x0) (op (op x1 (op (op (op x2 x3) x2) x0)) x1)) x0) = x1)
  have e6 : ∀ (x0 x1 x2 x3 : M), (i1 (op (op x0 (op (op (op x1 x2) x1) x3)) x0) x3 x1 x2) = x0 := fun x0 x1 x2 x3 => ((e3 x0 x3 x1 x2) : (i1 (op (op x0 (op (op (op x1 x2) x1) x3)) x0) x3 x1 x2) = x0)
  have e7 : ∀ (x1 x2 x3 x4 : M), (op (op (i1 x4 x3 x1 x2) (op (op (op x1 x2) x1) x3)) (i1 x4 x3 x1 x2)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (i1 h x3 x1 x2)) (fun (h : M) => ⟨(op (op h (op (op (op x1 x2) x1) x3)) h), (e6 h x1 x2 x3)⟩) (op (op (i1 x4 x3 x1 x2) (op (op (op x1 x2) x1) x3)) (i1 x4 x3 x1 x2)) x4 (e6 (i1 x4 x3 x1 x2) x1 x2 x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M → M, ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (op (op x0 (op (op (op x1 x2) x1) x3)) x0) := ⟨fun x0 x1 x2 x3 => (op (op x0 (op (op (op x1 x2) x1) x3)) x0), fun x0 x1 x2 x3 => rfl⟩
  have e9 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op (op x1 x2) x1) x3)) x0) = (d1 x0 x1 x2 x3) := fun x0 x1 x2 x3 => ((e8 x0 x1 x2 x3).symm : (op (op x0 (op (op (op x1 x2) x1) x3)) x0) = (d1 x0 x1 x2 x3))
  have e11 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2 x3) x2 x3 x1) = x0 := fun x0 x1 x2 x3 => (((e8 (i1 x0 x1 x2 x3) x2 x3 x1) : (d1 (i1 x0 x1 x2 x3) x2 x3 x1) = (op (op (i1 x0 x1 x2 x3) (op (op (op x2 x3) x2) x1)) (i1 x0 x1 x2 x3))).trans ((e7 x2 x3 x1 x0) : (op (op (i1 x0 x1 x2 x3) (op (op (op x2 x3) x2) x1)) (i1 x0 x1 x2 x3)) = x0))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x0) (d1 x1 x2 x3 x0)) x0) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e9 x1 x2 x3 x0).symm) : (op (op (op x0 x0) (d1 x1 x2 x3 x0)) x0) = (op (op (op x0 x0) (op (op x1 (op (op (op x2 x3) x2) x0)) x1)) x0)).trans ((e4 x0 x1 x2 x3) : (op (op (op x0 x0) (op (op x1 (op (op (op x2 x3) x2) x0)) x1)) x0) = x1))
  have e18 : ∀ (x0 x2 x3 x4 : M), (op (op x0 x0) (d1 (op x4 x0) x2 x3 x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (d1 h x2 x3 x0)), (e17 x0 h x2 x3)⟩) (op (op x0 x0) (d1 (op x4 x0) x2 x3 x0)) x4 (e17 x0 (op x4 x0) x2 x3)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 x1) (d1 x0 x0 x0 x1)) := ⟨fun x0 x1 => (op (op x1 x1) (d1 x0 x0 x0 x1)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 x1) (d1 x0 x0 x0 x1)) x1)).trans ((e17 x1 x0 x0 x0) : (op (op (op x1 x1) (d1 x0 x0 x0 x1)) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 x1) (d1 (op x0 x1) (op x0 x1) (op x0 x1) x1))).trans ((e18 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 x1) (d1 (op x0 x1) (op x0 x1) (op x0 x1) x1)) = x0))
  have e24 : ∀ (x0 x2 x3 x4 : M), (d1 (op (op (op x0 x0) x4) x0) x2 x3 x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 x0) h) x0)) (fun (h : M) => ⟨(d1 h x2 x3 x0), (e17 x0 h x2 x3)⟩) (d1 (op (op (op x0 x0) x4) x0) x2 x3 x0) x4 (e17 x0 (op (op (op x0 x0) x4) x0) x2 x3)
  have e25 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 x0) x1) x0) x2 x3 x0) = x1 := fun x0 x1 x2 x3 => ((e24 x0 x2 x3 x1) : (d1 (op (op (op x0 x0) x1) x0) x2 x3 x0) = x1)
  have e26 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2 x3) = (op (op (op x1 x1) x0) x1) := fun x0 x1 x2 x3 => (((e17 x1 (i1 x0 x1 x2 x3) x2 x3).symm : (i1 x0 x1 x2 x3) = (op (op (op x1 x1) (d1 (i1 x0 x1 x2 x3) x2 x3 x1)) x1)).trans ((congrArg (fun (h : M) => (op (op (op x1 x1) h) x1)) (e11 x0 x1 x2 x3)) : (op (op (op x1 x1) (d1 (i1 x0 x1 x2 x3) x2 x3 x1)) x1) = (op (op (op x1 x1) x0) x1)))
  have e32 : ∀ (x0 x1 x2 x3 : M), (d2 (d1 x0 x1 x2 x3) x0) = (op x0 (op (op (op x1 x2) x1) x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x0)) (e9 x0 x1 x2 x3).symm) : (d2 (d1 x0 x1 x2 x3) x0) = (d2 (op (op x0 (op (op (op x1 x2) x1) x3)) x0) x0)).trans ((e22 (op x0 (op (op (op x1 x2) x1) x3)) x0) : (d2 (op (op x0 (op (op (op x1 x2) x1) x3)) x0) x0) = (op x0 (op (op (op x1 x2) x1) x3))))
  have e44 : ∀ (x0 x1 x2 x3 x4 x5 : M), (d1 x0 x1 x2 x3) = (d1 x0 x4 x5 x3) := fun x0 x1 x2 x3 x4 x5 => (((congrArg (fun (h : M) => (d1 h x1 x2 x3)) (e17 x3 x0 x4 x5).symm) : (d1 x0 x1 x2 x3) = (d1 (op (op (op x3 x3) (d1 x0 x4 x5 x3)) x3) x1 x2 x3)).trans ((e25 x3 (d1 x0 x4 x5 x3) x1 x2) : (d1 (op (op (op x3 x3) (d1 x0 x4 x5 x3)) x3) x1 x2 x3) = (d1 x0 x4 x5 x3)))
  have e48 : ∀ (x0 x1 x2 x3 x4 x5 : M), (d1 (i1 x0 x1 x2 x3) x4 x5 x1) = x0 := fun x0 x1 x2 x3 x4 x5 => (((e44 (i1 x0 x1 x2 x3) x2 x3 x1 x4 x5).symm : (d1 (i1 x0 x1 x2 x3) x4 x5 x1) = (d1 (i1 x0 x1 x2 x3) x2 x3 x1)).trans ((e11 x0 x1 x2 x3) : (d1 (i1 x0 x1 x2 x3) x2 x3 x1) = x0))
  have e56 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x1 x1) = (op (op x0 (i1 x1 x1 x2 x3)) x0) := fun x0 x1 x2 x3 => (((e9 x0 x1 x1 x1).symm : (d1 x0 x1 x1 x1) = (op (op x0 (op (op (op x1 x1) x1) x1)) x0)).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (e26 x1 x1 x2 x3).symm) : (op (op x0 (op (op (op x1 x1) x1) x1)) x0) = (op (op x0 (i1 x1 x1 x2 x3)) x0)))
  have e78 : ∀ (x0 x1 x2 x3 : M), (op x0 (i1 x1 x1 x2 x3)) = (d2 (d1 x0 x1 x1 x1) x0) := fun x0 x1 x2 x3 => (((e22 (op x0 (i1 x1 x1 x2 x3)) x0).symm : (op x0 (i1 x1 x1 x2 x3)) = (d2 (op (op x0 (i1 x1 x1 x2 x3)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e56 x0 x1 x2 x3).symm) : (d2 (op (op x0 (i1 x1 x1 x2 x3)) x0) x0) = (d2 (d1 x0 x1 x1 x1) x0)))
  have e91 : ∀ (x0 x1 x2 x3 : M), (d2 (d2 (d1 x0 x1 x1 x1) x0) (i1 x1 x1 x2 x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h (i1 x1 x1 x2 x3))) (e78 x0 x1 x2 x3).symm) : (d2 (d2 (d1 x0 x1 x1 x1) x0) (i1 x1 x1 x2 x3)) = (d2 (op x0 (i1 x1 x1 x2 x3)) (i1 x1 x1 x2 x3))).trans ((e22 x0 (i1 x1 x1 x2 x3)) : (d2 (op x0 (i1 x1 x1 x2 x3)) (i1 x1 x1 x2 x3)) = x0))
  obtain ⟨d3, e135⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 (d1 x0 x1 x1 x1) x0) := ⟨fun x0 x1 => (d2 (d1 x0 x1 x1 x1) x0), fun x0 x1 => rfl⟩
  have e136 : ∀ (x0 x1 : M), (d2 (d1 x0 x1 x1 x1) x0) = (d3 x0 x1) := fun x0 x1 => ((e135 x0 x1).symm : (d2 (d1 x0 x1 x1 x1) x0) = (d3 x0 x1))
  have e137 : ∀ (x0 x1 x2 x3 : M), (d2 (d3 x0 x1) (i1 x1 x1 x2 x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h (i1 x1 x1 x2 x3))) (e135 x0 x1)) : (d2 (d3 x0 x1) (i1 x1 x1 x2 x3)) = (d2 (d2 (d1 x0 x1 x1 x1) x0) (i1 x1 x1 x2 x3))).trans ((e91 x0 x1 x2 x3) : (d2 (d2 (d1 x0 x1 x1 x1) x0) (i1 x1 x1 x2 x3)) = x0))
  have e149 : ∀ (x0 x1 x2 x3 : M), (op x0 (i1 x1 x1 x2 x3)) = (d3 x0 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (i1 x1 x1 x2 x3))) (e137 x0 x1 x2 x3).symm) : (op x0 (i1 x1 x1 x2 x3)) = (op (d2 (d3 x0 x1) (i1 x1 x1 x2 x3)) (i1 x1 x1 x2 x3))).trans ((e21 (d3 x0 x1) (i1 x1 x1 x2 x3)) : (op (d2 (d3 x0 x1) (i1 x1 x1 x2 x3)) (i1 x1 x1 x2 x3)) = (d3 x0 x1)))
  have e166 : ∀ (x0 x1 x2 x3 : M), (d2 (d1 x0 x1 x2 x3) x0) = (d3 x0 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x0)) (e44 x0 x3 x3 x3 x1 x2).symm) : (d2 (d1 x0 x1 x2 x3) x0) = (d2 (d1 x0 x3 x3 x3) x0)).trans ((e136 x0 x3) : (d2 (d1 x0 x3 x3 x3) x0) = (d3 x0 x3)))
  have e169 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (i1 x0 x1 x2 x3)) = (d3 (i1 x0 x1 x2 x3) x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h (i1 x0 x1 x2 x3))) (e48 x0 x1 x2 x3 x1 x1).symm) : (d2 x0 (i1 x0 x1 x2 x3)) = (d2 (d1 (i1 x0 x1 x2 x3) x1 x1 x1) (i1 x0 x1 x2 x3))).trans ((e136 (i1 x0 x1 x2 x3) x1) : (d2 (d1 (i1 x0 x1 x2 x3) x1 x1 x1) (i1 x0 x1 x2 x3)) = (d3 (i1 x0 x1 x2 x3) x1)))
  have e1123 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op (op x1 x2) x1) x3)) = (d3 x0 x3) := fun x0 x1 x2 x3 => (((e32 x0 x1 x2 x3).symm : (op x0 (op (op (op x1 x2) x1) x3)) = (d2 (d1 x0 x1 x2 x3) x0)).trans ((e166 x0 x1 x2 x3) : (d2 (d1 x0 x1 x2 x3) x0) = (d3 x0 x3)))
  have e1138 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op (d3 x1 x2) x1) x3)) = (d3 x0 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op h x1) x3))) (e149 x1 x2 x0 x0).symm) : (op x0 (op (op (d3 x1 x2) x1) x3)) = (op x0 (op (op (op x1 (i1 x2 x2 x0 x0)) x1) x3))).trans ((e1123 x0 x1 (i1 x2 x2 x0 x0) x3) : (op x0 (op (op (op x1 (i1 x2 x2 x0 x0)) x1) x3)) = (d3 x0 x3)))
  have e1430 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d3 x0 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op h x2))) (e21 x1 (i1 x1 x0 x0 x0)).symm) : (op x0 (op x1 x2)) = (op x0 (op (op (d2 x1 (i1 x1 x0 x0 x0)) (i1 x1 x0 x0 x0)) x2))).trans ((congrArg (fun (h : M) => (op x0 (op (op h (i1 x1 x0 x0 x0)) x2))) (e169 x1 x0 x0 x0)) : (op x0 (op (op (d2 x1 (i1 x1 x0 x0 x0)) (i1 x1 x0 x0 x0)) x2)) = (op x0 (op (op (d3 (i1 x1 x0 x0 x0) x0) (i1 x1 x0 x0 x0)) x2)))).trans ((e1138 x0 (i1 x1 x0 x0 x0) x0 x2) : (op x0 (op (op (d3 (i1 x1 x0 x0 x0) x0) (i1 x1 x0 x0 x0)) x2)) = (d3 x0 x2)))
  have e1474 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e21 x1 x2).symm) : (op x0 x1) = (op x0 (op (d2 x1 x2) x2))).trans ((e1430 x0 (d2 x1 x2) x2) : (op x0 (op (d2 x1 x2) x2)) = (d3 x0 x2)))
  have e1528 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (op (d3 (op x0 x0) x1) x0) x2 x3 x0) = x4 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 (op h x0) x2 x3 x0)) (e1474 (op x0 x0) x4 x1).symm) : (d1 (op (d3 (op x0 x0) x1) x0) x2 x3 x0) = (d1 (op (op (op x0 x0) x4) x0) x2 x3 x0)).trans ((e25 x0 x4 x2 x3) : (d1 (op (op (op x0 x0) x4) x0) x2 x3 x0) = x4))
  intro ua ub
  exact (e1528 ua ua ua ua ua).symm.trans (e1528 ua ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op (op x2 x3) x2) x1)) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

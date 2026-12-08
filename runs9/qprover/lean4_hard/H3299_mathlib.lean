import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op (op x0 x2) x2)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op (op x0 x2) x2)) x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 (op (op c900 c910) c910)) c900) = (op (op c901 (op (op c901 c910) c910)) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op (op x1 x2) x2)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op (op x1 x2) x2)) x1)) x0) x0) = x1)
    have s2_4 : (op (op c900 (op (op c900 c910) c910)) c900) = (op (op c901 (op (op c901 c910) c910)) c901) := (hyp : (op (op c900 (op (op c900 c910) c910)) c900) = (op (op c901 (op (op c901 c910) c910)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op (op (op c900 (op (op c900 (op (op c900 c910) c910)) c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 h) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 (op (op c900 c910) c910)) c900)) c900) c900) = (op (op (op c900 (op (op c901 (op (op c901 c910) c910)) c901)) c900) c900))).trans ((s2_3 c900 c901 c910) : (op (op (op c900 (op (op c901 (op (op c901 c910) c910)) c901)) c900) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op (op (i1 x2 x1) x1) x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op (op x0 x1) x1)) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op (op x0 x1) x1)) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 (op (op x0 x1) x1)) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 (op (op x0 x1) x1)) x0) x1) x0 (e2 x1 (op (op x0 (op (op x0 x1) x1)) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op (op x1 x2) x2)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op (op x1 x2) x2)) x1)) x0) x0) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op x0 (op (op x0 x1) x1)) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 (op (op x0 x1) x1)) x0) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op (op (i1 x2 x1) x1) x1)) (i1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op h (op (op h x1) x1)) h), (e6 h x1)⟩) (op (op (i1 x2 x1) (op (op (i1 x2 x1) x1) x1)) (i1 x2 x1)) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op (op x0 x1) x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op (op x0 x1) x1)) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 (op (op x0 x1) x1)) x0) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op x0 (op (op x0 x1) x1)) x0) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e8 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op (op x0 (op (op x0 x1) x1)) x0) x1)).trans ((e6 x0 x1) : (i1 (op (op x0 (op (op x0 x1) x1)) x0) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (i1 x0 x1) (op (op (i1 x0 x1) x1) x1)) (i1 x0 x1))).trans ((e7 x1 x0) : (op (op (i1 x0 x1) (op (op (i1 x0 x1) x1) x1)) (i1 x0 x1)) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d1 x1 x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e9 x1 x2).symm) : (op (op (op x0 (d1 x1 x2)) x0) x0) = (op (op (op x0 (op (op x1 (op (op x1 x2) x2)) x1)) x0) x0)).trans ((e4 x0 x1 x2) : (op (op (op x0 (op (op x1 (op (op x1 x2) x2)) x1)) x0) x0) = x1))
  have e16 : ∀ (x0 x2 x3 : M), (op (op x0 (d1 (op x3 x0) x2)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (d1 h x2)) x0), (e15 x0 h x2)⟩) (op (op x0 (d1 (op x3 x0) x2)) x0) x3 (e15 x0 (op x3 x0) x2)
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (d1 x0 x0)) x1) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x0)) x1), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op x0 (d1 x1 x1)) x0) = (d2 x1 x0) := fun x0 x1 => ((e17 x1 x0).symm : (op (op x0 (d1 x1 x1)) x0) = (d2 x1 x0))
  have e19 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (d1 x0 x0)) x1) x1)).trans ((e15 x1 x0 x0) : (op (op (op x1 (d1 x0 x0)) x1) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (d1 (op x0 x1) (op x0 x1))) x1)).trans ((e16 x1 (op x0 x1) x0) : (op (op x1 (d1 (op x0 x1) (op x0 x1))) x1) = x0))
  have e22 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op (op x3 x0) x0) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d1 h x2)), (e15 x0 h x2)⟩) (op x0 (d1 (op (op x3 x0) x0) x2)) x3 (e15 x0 (op (op x3 x0) x0) x2)
  have e23 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op (op x1 x0) x0) x2)) = x1 := fun x0 x1 x2 => ((e22 x0 x2 x1) : (op x0 (d1 (op (op x1 x0) x0) x2)) = x1)
  have e24 : ∀ (x0 x2 x3 : M), (d1 (op (op (op x0 x3) x0) x0) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(d1 h x2), (e15 x0 h x2)⟩) (d1 (op (op (op x0 x3) x0) x0) x2) x3 (e15 x0 (op (op (op x0 x3) x0) x0) x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x1) x0) x0) x2) = x1 := fun x0 x1 x2 => ((e24 x0 x2 x1) : (d1 (op (op (op x0 x1) x0) x0) x2) = x1)
  have e26 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (op (op (op x2 x0) x2) x2) := fun x0 x1 x2 => (((e15 x2 (i1 x0 x1) x1).symm : (i1 x0 x1) = (op (op (op x2 (d1 (i1 x0 x1) x1)) x2) x2)).trans ((congrArg (fun (h : M) => (op (op (op x2 h) x2) x2)) (e11 x0 x1)) : (op (op (op x2 (d1 (i1 x0 x1) x1)) x2) x2) = (op (op (op x2 x0) x2) x2)))
  have e36 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x2)) x0) = (d2 x1 x0) := fun x0 x1 x2 => (((e20 (op (op x0 (d1 x1 x2)) x0) x0).symm : (op (op x0 (d1 x1 x2)) x0) = (d2 (op (op (op x0 (d1 x1 x2)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e15 x0 x1 x2)) : (d2 (op (op (op x0 (d1 x1 x2)) x0) x0) x0) = (d2 x1 x0)))
  have e57 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op (op x0 x1) x1) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op (op x0 x1) x1) x2))) (e23 x1 x0 x2).symm) : (d2 x0 (d1 (op (op x0 x1) x1) x2)) = (d2 (op x1 (d1 (op (op x0 x1) x1) x2)) (d1 (op (op x0 x1) x1) x2))).trans ((e20 x1 (d1 (op (op x0 x1) x1) x2)) : (d2 (op x1 (d1 (op (op x0 x1) x1) x2)) (d1 (op (op x0 x1) x1) x2)) = x1))
  have e65 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e15 x0 x0 x2).symm) : (d1 x0 x1) = (d1 (op (op (op x0 (d1 x0 x2)) x0) x0) x1)).trans ((e25 x0 (d1 x0 x2) x1) : (d1 (op (op (op x0 (d1 x0 x2)) x0) x0) x1) = (d1 x0 x2)))
  have e69 : ∀ (x0 x1 : M), (d1 x0 x0) = (d1 x0 x1) := fun x0 x1 => ((((e25 x0 (d1 x0 x0) x1).symm : (d1 x0 x0) = (d1 (op (op (op x0 (d1 x0 x0)) x0) x0) x1)).trans ((congrArg (fun (h : M) => (d1 (op h x0) x1)) (e18 x0 x0)) : (d1 (op (op (op x0 (d1 x0 x0)) x0) x0) x1) = (d1 (op (d2 x0 x0) x0) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e19 x0 x0)) : (d1 (op (d2 x0 x0) x0) x1) = (d1 x0 x1)))
  have e75 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2)) (e65 x0 x2 x1).symm) : (i1 (d1 x0 x1) x2) = (i1 (d1 x0 x2) x2)).trans ((e10 x0 x2) : (i1 (d1 x0 x2) x2) = x0))
  have e76 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e65 (i1 x0 x1) x1 x2).symm : (d1 (i1 x0 x1) x2) = (d1 (i1 x0 x1) x1)).trans ((e11 x0 x1) : (d1 (i1 x0 x1) x1) = x0))
  have e127 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 (d2 x0 x3)) (d2 x0 x3)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op (op x0 h) h) x2), (e57 x0 h x2)⟩) (d1 (op (op x0 (d2 x0 x3)) (d2 x0 x3)) x2) x3 (e57 x0 (d2 x0 x3) x2)
  obtain ⟨d3, e128⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op (op x1 x0) x0) x0) := ⟨fun x0 x1 => (d1 (op (op x1 x0) x0) x0), fun x0 x1 => rfl⟩
  have e129 : ∀ (x0 x1 : M), (d1 (op (op x0 x1) x1) x1) = (d3 x1 x0) := fun x0 x1 => ((e128 x1 x0).symm : (d1 (op (op x0 x1) x1) x1) = (d3 x1 x0))
  have e130 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e128 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op (op x0 x1) x1) x1))).trans ((e57 x0 x1 x1) : (d2 x0 (d1 (op (op x0 x1) x1) x1)) = x1))
  have e131 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e128 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1))).trans ((e127 x0 (d2 x0 x1) x1) : (d1 (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1)) = x1))
  have e145 : ∀ (x0 x1 : M), (d3 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x0 x1))) (e20 x0 x1).symm) : (d3 x0 (op x0 x1)) = (d3 (d2 (op x0 x1) x1) (op x0 x1))).trans ((e131 (op x0 x1) x1) : (d3 (d2 (op x0 x1) x1) (op x0 x1)) = x1))
  have e147 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x2) = (d3 x1 x0) := fun x0 x1 x2 => (((e131 x0 (d1 (op (op x0 x1) x1) x2)).symm : (d1 (op (op x0 x1) x1) x2) = (d3 (d2 x0 (d1 (op (op x0 x1) x1) x2)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e57 x0 x1 x2)) : (d3 (d2 x0 (d1 (op (op x0 x1) x1) x2)) x0) = (d3 x1 x0)))
  have e150 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (i1 (d3 x1 x0) x2) := fun x0 x1 x2 => (((e75 (op (op x0 x1) x1) x1 x2).symm : (op (op x0 x1) x1) = (i1 (d1 (op (op x0 x1) x1) x1) x2)).trans ((congrArg (fun (h : M) => (i1 h x2)) (e129 x0 x1)) : (i1 (d1 (op (op x0 x1) x1) x1) x2) = (i1 (d3 x1 x0) x2)))
  have e168 : ∀ (x0 x1 x2 : M), (d3 (op x0 (d1 x1 x2)) (d2 x1 x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op x0 (d1 x1 x2)) h)) (e36 x0 x1 x2).symm) : (d3 (op x0 (d1 x1 x2)) (d2 x1 x0)) = (d3 (op x0 (d1 x1 x2)) (op (op x0 (d1 x1 x2)) x0))).trans ((e145 (op x0 (d1 x1 x2)) x0) : (d3 (op x0 (d1 x1 x2)) (op (op x0 (d1 x1 x2)) x0)) = x0))
  have e342 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (op (i1 (d3 x0 x0) x2) x0) := fun x0 x1 x2 => (((e26 x0 x1 x0) : (i1 x0 x1) = (op (op (op x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e150 x0 x0 x2)) : (op (op (op x0 x0) x0) x0) = (op (i1 (d3 x0 x0) x2) x0)))
  have e525 : ∀ (x0 x1 x2 : M), (d1 (op (i1 (d3 x0 x0) x1) x0) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e342 x0 x0 x1).symm) : (d1 (op (i1 (d3 x0 x0) x1) x0) x2) = (d1 (i1 x0 x0) x2)).trans ((e76 x0 x0 x2) : (d1 (i1 x0 x0) x2) = x0))
  have e711 : ∀ (x1 x2 x3 : M), (op (i1 (d3 (d1 x3 x2) (d1 x3 x2)) x1) (d1 x3 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op (i1 (d3 h h) x1) h), (e525 h x1 x2)⟩) (op (i1 (d3 (d1 x3 x2) (d1 x3 x2)) x1) (d1 x3 x2)) x3 (e525 (d1 x3 x2) x1 x2)
  obtain ⟨d4, e712⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (i1 (d3 x0 x0) x0) x0) := ⟨fun x0 => (op (i1 (d3 x0 x0) x0) x0), fun x0 => rfl⟩
  have e713 : ∀ (x0 : M), (op (i1 (d3 x0 x0) x0) x0) = (d4 x0) := fun x0 => ((e712 x0).symm : (op (i1 (d3 x0 x0) x0) x0) = (d4 x0))
  have e714 : ∀ (x0 x1 : M), (d1 (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e712 x0)) : (d1 (d4 x0) x1) = (d1 (op (i1 (d3 x0 x0) x0) x0) x1)).trans ((e525 x0 x0 x1) : (d1 (op (i1 (d3 x0 x0) x0) x0) x1) = x0))
  have e715 : ∀ (x0 x1 : M), (d4 (d1 x0 x1)) = x0 := fun x0 x1 => (((e712 (d1 x0 x1)) : (d4 (d1 x0 x1)) = (op (i1 (d3 (d1 x0 x1) (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1))).trans ((e711 (d1 x0 x1) x1 x0) : (op (i1 (d3 (d1 x0 x1) (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1)) = x0))
  have e723 : ∀ (x0 x1 : M), (i1 x0 x1) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e714 x0 x0).symm) : (i1 x0 x1) = (i1 (d1 (d4 x0) x0) x1)).trans ((e75 (d4 x0) x0 x1) : (i1 (d1 (d4 x0) x0) x1) = (d4 x0)))
  have e724 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d2 (d4 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e714 x1 x0).symm) : (op (op x0 x1) x0) = (op (op x0 (d1 (d4 x1) x0)) x0)).trans ((e36 x0 (d4 x1) x0) : (op (op x0 (d1 (d4 x1) x0)) x0) = (d2 (d4 x1) x0)))
  have e726 : ∀ (x0 x1 : M), (d3 (op x0 x1) (d2 (d4 x1) x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op x0 h) (d2 (d4 x1) x0))) (e714 x1 x0).symm) : (d3 (op x0 x1) (d2 (d4 x1) x0)) = (d3 (op x0 (d1 (d4 x1) x0)) (d2 (d4 x1) x0))).trans ((e168 x0 (d4 x1) x0) : (d3 (op x0 (d1 (d4 x1) x0)) (d2 (d4 x1) x0)) = x0))
  have e729 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d4 (d3 x1 x0)) := fun x0 x1 => (((e715 (op (op x0 x1) x1) x0).symm : (op (op x0 x1) x1) = (d4 (d1 (op (op x0 x1) x1) x0))).trans ((congrArg (fun (h : M) => (d4 h)) (e147 x0 x1 x0)) : (d4 (d1 (op (op x0 x1) x1) x0)) = (d4 (d3 x1 x0))))
  have e750 : ∀ (x0 : M), (op (d4 (d3 x0 x0)) x0) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e723 (d3 x0 x0) x0).symm) : (op (d4 (d3 x0 x0)) x0) = (op (i1 (d3 x0 x0) x0) x0)).trans ((e713 x0) : (op (i1 (d3 x0 x0) x0) x0) = (d4 x0)))
  have e752 : ∀ (x0 : M), (d2 (d4 x0) x0) = (d4 (d3 x0 x0)) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e750 x0).symm) : (d2 (d4 x0) x0) = (d2 (op (d4 (d3 x0 x0)) x0) x0)).trans ((e20 (d4 (d3 x0 x0)) x0) : (d2 (op (d4 (d3 x0 x0)) x0) x0) = (d4 (d3 x0 x0))))
  have e756 : ∀ (x0 : M), (d3 (d4 (d3 x0 x0)) (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 (d4 (d3 x0 x0)) h)) (e750 x0).symm) : (d3 (d4 (d3 x0 x0)) (d4 x0)) = (d3 (d4 (d3 x0 x0)) (op (d4 (d3 x0 x0)) x0))).trans ((e145 (d4 (d3 x0 x0)) x0) : (d3 (d4 (d3 x0 x0)) (op (d4 (d3 x0 x0)) x0)) = x0))
  have e1305 : ∀ (x0 x1 : M), (d2 (d4 (d4 (d3 x0 x1))) x1) = (d1 x1 x0) := fun x0 x1 => ((((e724 x1 (d4 (d3 x0 x1))).symm : (d2 (d4 (d4 (d3 x0 x1))) x1) = (op (op x1 (d4 (d3 x0 x1))) x1)).trans ((congrArg (fun (h : M) => (op (op x1 h) x1)) (e729 x1 x0).symm) : (op (op x1 (d4 (d3 x0 x1))) x1) = (op (op x1 (op (op x1 x0) x0)) x1))).trans ((e9 x1 x0) : (op (op x1 (op (op x1 x0) x0)) x1) = (d1 x1 x0)))
  have e1307 : ∀ (x0 x1 : M), (d1 x0 x0) = (d2 (d4 (d4 x1)) x0) := fun x0 x1 => ((((e69 x0 (d2 x0 x1)) : (d1 x0 x0) = (d1 x0 (d2 x0 x1))).trans ((e1305 (d2 x0 x1) x0).symm : (d1 x0 (d2 x0 x1)) = (d2 (d4 (d4 (d3 (d2 x0 x1) x0))) x0))).trans ((congrArg (fun (h : M) => (d2 (d4 (d4 h)) x0)) (e131 x0 x1)) : (d2 (d4 (d4 (d3 (d2 x0 x1) x0))) x0) = (d2 (d4 (d4 x1)) x0)))
  have e1323 : ∀ (x0 : M), (d4 (d3 (d4 x0) (d4 x0))) = x0 := fun x0 => ((((((e752 (d4 x0)).symm : (d4 (d3 (d4 x0) (d4 x0))) = (d2 (d4 (d4 x0)) (d4 x0))).trans ((congrArg (fun (h : M) => (d2 (d4 (d4 h)) (d4 x0))) (e756 x0).symm) : (d2 (d4 (d4 x0)) (d4 x0)) = (d2 (d4 (d4 (d3 (d4 (d3 x0 x0)) (d4 x0)))) (d4 x0)))).trans ((e1305 (d4 (d3 x0 x0)) (d4 x0)) : (d2 (d4 (d4 (d3 (d4 (d3 x0 x0)) (d4 x0)))) (d4 x0)) = (d1 (d4 x0) (d4 (d3 x0 x0))))).trans ((e69 (d4 x0) (d4 (d3 x0 x0))).symm : (d1 (d4 x0) (d4 (d3 x0 x0))) = (d1 (d4 x0) (d4 x0)))).trans ((e714 x0 (d4 x0)) : (d1 (d4 x0) (d4 x0)) = x0))
  have e1343 : ∀ (x1 : M), (d3 (d4 (d4 x1)) (d4 (d4 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d4 h)) (fun (h : M) => ⟨(d3 (d4 h) (d4 h)), (e1323 h)⟩) (d3 (d4 (d4 x1)) (d4 (d4 x1))) x1 (e1323 (d4 x1))
  obtain ⟨d5, e1344⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (d3 (d4 x0) (d4 x0)) := ⟨fun x0 => (d3 (d4 x0) (d4 x0)), fun x0 => rfl⟩
  have e1345 : ∀ (x0 : M), (d3 (d4 x0) (d4 x0)) = (d5 x0) := fun x0 => ((e1344 x0).symm : (d3 (d4 x0) (d4 x0)) = (d5 x0))
  have e1346 : ∀ (x0 : M), (d4 (d5 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h)) (e1344 x0)) : (d4 (d5 x0)) = (d4 (d3 (d4 x0) (d4 x0)))).trans ((e1323 x0) : (d4 (d3 (d4 x0) (d4 x0))) = x0))
  have e1347 : ∀ (x0 : M), (d5 (d4 x0)) = x0 := fun x0 => (((e1344 (d4 x0)) : (d5 (d4 x0)) = (d3 (d4 (d4 x0)) (d4 (d4 x0)))).trans ((e1343 x0) : (d3 (d4 (d4 x0)) (d4 (d4 x0))) = x0))
  have e1367 : ∀ (x0 : M), (d2 (d4 x0) (d4 x0)) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d2 (d4 h) (d4 x0))) (e1323 x0).symm) : (d2 (d4 x0) (d4 x0)) = (d2 (d4 (d4 (d3 (d4 x0) (d4 x0)))) (d4 x0))).trans ((e1305 (d4 x0) (d4 x0)) : (d2 (d4 (d4 (d3 (d4 x0) (d4 x0)))) (d4 x0)) = (d1 (d4 x0) (d4 x0)))).trans ((e714 x0 (d4 x0)) : (d1 (d4 x0) (d4 x0)) = x0))
  have e1370 : ∀ (x0 x1 : M), (d1 x0 x1) = (d5 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e1346 x0).symm) : (d1 x0 x1) = (d1 (d4 (d5 x0)) x1)).trans ((e714 (d5 x0) x1) : (d1 (d4 (d5 x0)) x1) = (d5 x0)))
  have e1393 : ∀ (x0 : M), (d3 x0 x0) = (d5 (d5 x0)) := fun x0 => ((((congrArg (fun (h : M) => (d3 x0 h)) (e1346 x0).symm) : (d3 x0 x0) = (d3 x0 (d4 (d5 x0)))).trans ((congrArg (fun (h : M) => (d3 h (d4 (d5 x0)))) (e1346 x0).symm) : (d3 x0 (d4 (d5 x0))) = (d3 (d4 (d5 x0)) (d4 (d5 x0))))).trans ((e1345 (d5 x0)) : (d3 (d4 (d5 x0)) (d4 (d5 x0))) = (d5 (d5 x0))))
  have e1395 : ∀ (x0 : M), (d3 x0 (d4 x0)) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h (d4 x0))) (e1367 x0).symm) : (d3 x0 (d4 x0)) = (d3 (d2 (d4 x0) (d4 x0)) (d4 x0))).trans ((e131 (d4 x0) (d4 x0)) : (d3 (d2 (d4 x0) (d4 x0)) (d4 x0)) = (d4 x0)))
  have e1407 : ∀ (x0 : M), (d2 x0 x0) = (d5 x0) := fun x0 => ((((congrArg (fun (h : M) => (d2 x0 h)) (e1346 x0).symm) : (d2 x0 x0) = (d2 x0 (d4 (d5 x0)))).trans ((congrArg (fun (h : M) => (d2 h (d4 (d5 x0)))) (e1346 x0).symm) : (d2 x0 (d4 (d5 x0))) = (d2 (d4 (d5 x0)) (d4 (d5 x0))))).trans ((e1367 (d5 x0)) : (d2 (d4 (d5 x0)) (d4 (d5 x0))) = (d5 x0)))
  have e1408 : ∀ (x0 : M), (op (d5 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e1407 x0).symm) : (op (d5 x0) x0) = (op (d2 x0 x0) x0)).trans ((e19 x0 x0) : (op (d2 x0 x0) x0) = x0))
  have e1426 : ∀ (x0 : M), (d2 x0 (d5 (d5 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 x0 h)) (e1393 x0).symm) : (d2 x0 (d5 (d5 x0))) = (d2 x0 (d3 x0 x0))).trans ((e130 x0 x0) : (d2 x0 (d3 x0 x0)) = x0))
  have e1438 : ∀ (x0 : M), (d4 x0) = (d5 x0) := fun x0 => (((((((e1395 x0).symm : (d4 x0) = (d3 x0 (d4 x0))).trans ((congrArg (fun (h : M) => (d3 h (d4 x0))) (e1408 x0).symm) : (d3 x0 (d4 x0)) = (d3 (op (d5 x0) x0) (d4 x0)))).trans ((congrArg (fun (h : M) => (d3 (op (d5 h) x0) (d4 x0))) (e1347 x0).symm) : (d3 (op (d5 x0) x0) (d4 x0)) = (d3 (op (d5 (d5 (d4 x0))) x0) (d4 x0)))).trans ((congrArg (fun (h : M) => (d3 (op (d5 (d5 (d4 x0))) x0) h)) (e1426 (d4 x0)).symm) : (d3 (op (d5 (d5 (d4 x0))) x0) (d4 x0)) = (d3 (op (d5 (d5 (d4 x0))) x0) (d2 (d4 x0) (d5 (d5 (d4 x0))))))).trans ((e726 (d5 (d5 (d4 x0))) x0) : (d3 (op (d5 (d5 (d4 x0))) x0) (d2 (d4 x0) (d5 (d5 (d4 x0))))) = (d5 (d5 (d4 x0))))).trans ((congrArg (fun (h : M) => (d5 h)) (e1347 x0)) : (d5 (d5 (d4 x0))) = (d5 x0)))
  have e1440 : ∀ (x0 : M), (d5 (d5 x0)) = x0 := fun x0 => (((e1438 (d5 x0)).symm : (d5 (d5 x0)) = (d4 (d5 x0))).trans ((e1346 x0) : (d4 (d5 x0)) = x0))
  have e1444 : ∀ (x0 : M), (d5 x0) = x0 := fun x0 => ((((e1407 x0).symm : (d5 x0) = (d2 x0 x0)).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e1440 x0).symm) : (d2 x0 x0) = (d2 x0 (d5 (d5 x0))))).trans ((e1426 x0) : (d2 x0 (d5 (d5 x0))) = x0))
  have e1445 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e1444 x0).symm) : (op x0 x0) = (op (d5 x0) x0)).trans ((e1408 x0) : (op (d5 x0) x0) = x0))
  have e1446 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => ((((((((congrArg (fun (h : M) => (d2 h x1)) (e1444 x0).symm) : (d2 x0 x1) = (d2 (d5 x0) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e1438 x0).symm) : (d2 (d5 x0) x1) = (d2 (d4 x0) x1))).trans ((congrArg (fun (h : M) => (d2 (d4 h) x1)) (e1444 x0).symm) : (d2 (d4 x0) x1) = (d2 (d4 (d5 x0)) x1))).trans ((congrArg (fun (h : M) => (d2 (d4 h) x1)) (e1438 x0).symm) : (d2 (d4 (d5 x0)) x1) = (d2 (d4 (d4 x0)) x1))).trans ((e1307 x1 x0).symm : (d2 (d4 (d4 x0)) x1) = (d1 x1 x1))).trans ((e1370 x1 x1) : (d1 x1 x1) = (d5 x1))).trans ((e1444 x1) : (d5 x1) = x1))
  have e1447 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e1445 x0).symm : x0 = (op x0 x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e1446 x1 x0).symm) : (op x0 x0) = (op (d2 x1 x0) x0))).trans ((e19 x1 x0) : (op (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e1447 ua ua).symm.trans (e1447 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op (op x0 x2) x2)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

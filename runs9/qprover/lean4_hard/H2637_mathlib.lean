import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) x0) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) x0) x1) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c910 c911)) c900) = (op (op c910 (op c910 c911)) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x0 x1)) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x0 x1)) x2) x0) x0) x0) = x2)
    have s2_4 : (op (op c910 (op c910 c911)) c900) = (op (op c910 (op c910 c911)) c901) := (hyp : (op (op c910 (op c910 c911)) c900) = (op (op c910 (op c910 c911)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900).symm : c900 = (op (op (op (op (op c910 (op c910 c911)) c900) c910) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op h c910) c910) c910)) s2_4) : (op (op (op (op (op c910 (op c910 c911)) c900) c910) c910) c910) = (op (op (op (op (op c910 (op c910 c911)) c901) c910) c910) c910))).trans ((s2_3 c910 c911 c901) : (op (op (op (op (op c910 (op c910 c911)) c901) c910) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op x1 x2)) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x1 x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x1 x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 (op x1 x2)) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 (op x1 x2)) x0) x1 x2) x0 (e2 x1 x2 (op (op x1 (op x1 x2)) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x0 x1)) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x0 x1)) x2) x0) x0) x0) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op x0 x1)) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op x0 (op x0 x1)) x2) x0 x1) = x2)
  have e9 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (i1 x3 x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x0 x1)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) h), (e6 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (i1 x3 x0 x1)) x3 (e6 x0 x1 (i1 x3 x0 x1))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x1 x2)) x0) := ⟨fun x0 x1 x2 => (op (op x1 (op x1 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e10 x2 x0 x1).symm : (op (op x0 (op x0 x1)) x2) = (d1 x2 x0 x1))
  have e13 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e10 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op x1 (op x1 x2)) (i1 x0 x1 x2))).trans ((e9 x1 x2 x0) : (op (op x1 (op x1 x2)) (i1 x0 x1 x2)) = x0))
  have e18 : ∀ (x0 x1 x2 : M), (op (op (op (d1 x0 x1 x2) x1) x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) x1)) (e11 x1 x2 x0).symm) : (op (op (op (d1 x0 x1 x2) x1) x1) x1) = (op (op (op (op (op x1 (op x1 x2)) x0) x1) x1) x1)).trans ((e4 x1 x2 x0) : (op (op (op (op (op x1 (op x1 x2)) x0) x1) x1) x1) = x0))
  have e19 : ∀ (x1 x2 x3 : M), (op (op (d1 (op x3 x1) x1 x2) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (d1 h x1 x2) x1) x1), (e18 h x1 x2)⟩) (op (op (d1 (op x3 x1) x1 x2) x1) x1) x3 (e18 (op x3 x1) x1 x2)
  obtain ⟨d2, e20⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x0 x1 x0) x1) x1) := ⟨fun x0 x1 => (op (op (d1 x0 x1 x0) x1) x1), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e20 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (d1 x0 x1 x0) x1) x1) x1)).trans ((e18 x0 x1 x0) : (op (op (op (d1 x0 x1 x0) x1) x1) x1) = x0))
  have e23 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e20 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (d1 (op x0 x1) x1 (op x0 x1)) x1) x1)).trans ((e19 x1 (op x0 x1) x0) : (op (op (d1 (op x0 x1) x1 (op x0 x1)) x1) x1) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (op (op (d1 (op x0 x1) x1 x2) x1) x1) = x0 := fun x0 x1 x2 => ((e19 x1 x2 x0) : (op (op (d1 (op x0 x1) x1 x2) x1) x1) = x0)
  have e25 : ∀ (x1 x2 x3 : M), (op (d1 (op (op x3 x1) x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e18 h x1 x2)⟩) (op (d1 (op (op x3 x1) x1) x1 x2) x1) x3 (e18 (op (op x3 x1) x1) x1 x2)
  obtain ⟨d3, e26⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d3 x0 x1) := fun x0 x1 => ((e26 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d3 x0 x1))
  have e28 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e26 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op (d1 x0 x1 x0) x1) x1) x1)).trans ((e18 x0 x1 x0) : (op (op (op (d1 x0 x1 x0) x1) x1) x1) = x0))
  have e29 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e26 (op (op x0 x1) x1) x1) : (d3 (op (op x0 x1) x1) x1) = (op (d1 (op (op x0 x1) x1) x1 (op (op x0 x1) x1)) x1)).trans ((e25 x1 (op (op x0 x1) x1) x0) : (op (d1 (op (op x0 x1) x1) x1 (op (op x0 x1) x1)) x1) = x0))
  have e31 : ∀ (x1 x2 x3 : M), (d1 (op (op (op x3 x1) x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op (op h x1) x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e18 h x1 x2)⟩) (d1 (op (op (op x3 x1) x1) x1) x1 x2) x3 (e18 (op (op (op x3 x1) x1) x1) x1 x2)
  have e32 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x1) x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e31 x1 x2 x0) : (d1 (op (op (op x0 x1) x1) x1) x1 x2) = x0)
  have e38 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d2 (d1 x2 x0 x1) x2) := fun x0 x1 x2 => (((e23 (op x0 (op x0 x1)) x2).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) x2) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e11 x0 x1 x2)) : (d2 (op (op x0 (op x0 x1)) x2) x2) = (d2 (d1 x2 x0 x1) x2)))
  have e44 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((e23 (op (d3 x0 x1) x1) x1).symm : (op (d3 x0 x1) x1) = (d2 (op (op (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e28 x0 x1)) : (d2 (op (op (d3 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e50 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e22 x0 x1).symm) : (d3 (op x0 x1) x1) = (d3 (op (op (d2 x0 x1) x1) x1) x1)).trans ((e29 (d2 x0 x1) x1) : (d3 (op (op (d2 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e64 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x1 x2) = (d3 x0 x1) := fun x0 x1 x2 => (((e29 (d1 (op x0 x1) x1 x2) x1).symm : (d1 (op x0 x1) x1 x2) = (d3 (op (op (d1 (op x0 x1) x1 x2) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e24 x0 x1 x2)) : (d3 (op (op (d1 (op x0 x1) x1 x2) x1) x1) x1) = (d3 x0 x1)))
  have e83 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e18 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (op (d1 x0 x1 x3) x1) x1) x1) x1 x2)).trans ((e32 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (op (d1 x0 x1 x3) x1) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e84 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e32 (d1 x0 x1 x0) x1 x2).symm : (d1 x0 x1 x0) = (d1 (op (op (op (d1 x0 x1 x0) x1) x1) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op (op h x1) x1) x1 x2)) (e27 x0 x1)) : (d1 (op (op (op (d1 x0 x1 x0) x1) x1) x1) x1 x2) = (d1 (op (op (d3 x0 x1) x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e28 x0 x1)) : (d1 (op (op (d3 x0 x1) x1) x1) x1 x2) = (d1 x0 x1 x2)))
  have e95 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e83 (i1 x0 x1 x2) x1 x2 x3).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d1 (i1 x0 x1 x2) x1 x2)).trans ((e13 x0 x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = x0))
  have e108 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d3 (d2 x0 x1) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e22 x0 x1).symm) : (d1 x0 x1 x2) = (d1 (op (d2 x0 x1) x1) x1 x2)).trans ((e64 (d2 x0 x1) x1 x2) : (d1 (op (d2 x0 x1) x1) x1 x2) = (d3 (d2 x0 x1) x1)))
  have e117 : ∀ (x0 x1 x2 : M), (d3 (d2 (i1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((e108 (i1 x0 x1 x2) x1 x0).symm : (d3 (d2 (i1 x0 x1 x2) x1) x1) = (d1 (i1 x0 x1 x2) x1 x0)).trans ((e95 x0 x1 x2 x0) : (d1 (i1 x0 x1 x2) x1 x0) = x0))
  have e125 : ∀ (x1 x2 x3 : M), (d2 (i1 (d3 x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h x1)) (fun (h : M) => ⟨(d2 (i1 h x1 x2) x1), (e117 h x1 x2)⟩) (d2 (i1 (d3 x3 x1) x1 x2) x1) x3 (e117 (d3 x3 x1) x1 x2)
  obtain ⟨d4, e126⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 (i1 x0 x1 x0) x1) := ⟨fun x0 x1 => (d2 (i1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e128 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e126 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (d2 (i1 x0 x1 x0) x1) x1)).trans ((e117 x0 x1 x0) : (d3 (d2 (i1 x0 x1 x0) x1) x1) = x0))
  have e129 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e126 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (d2 (i1 (d3 x0 x1) x1 (d3 x0 x1)) x1)).trans ((e125 x1 (d3 x0 x1) x0) : (d2 (i1 (d3 x0 x1) x1 (d3 x0 x1)) x1) = x0))
  have e134 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((e44 (d4 x0 x1) x1).symm : (d2 (d4 x0 x1) x1) = (op (d3 (d4 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e128 x0 x1)) : (op (d3 (d4 x0 x1) x1) x1) = (op x0 x1)))
  have e139 : ∀ (x0 x1 : M), (d4 (d2 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e50 x0 x1).symm) : (d4 (d2 x0 x1) x1) = (d4 (d3 (op x0 x1) x1) x1)).trans ((e129 (op x0 x1) x1) : (d4 (d3 (op x0 x1) x1) x1) = (op x0 x1)))
  have e146 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e134 x0 x1).symm) : (op (op x0 x1) x1) = (op (d2 (d4 x0 x1) x1) x1)).trans ((e22 (d4 x0 x1) x1) : (op (d2 (d4 x0 x1) x1) x1) = (d4 x0 x1)))
  have e149 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0 x1) = (d4 x0 (op x0 x1)) := fun x0 x1 => (((e11 x0 x1 (op x0 x1)).symm : (d1 (op x0 x1) x0 x1) = (op (op x0 (op x0 x1)) (op x0 x1))).trans ((e146 x0 (op x0 x1)) : (op (op x0 (op x0 x1)) (op x0 x1)) = (d4 x0 (op x0 x1))))
  have e176 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d2 (d1 x2 x0 x2) x2) := fun x0 x1 x2 => (((e38 x0 x1 x2) : (op x0 (op x0 x1)) = (d2 (d1 x2 x0 x1) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e84 x2 x0 x1).symm) : (d2 (d1 x2 x0 x1) x2) = (d2 (d1 x2 x0 x2) x2)))
  have e177 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 x1)) = (d2 x2 (i1 x2 x0 x3)) := fun x0 x1 x2 x3 => (((e38 x0 x1 (i1 x2 x0 x3)) : (op x0 (op x0 x1)) = (d2 (d1 (i1 x2 x0 x3) x0 x1) (i1 x2 x0 x3))).trans ((congrArg (fun (h : M) => (d2 h (i1 x2 x0 x3))) (e95 x2 x0 x3 x1)) : (d2 (d1 (i1 x2 x0 x3) x0 x1) (i1 x2 x0 x3)) = (d2 x2 (i1 x2 x0 x3))))
  have e331 : ∀ (x0 x1 : M), (d1 x0 (d2 x0 x1) x1) = (d4 (d2 x0 x1) x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 h (d2 x0 x1) x1)) (e22 x0 x1).symm) : (d1 x0 (d2 x0 x1) x1) = (d1 (op (d2 x0 x1) x1) (d2 x0 x1) x1)).trans ((e149 (d2 x0 x1) x1) : (d1 (op (d2 x0 x1) x1) (d2 x0 x1) x1) = (d4 (d2 x0 x1) (op (d2 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d4 (d2 x0 x1) h)) (e22 x0 x1)) : (d4 (d2 x0 x1) (op (d2 x0 x1) x1)) = (d4 (d2 x0 x1) x0)))
  have e670 : ∀ (x0 x1 : M), (op (d2 x0 x0) (op (d2 x0 x0) x1)) = x0 := fun x0 x1 => (((((e176 (d2 x0 x0) x1 x0) : (op (d2 x0 x0) (op (d2 x0 x0) x1)) = (d2 (d1 x0 (d2 x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e331 x0 x0)) : (d2 (d1 x0 (d2 x0 x0) x0) x0) = (d2 (d4 (d2 x0 x0) x0) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e139 x0 x0)) : (d2 (d4 (d2 x0 x0) x0) x0) = (d2 (op x0 x0) x0))).trans ((e23 x0 x0) : (d2 (op x0 x0) x0) = x0))
  have e698 : ∀ (x0 x1 x2 : M), (d2 x0 (i1 x0 (d2 x1 x1) x2)) = x1 := fun x0 x1 x2 => (((e177 (d2 x1 x1) x0 x0 x2).symm : (d2 x0 (i1 x0 (d2 x1 x1) x2)) = (op (d2 x1 x1) (op (d2 x1 x1) x0))).trans ((e670 x1 x0) : (op (d2 x1 x1) (op (d2 x1 x1) x0)) = x1))
  obtain ⟨d5, e711⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (i1 x1 (d2 x0 x0) x0) := ⟨fun x0 x1 => (i1 x1 (d2 x0 x0) x0), fun x0 x1 => rfl⟩
  have e713 : ∀ (x0 x1 : M), (d2 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e711 x1 x0)) : (d2 x0 (d5 x1 x0)) = (d2 x0 (i1 x0 (d2 x1 x1) x1))).trans ((e698 x0 x1 x1) : (d2 x0 (i1 x0 (d2 x1 x1) x1)) = x1))
  have e730 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e713 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d2 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e22 x1 (d5 x0 x1)) : (op (d2 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e783 : ∀ (x0 x1 : M), (op (d2 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x0) h)) (e730 (d2 x0 x0) x1).symm) : (op (d2 x0 x0) x1) = (op (d2 x0 x0) (op (d2 x0 x0) (d5 (d2 x0 x0) x1)))).trans ((e670 x0 (d5 (d2 x0 x0) x1)) : (op (d2 x0 x0) (op (d2 x0 x0) (d5 (d2 x0 x0) x1))) = x0))
  have e807 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e730 (d2 x1 x1) x0).symm : x0 = (op (d2 x1 x1) (d5 (d2 x1 x1) x0))).trans ((e783 x1 (d5 (d2 x1 x1) x0)) : (op (d2 x1 x1) (d5 (d2 x1 x1) x0)) = x1))
  intro ua ub
  exact (e807 ua ua).symm.trans (e807 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) x0) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

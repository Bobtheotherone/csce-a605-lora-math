import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x0 x2)) (op x1 x0)) x1) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x0 x2)) (op x1 x0)) x1) (op x1 x3)) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c900 c911)) (op c910 c900)) = (op (op c910 (op c901 c911)) (op c910 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) (op x0 x3)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) (op x0 x3)) x0) = x1)
    have s2_4 : (op (op c910 (op c900 c911)) (op c910 c900)) = (op (op c910 (op c901 c911)) (op c910 c901)) := (hyp : (op (op c910 (op c900 c911)) (op c910 c900)) = (op (op c910 (op c901 c911)) (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911 c900).symm : c900 = (op (op (op (op (op c910 (op c900 c911)) (op c910 c900)) c910) (op c910 c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op h c910) (op c910 c900)) c910)) s2_4) : (op (op (op (op (op c910 (op c900 c911)) (op c910 c900)) c910) (op c910 c900)) c910) = (op (op (op (op (op c910 (op c901 c911)) (op c910 c901)) c910) (op c910 c900)) c910))).trans ((s2_3 c910 c901 c911 c900) : (op (op (op (op (op c910 (op c901 c911)) (op c910 c901)) c910) (op c910 c900)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op (i1 x3 x1 x2) x2)) (op x1 (i1 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x0 x2)) (op x1 x0))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x0 x2)) (op x1 x0))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 (op x0 x2)) (op x1 x0)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 (op x0 x2)) (op x1 x0)) x1 x2) x0 (e2 x1 x2 (op (op x1 (op x0 x2)) (op x1 x0)))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) (op x0 x3)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) (op x0 x3)) x0) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op x1 x2)) (op x0 x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op x0 (op x1 x2)) (op x0 x1)) x0 x2) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x0 x2)) (op x1 x0)) := ⟨fun x0 x1 x2 => (op (op x1 (op x0 x2)) (op x1 x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x0 x1)) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op x0 (op x1 x2)) (op x0 x1)) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op x1 (op x0 x2)) (op x1 x0)) x1 x2)).trans ((e6 x1 x0 x2) : (i1 (op (op x1 (op x0 x2)) (op x1 x0)) x1 x2) = x0))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op (op (op (d1 x0 x1 x2) x1) (op x1 x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op h x1) (op x1 x3)) x1)) (e9 x1 x0 x2).symm) : (op (op (op (d1 x0 x1 x2) x1) (op x1 x3)) x1) = (op (op (op (op (op x1 (op x0 x2)) (op x1 x0)) x1) (op x1 x3)) x1)).trans ((e4 x1 x0 x2 x3) : (op (op (op (op (op x1 (op x0 x2)) (op x1 x0)) x1) (op x1 x3)) x1) = x0))
  have e18 : ∀ (x1 x2 x3 x4 : M), (op (op (d1 (op x4 x1) x1 x2) x1) (op x1 x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (d1 h x1 x2) x1) (op x1 x3)), (e17 h x1 x2 x3)⟩) (op (op (d1 (op x4 x1) x1 x2) x1) (op x1 x3)) x4 (e17 (op x4 x1) x1 x2 x3)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x0 x1 x0) x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op (d1 x0 x1 x0) x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (d1 x0 x1 x0) x1) (op x1 x0)) x1)).trans ((e17 x0 x1 x0 x0) : (op (op (op (d1 x0 x1 x0) x1) (op x1 x0)) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (d1 (op x0 x1) x1 (op x0 x1)) x1) (op x1 (op x0 x1)))).trans ((e18 x1 (op x0 x1) (op x0 x1) x0) : (op (op (d1 (op x0 x1) x1 (op x0 x1)) x1) (op x1 (op x0 x1))) = x0))
  have e24 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op (op x4 (op x1 x3)) x1) x1 x2) x1) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x1 x3)) x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e17 h x1 x2 x3)⟩) (op (d1 (op (op x4 (op x1 x3)) x1) x1 x2) x1) x4 (e17 (op (op x4 (op x1 x3)) x1) x1 x2 x3)
  obtain ⟨d3, e25⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 x2 : M), (op (op (d3 x0 x1) (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (e25 x0 x1)) : (op (op (d3 x0 x1) (op x1 x2)) x1) = (op (op (op (d1 x0 x1 x0) x1) (op x1 x2)) x1)).trans ((e17 x0 x1 x0 x2) : (op (op (op (d1 x0 x1 x0) x1) (op x1 x2)) x1) = x0))
  have e28 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 (op x1 x2)) x1) x1) = x0 := fun x0 x1 x2 => (((e25 (op (op x0 (op x1 x2)) x1) x1) : (d3 (op (op x0 (op x1 x2)) x1) x1) = (op (d1 (op (op x0 (op x1 x2)) x1) x1 (op (op x0 (op x1 x2)) x1)) x1)).trans ((e24 x1 (op (op x0 (op x1 x2)) x1) x2 x0) : (op (d1 (op (op x0 (op x1 x2)) x1) x1 (op (op x0 (op x1 x2)) x1)) x1) = x0))
  have e30 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op (op x4 x1) (op x1 x3)) x1) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op h x1) (op x1 x3)) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e17 h x1 x2 x3)⟩) (d1 (op (op (op x4 x1) (op x1 x3)) x1) x1 x2) x4 (e17 (op (op (op x4 x1) (op x1 x3)) x1) x1 x2 x3)
  have e31 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 x1) (op x1 x2)) x1) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e30 x1 x3 x2 x0) : (d1 (op (op (op x0 x1) (op x1 x2)) x1) x1 x3) = x0)
  have e56 : ∀ (x0 x1 x2 : M), (op (d3 x0 x1) (op x1 x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((e22 (op (d3 x0 x1) (op x1 x2)) x1).symm : (op (d3 x0 x1) (op x1 x2)) = (d2 (op (op (d3 x0 x1) (op x1 x2)) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e27 x0 x1 x2)) : (d2 (op (op (d3 x0 x1) (op x1 x2)) x1) x1) = (d2 x0 x1)))
  have e58 : ∀ (x1 x2 x3 : M), (op (op (d3 x3 x1) (op x1 x2)) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h x1)) (fun (h : M) => ⟨(op (op h (op x1 x2)) x1), (e28 h x1 x2)⟩) (op (op (d3 x3 x1) (op x1 x2)) x1) x3 (e28 (d3 x3 x1) x1 x2)
  obtain ⟨d4, e59⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e60 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) x1) = (d4 x0 x1) := fun x0 x1 => ((e59 x0 x1).symm : (op (op x0 (op x1 x0)) x1) = (d4 x0 x1))
  have e61 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e59 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op (op x0 (op x1 x0)) x1) x1)).trans ((e28 x0 x1 x0) : (d3 (op (op x0 (op x1 x0)) x1) x1) = x0))
  have e62 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e59 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op (d3 x0 x1) (op x1 (d3 x0 x1))) x1)).trans ((e58 x1 (d3 x0 x1) x0) : (op (op (d3 x0 x1) (op x1 (d3 x0 x1))) x1) = x0))
  have e65 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d3 x0 x1) := fun x0 x1 x2 => (((e28 (op (d1 x0 x1 x2) x1) x1 x0).symm : (op (d1 x0 x1 x2) x1) = (d3 (op (op (op (d1 x0 x1 x2) x1) (op x1 x0)) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e17 x0 x1 x2 x0)) : (d3 (op (op (op (d1 x0 x1 x2) x1) (op x1 x0)) x1) x1) = (d3 x0 x1)))
  have e74 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (d4 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (e61 x0 x1).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (d3 (d4 x0 x1) x1) (op x1 x2)) x1)).trans ((e27 (d4 x0 x1) x1 x2) : (op (op (d3 (d4 x0 x1) x1) (op x1 x2)) x1) = (d4 x0 x1)))
  have e203 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x0 x1 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op (op (op (d1 x0 x1 x3) x1) (op x1 x0)) x1) x1 x2)).trans ((e31 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (op (op (d1 x0 x1 x3) x1) (op x1 x0)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e210 : ∀ (x0 x1 x2 : M), (d1 (d4 (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e60 (op x0 x1) x1).symm) : (d1 (d4 (op x0 x1) x1) x1 x2) = (d1 (op (op (op x0 x1) (op x1 (op x0 x1))) x1) x1 x2)).trans ((e31 x0 x1 (op x0 x1) x2) : (d1 (op (op (op x0 x1) (op x1 (op x0 x1))) x1) x1 x2) = x0))
  have e221 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e203 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e251 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d4 (op x0 x1) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e210 x0 x1 x0).symm) : (i1 x0 x1 x2) = (i1 (d1 (d4 (op x0 x1) x1) x1 x0) x1 x2)).trans ((e221 (d4 (op x0 x1) x1) x1 x0 x2) : (i1 (d1 (d4 (op x0 x1) x1) x1 x0) x1 x2) = (d4 (op x0 x1) x1)))
  have e267 : ∀ (x0 x1 x2 : M), (d2 (d2 x0 x1) (op x1 x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x1 x2))) (e56 x0 x1 x2).symm) : (d2 (d2 x0 x1) (op x1 x2)) = (d2 (op (d3 x0 x1) (op x1 x2)) (op x1 x2))).trans ((e22 (d3 x0 x1) (op x1 x2)) : (d2 (op (d3 x0 x1) (op x1 x2)) (op x1 x2)) = (d3 x0 x1)))
  have e285 : ∀ (x0 x1 x2 : M), (d4 (op x0 (op x1 x2)) x0) = (d3 x1 x0) := fun x0 x1 x2 => ((((e74 (op x0 (op x1 x2)) x0 x1).symm : (d4 (op x0 (op x1 x2)) x0) = (op (op (op x0 (op x1 x2)) (op x0 x1)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e9 x0 x1 x2)) : (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) = (op (d1 x1 x0 x2) x0))).trans ((e65 x1 x0 x2) : (op (d1 x1 x0 x2) x0) = (d3 x1 x0)))
  have e454 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 x1) x2) = (d4 (op x2 x0) x2) := fun x0 x1 x2 => (((e285 x2 (d2 x0 x1) x1).symm : (d3 (d2 x0 x1) x2) = (d4 (op x2 (op (d2 x0 x1) x1)) x2)).trans ((congrArg (fun (h : M) => (d4 (op x2 h) x2)) (e21 x0 x1)) : (d4 (op x2 (op (d2 x0 x1) x1)) x2) = (d4 (op x2 x0) x2)))
  have e555 : ∀ (x0 x1 x2 : M), (i1 x0 x0 x1) = (d3 (d2 x0 x2) x0) := fun x0 x1 x2 => (((e251 x0 x0 x1) : (i1 x0 x0 x1) = (d4 (op x0 x0) x0)).trans ((e454 x0 x2 x0).symm : (d4 (op x0 x0) x0) = (d3 (d2 x0 x2) x0)))
  have e571 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d4 (i1 x0 x0 x2) x0) := fun x0 x1 x2 => (((e62 (d2 x0 x1) x0).symm : (d2 x0 x1) = (d4 (d3 (d2 x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e555 x0 x2 x1).symm) : (d4 (d3 (d2 x0 x1) x0) x0) = (d4 (i1 x0 x0 x2) x0)))
  have e601 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => ((((e62 (d2 x0 x1) x0).symm : (d2 x0 x1) = (d4 (d3 (d2 x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e555 x0 x0 x1).symm) : (d4 (d3 (d2 x0 x1) x0) x0) = (d4 (i1 x0 x0 x0) x0))).trans ((e571 x0 x2 x0).symm : (d4 (i1 x0 x0 x0) x0) = (d2 x0 x2)))
  have e603 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e601 x0 x2 x1).symm) : (op (d2 x0 x1) x2) = (op (d2 x0 x2) x2)).trans ((e21 x0 x2) : (op (d2 x0 x2) x2) = x0))
  have e624 : ∀ (x0 x1 x2 : M), (op (d3 x0 x1) x2) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e267 x0 x1 x0).symm) : (op (d3 x0 x1) x2) = (op (d2 (d2 x0 x1) (op x1 x0)) x2)).trans ((e603 (d2 x0 x1) (op x1 x0) x2) : (op (d2 (d2 x0 x1) (op x1 x0)) x2) = (d2 x0 x1)))
  have e762 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (d3 x1 x2) x3) = x1 := fun x0 x1 x2 x3 => (((((e9 (d3 x1 x2) x0 x3).symm : (d1 x0 (d3 x1 x2) x3) = (op (op (d3 x1 x2) (op x0 x3)) (op (d3 x1 x2) x0))).trans ((congrArg (fun (h : M) => (op h (op (d3 x1 x2) x0))) (e624 x1 x2 (op x0 x3))) : (op (op (d3 x1 x2) (op x0 x3)) (op (d3 x1 x2) x0)) = (op (d2 x1 x2) (op (d3 x1 x2) x0)))).trans ((congrArg (fun (h : M) => (op (d2 x1 x2) h)) (e624 x1 x2 x0)) : (op (d2 x1 x2) (op (d3 x1 x2) x0)) = (op (d2 x1 x2) (d2 x1 x2)))).trans ((e603 x1 x2 (d2 x1 x2)) : (op (d2 x1 x2) (d2 x1 x2)) = x1))
  have e774 : ∀ (x0 x1 x2 x3 : M), (i1 x0 (d3 x0 x1) x2) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h (d3 x0 x1) x2)) (e762 x3 x0 x1 x0).symm) : (i1 x0 (d3 x0 x1) x2) = (i1 (d1 x3 (d3 x0 x1) x0) (d3 x0 x1) x2)).trans ((e221 x3 (d3 x0 x1) x0 x2) : (i1 (d1 x3 (d3 x0 x1) x0) (d3 x0 x1) x2) = x3))
  intro ua ub
  exact (e774 ua ua ua ua).symm.trans (e774 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x0 x2)) (op x1 x0)) x1) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

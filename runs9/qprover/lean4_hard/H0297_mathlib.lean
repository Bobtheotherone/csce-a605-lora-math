import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x0)) x0) (op x0 x1)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x0)) x0) (op x0 x1)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 (op c911 c900)) c900) (op c900 c910)) = (op (op (op c910 (op c911 c901)) c901) (op c901 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x2)) x2) (op x2 x0)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x2)) x2) (op x2 x0)) x0) x0) = x2)
    have s2_4 : (op (op (op c910 (op c911 c900)) c900) (op c900 c910)) = (op (op (op c910 (op c911 c901)) c901) (op c901 c910)) := (hyp : (op (op (op c910 (op c911 c900)) c900) (op c900 c910)) = (op (op (op c910 (op c911 c901)) c901) (op c901 c910)))
    have s2_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op x2 x0)) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 h) x2) (op x2 x0)) x0) x0)) (s2_3 x2 x0 x1).symm) : (op (op (op (op (op x0 x1) x2) (op x2 x0)) x0) x0) = (op (op (op (op (op x0 (op (op (op (op (op x2 (op x0 x1)) x1) (op x1 x2)) x2) x2)) x2) (op x2 x0)) x0) x0)).trans ((s2_3 x0 (op (op (op (op x2 (op x0 x1)) x1) (op x1 x2)) x2) x2) : (op (op (op (op (op x0 (op (op (op (op (op x2 (op x0 x1)) x1) (op x1 x2)) x2) x2)) x2) (op x2 x0)) x0) x0) = x2))
    have s2_8 : c900 = c901 := ((((s2_5 c910 (op c911 c900) c900).symm : c900 = (op (op (op (op (op c910 (op c911 c900)) c900) (op c900 c910)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s2_4) : (op (op (op (op (op c910 (op c911 c900)) c900) (op c900 c910)) c910) c910) = (op (op (op (op (op c910 (op c911 c901)) c901) (op c901 c910)) c910) c910))).trans ((s2_5 c910 (op c911 c901) c901) : (op (op (op (op (op c910 (op c911 c901)) c901) (op c901 c910)) c910) c910) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 (op x2 (i1 x3 x1 x2))) (i1 x3 x1 x2)) (op (i1 x3 x1 x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 (op x2 x0)) x0) (op x0 x1))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 (op x2 x0)) x0) (op x0 x1))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 (op x2 x0)) x0) (op x0 x1)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 (op x2 x0)) x0) (op x0 x1)) x1 x2) x0 (e2 x1 x2 (op (op (op x1 (op x2 x0)) x0) (op x0 x1)))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x2)) x2) (op x2 x0)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x2)) x2) (op x2 x0)) x0) x0) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 (op x1 x2)) x2) (op x2 x0)) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op (op x0 (op x1 x2)) x2) (op x2 x0)) x0 x1) = x2)
  have e7 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x1 (i1 x3 x0 x1))) (i1 x3 x0 x1)) (op (i1 x3 x0 x1) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 (op x1 h)) h) (op h x0)), (e6 x0 x1 h)⟩) (op (op (op x0 (op x1 (i1 x3 x0 x1))) (i1 x3 x0 x1)) (op (i1 x3 x0 x1) x0)) x3 (e6 x0 x1 (i1 x3 x0 x1))
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 (op x2 x0)) x0) (op x0 x1)) := ⟨fun x0 x1 x2 => (op (op (op x1 (op x2 x0)) x0) (op x0 x1)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x2) (op x2 x0)) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e8 x2 x0 x1).symm : (op (op (op x0 (op x1 x2)) x2) (op x2 x0)) = (d1 x2 x0 x1))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op x1 (op x2 (i1 x0 x1 x2))) (i1 x0 x1 x2)) (op (i1 x0 x1 x2) x1))).trans ((e7 x1 x2 x0) : (op (op (op x1 (op x2 (i1 x0 x1 x2))) (i1 x0 x1 x2)) (op (i1 x0 x1 x2) x1)) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e9 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (op (op (op x1 (op x2 x0)) x0) (op x0 x1)) x1) x1)).trans ((e4 x1 x2 x0) : (op (op (op (op (op x1 (op x2 x0)) x0) (op x0 x1)) x1) x1) = x0))
  have e18 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e17 h x1 x2)⟩) (op (d1 (op x3 x1) x1 x2) x1) x3 (e17 (op x3 x1) x1 x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d2 x0 x1) := fun x0 x1 => ((e19 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d2 x0 x1))
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) x1) x1)).trans ((e17 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) x1)).trans ((e18 x1 (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) x1) = x0))
  have e23 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x1 x2) x1) = x0 := fun x0 x1 x2 => ((e18 x1 x2 x0) : (op (d1 (op x0 x1) x1 x2) x1) = x0)
  have e24 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e17 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e17 (op (op x3 x1) x1) x1 x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e24 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e26 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op (op x0 x1) x1) := fun x0 x1 x2 => (((e17 (i1 x0 x1 x2) x1 x2).symm : (i1 x0 x1 x2) = (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e11 x0 x1 x2)) : (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) x1) = (op (op x0 x1) x1)))
  have e32 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op x2 x0)) = (d1 x2 x0 (d2 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x2) (op x2 x0))) (e21 x1 x2).symm) : (op (op (op x0 x1) x2) (op x2 x0)) = (op (op (op x0 (op (d2 x1 x2) x2)) x2) (op x2 x0))).trans ((e9 x0 (d2 x1 x2) x2) : (op (op (op x0 (op (d2 x1 x2) x2)) x2) (op x2 x0)) = (d1 x2 x0 (d2 x1 x2))))
  have e36 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d2 x0 x1) := fun x0 x1 x2 => (((e22 (op (d1 x0 x1 x2) x1) x1).symm : (op (d1 x0 x1 x2) x1) = (d2 (op (op (d1 x0 x1 x2) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e17 x0 x1 x2)) : (d2 (op (op (d1 x0 x1 x2) x1) x1) x1) = (d2 x0 x1)))
  have e40 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d2 (d2 x0 x1) x1) := fun x0 x1 => (((e22 (d1 x0 x1 x0) x1).symm : (d1 x0 x1 x0) = (d2 (op (d1 x0 x1 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e20 x0 x1)) : (d2 (op (d1 x0 x1 x0) x1) x1) = (d2 (d2 x0 x1) x1)))
  have e47 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x1 x2) = (d2 x0 x1) := fun x0 x1 x2 => (((e22 (d1 (op x0 x1) x1 x2) x1).symm : (d1 (op x0 x1) x1 x2) = (d2 (op (d1 (op x0 x1) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e23 x0 x1 x2)) : (d2 (op (d1 (op x0 x1) x1 x2) x1) x1) = (d2 x0 x1)))
  have e51 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e25 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e52 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e25 (d1 x0 x1 x0) x1 x2).symm : (d1 x0 x1 x0) = (d1 (op (op (d1 x0 x1 x0) x1) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h x1) x1 x2)) (e20 x0 x1)) : (d1 (op (op (d1 x0 x1 x0) x1) x1) x1 x2) = (d1 (op (d2 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e21 x0 x1)) : (d1 (op (d2 x0 x1) x1) x1 x2) = (d1 x0 x1 x2)))
  have e55 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e51 (i1 x0 x1 x2) x1 x2 x3).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d1 (i1 x0 x1 x2) x1 x2)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = x0))
  have e195 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op x2 x0)) = (d1 x2 x0 x2) := fun x0 x1 x2 => (((e32 x0 x1 x2) : (op (op (op x0 x1) x2) (op x2 x0)) = (d1 x2 x0 (d2 x1 x2))).trans ((e52 x2 x0 (d2 x1 x2)).symm : (d1 x2 x0 (d2 x1 x2)) = (d1 x2 x0 x2)))
  have e198 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d2 (d1 x2 x0 x2) (op x2 x0)) := fun x0 x1 x2 => (((e22 (op (op x0 x1) x2) (op x2 x0)).symm : (op (op x0 x1) x2) = (d2 (op (op (op x0 x1) x2) (op x2 x0)) (op x2 x0))).trans ((congrArg (fun (h : M) => (d2 h (op x2 x0))) (e195 x0 x1 x2)) : (d2 (op (op (op x0 x1) x2) (op x2 x0)) (op x2 x0)) = (d2 (d1 x2 x0 x2) (op x2 x0))))
  have e199 : ∀ (x0 x1 x2 : M), (op (i1 x0 x1 x2) (op x1 x0)) = (d1 x1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x0))) (e26 x0 x1 x2)) : (op (i1 x0 x1 x2) (op x1 x0)) = (op (op (op x0 x1) x1) (op x1 x0))).trans ((e195 x0 x1 x1) : (op (op (op x0 x1) x1) (op x1 x0)) = (d1 x1 x0 x1)))
  have e226 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d2 (d1 x1 x0 x1) (op x1 x0)) := fun x0 x1 x2 => (((e22 (i1 x0 x1 x2) (op x1 x0)).symm : (i1 x0 x1 x2) = (d2 (op (i1 x0 x1 x2) (op x1 x0)) (op x1 x0))).trans ((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e199 x0 x1 x2)) : (d2 (op (i1 x0 x1 x2) (op x1 x0)) (op x1 x0)) = (d2 (d1 x1 x0 x1) (op x1 x0))))
  have e248 : ∀ (x0 x1 x2 : M), (d1 (d2 (d1 x0 x1 x0) (op x0 x1)) x0 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e226 x1 x0 x0).symm) : (d1 (d2 (d1 x0 x1 x0) (op x0 x1)) x0 x2) = (d1 (i1 x1 x0 x0) x0 x2)).trans ((e55 x1 x0 x0 x2) : (d1 (i1 x1 x0 x0) x0 x2) = x1))
  have e299 : ∀ (x0 x2 x3 : M), (d2 (d1 x0 (d1 x3 x0 x2) x0) (op x0 (d1 x3 x0 x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h x0 x2)) (fun (h : M) => ⟨(d2 (d1 x0 h x0) (op x0 h)), (e248 x0 h x2)⟩) (d2 (d1 x0 (d1 x3 x0 x2) x0) (op x0 (d1 x3 x0 x2))) x3 (e248 x0 (d1 x3 x0 x2) x2)
  obtain ⟨d3, e300⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 (d1 x1 x0 x1) (op x1 x0)) := ⟨fun x0 x1 => (d2 (d1 x1 x0 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e301 : ∀ (x0 x1 : M), (d2 (d1 x0 x1 x0) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e300 x1 x0).symm : (d2 (d1 x0 x1 x0) (op x0 x1)) = (d3 x1 x0))
  have e302 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e300 x0 x1)) : (d1 (d3 x0 x1) x1 x2) = (d1 (d2 (d1 x1 x0 x1) (op x1 x0)) x1 x2)).trans ((e248 x1 x0 x2) : (d1 (d2 (d1 x1 x0 x1) (op x1 x0)) x1 x2) = x0))
  have e303 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2) x1) = x0 := fun x0 x1 x2 => (((e300 (d1 x0 x1 x2) x1) : (d3 (d1 x0 x1 x2) x1) = (d2 (d1 x1 (d1 x0 x1 x2) x1) (op x1 (d1 x0 x1 x2)))).trans ((e299 x1 x2 x0) : (d2 (d1 x1 (d1 x0 x1 x2) x1) (op x1 (d1 x0 x1 x2))) = x0))
  have e328 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((e36 (d3 x0 x1) x1 x0).symm : (d2 (d3 x0 x1) x1) = (op (d1 (d3 x0 x1) x1 x0) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e302 x0 x1 x0)) : (op (d1 (d3 x0 x1) x1 x0) x1) = (op x0 x1)))
  have e335 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e47 x0 x1 x0).symm) : (d3 (d2 x0 x1) x1) = (d3 (d1 (op x0 x1) x1 x0) x1)).trans ((e303 (op x0 x1) x1 x0) : (d3 (d1 (op x0 x1) x1 x0) x1) = (op x0 x1)))
  have e340 : ∀ (x0 x1 : M), (op (d3 x0 x1) (op x1 x0)) = (d1 x1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x0))) (e301 x1 x0).symm) : (op (d3 x0 x1) (op x1 x0)) = (op (d2 (d1 x1 x0 x1) (op x1 x0)) (op x1 x0))).trans ((e21 (d1 x1 x0 x1) (op x1 x0)) : (op (d2 (d1 x1 x0 x1) (op x1 x0)) (op x1 x0)) = (d1 x1 x0 x1)))
  have e341 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x0 x1))) (e51 x0 x1 x0 x2).symm) : (d2 (d1 x0 x1 x2) (op x0 x1)) = (d2 (d1 x0 x1 x0) (op x0 x1))).trans ((e301 x0 x1) : (d2 (d1 x0 x1 x0) (op x0 x1)) = (d3 x1 x0)))
  have e378 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d3 (op x0 x1) x1) := fun x0 x1 => (((e335 (d3 x0 x1) x1).symm : (op (d3 x0 x1) x1) = (d3 (d2 (d3 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e328 x0 x1)) : (d3 (d2 (d3 x0 x1) x1) x1) = (d3 (op x0 x1) x1)))
  have e393 : ∀ (x0 x1 : M), (op (d3 x0 (d3 x1 x0)) (d3 (op x1 x0) x0)) = x1 := fun x0 x1 => ((((((congrArg (fun (h : M) => (op (d3 x0 (d3 x1 x0)) h)) (e378 x1 x0).symm) : (op (d3 x0 (d3 x1 x0)) (d3 (op x1 x0) x0)) = (op (d3 x0 (d3 x1 x0)) (op (d3 x1 x0) x0))).trans ((e340 x0 (d3 x1 x0)) : (op (d3 x0 (d3 x1 x0)) (op (d3 x1 x0) x0)) = (d1 (d3 x1 x0) x0 (d3 x1 x0)))).trans ((e40 (d3 x1 x0) x0) : (d1 (d3 x1 x0) x0 (d3 x1 x0)) = (d2 (d2 (d3 x1 x0) x0) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e328 x1 x0)) : (d2 (d2 (d3 x1 x0) x0) x0) = (d2 (op x1 x0) x0))).trans ((e22 x1 x0) : (d2 (op x1 x0) x0) = x1))
  have e469 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d3 x0 x2) := fun x0 x1 x2 => (((e198 x0 x1 x2) : (op (op x0 x1) x2) = (d2 (d1 x2 x0 x2) (op x2 x0))).trans ((e341 x2 x0 x2) : (d2 (d1 x2 x0 x2) (op x2 x0)) = (d3 x0 x2)))
  have e471 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e328 x0 x1).symm : (op x0 x1) = (d2 (d3 x0 x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e469 x0 x2 x1).symm) : (d2 (d3 x0 x1) x1) = (d2 (op (op x0 x2) x1) x1))).trans ((e22 (op x0 x2) x1) : (d2 (op (op x0 x2) x1) x1) = (op x0 x2)))
  have e496 : ∀ (x0 x1 x2 : M), (op (d3 x0 (d3 x1 x0)) x2) = x1 := fun x0 x1 x2 => (((e471 (d3 x0 (d3 x1 x0)) (d3 (op x1 x0) x0) x2).symm : (op (d3 x0 (d3 x1 x0)) x2) = (op (d3 x0 (d3 x1 x0)) (d3 (op x1 x0) x0))).trans ((e393 x0 x1) : (op (d3 x0 (d3 x1 x0)) (d3 (op x1 x0) x0)) = x1))
  have e498 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x0 x2) := fun x0 x1 x2 => ((((e469 x0 x0 x1).symm : (d3 x0 x1) = (op (op x0 x0) x1)).trans ((e471 (op x0 x0) x1 x2) : (op (op x0 x0) x1) = (op (op x0 x0) x2))).trans ((e469 x0 x0 x2) : (op (op x0 x0) x2) = (d3 x0 x2)))
  have e609 : ∀ (x0 x1 x2 x3 : M), (op (d3 x0 x1) x2) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h x2)) (e498 x0 (d3 x3 x0) x1).symm) : (op (d3 x0 x1) x2) = (op (d3 x0 (d3 x3 x0)) x2)).trans ((e496 x0 x3 x2) : (op (d3 x0 (d3 x3 x0)) x2) = x3))
  intro ua ub
  exact (e609 ua ua ua ua).symm.trans (e609 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x0)) x0) (op x0 x1)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

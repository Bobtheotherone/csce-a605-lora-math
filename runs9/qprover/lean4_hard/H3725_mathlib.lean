import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x0 x2)) x0) (op x1 x3)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x0 x2)) x0) (op x1 x3)) (op x1 x1)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c900 c911)) c900) = (op (op c910 (op c901 c911)) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) x1) (op x0 x3)) (op x0 x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op x0 (op x1 x2)) x1) (op x0 x3)) (op x0 x0)) = x1)
    have s2_4 : (op (op c910 (op c900 c911)) c900) = (op (op c910 (op c901 c911)) c901) := (hyp : (op (op c910 (op c900 c911)) c900) = (op (op c910 (op c901 c911)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911 c900).symm : c900 = (op (op (op (op c910 (op c900 c911)) c900) (op c910 c900)) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op h (op c910 c900)) (op c910 c910))) s2_4) : (op (op (op (op c910 (op c900 c911)) c900) (op c910 c900)) (op c910 c910)) = (op (op (op (op c910 (op c901 c911)) c901) (op c910 c900)) (op c910 c910)))).trans ((s2_3 c910 c901 c911 c900) : (op (op (op (op c910 (op c901 c911)) c901) (op c910 c900)) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op (i1 x3 x1 x2) x2)) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x0 x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x0 x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 (op x0 x2)) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 (op x0 x2)) x0) x1 x2) x0 (e2 x1 x2 (op (op x1 (op x0 x2)) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) x1) (op x0 x3)) (op x0 x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op x0 (op x1 x2)) x1) (op x0 x3)) (op x0 x0)) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op x1 x2)) x1) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op x0 (op x1 x2)) x1) x0 x2) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x0 x2)) x0) := ⟨fun x0 x1 x2 => (op (op x1 (op x0 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op x0 (op x1 x2)) x1) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op x1 (op x0 x2)) x0) x1 x2)).trans ((e6 x1 x0 x2) : (i1 (op (op x1 (op x0 x2)) x0) x1 x2) = x0))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 x1 x2) (op x1 x3)) (op x1 x1)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 x3)) (op x1 x1))) (e9 x1 x0 x2).symm) : (op (op (d1 x0 x1 x2) (op x1 x3)) (op x1 x1)) = (op (op (op (op x1 (op x0 x2)) x0) (op x1 x3)) (op x1 x1))).trans ((e4 x1 x0 x2 x3) : (op (op (op (op x1 (op x0 x2)) x0) (op x1 x3)) (op x1 x1)) = x0))
  have e17 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op x4 (op x1 x1)) x1 x2) (op x1 x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (d1 h x1 x2) (op x1 x3)), (e16 h x1 x2 x3)⟩) (op (d1 (op x4 (op x1 x1)) x1 x2) (op x1 x3)) x4 (e16 (op x4 (op x1 x1)) x1 x2 x3)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) (op x1 x0)) = (d2 x0 x1) := fun x0 x1 => ((e18 x0 x1).symm : (op (d1 x0 x1 x0) (op x1 x0)) = (d2 x0 x1))
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e18 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (d1 x0 x1 x0) (op x1 x0)) (op x1 x1))).trans ((e16 x0 x1 x0 x0) : (op (op (d1 x0 x1 x0) (op x1 x0)) (op x1 x1)) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e18 (op x0 (op x1 x1)) x1) : (d2 (op x0 (op x1 x1)) x1) = (op (d1 (op x0 (op x1 x1)) x1 (op x0 (op x1 x1))) (op x1 (op x0 (op x1 x1))))).trans ((e17 x1 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x0) : (op (d1 (op x0 (op x1 x1)) x1 (op x0 (op x1 x1))) (op x1 (op x0 (op x1 x1)))) = x0))
  have e22 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 (op x1 x1)) x1 x2) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => ((e17 x1 x2 x3 x0) : (op (d1 (op x0 (op x1 x1)) x1 x2) (op x1 x3)) = x0)
  have e23 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op x4 (op x1 x3)) (op x1 x1)) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x1 x3)) (op x1 x1))) (fun (h : M) => ⟨(d1 h x1 x2), (e16 h x1 x2 x3)⟩) (d1 (op (op x4 (op x1 x3)) (op x1 x1)) x1 x2) x4 (e16 (op (op x4 (op x1 x3)) (op x1 x1)) x1 x2 x3)
  have e24 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 (op x1 x2)) (op x1 x1)) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e23 x1 x3 x2 x0) : (d1 (op (op x0 (op x1 x2)) (op x1 x1)) x1 x3) = x0)
  have e31 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0) x0) = (op x1 x0) := fun x0 x1 => (((e9 (d2 x1 x0) x0 x0).symm : (d1 x0 (d2 x1 x0) x0) = (op (op (d2 x1 x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e20 x1 x0)) : (op (op (d2 x1 x0) (op x0 x0)) x0) = (op x1 x0)))
  have e62 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x0 x1 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) (op x1 x0)) (op x1 x1)) x1 x2)).trans ((e24 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (op (d1 x0 x1 x3) (op x1 x0)) (op x1 x1)) x1 x2) = (d1 x0 x1 x3)))
  have e66 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e24 (d1 x0 x1 x0) x1 x0 x2).symm : (d1 x0 x1 x0) = (d1 (op (op (d1 x0 x1 x0) (op x1 x0)) (op x1 x1)) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h (op x1 x1)) x1 x2)) (e19 x0 x1)) : (d1 (op (op (d1 x0 x1 x0) (op x1 x0)) (op x1 x1)) x1 x2) = (d1 (op (d2 x0 x1) (op x1 x1)) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e20 x0 x1)) : (d1 (op (d2 x0 x1) (op x1 x1)) x1 x2) = (d1 x0 x1 x2)))
  have e71 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e24 x0 x1 x3 x0).symm) : (op x0 (op x1 x2)) = (op (d1 (op (op x0 (op x1 x3)) (op x1 x1)) x1 x0) (op x1 x2))).trans ((e22 (op x0 (op x1 x3)) x1 x0 x2) : (op (d1 (op (op x0 (op x1 x3)) (op x1 x1)) x1 x0) (op x1 x2)) = (op x0 (op x1 x3))))
  have e72 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e62 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e83 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 x1 x0) x2) = (op x1 x0) := fun x0 x1 x2 => (((e62 x0 (d2 x1 x0) x0 x2).symm : (d1 x0 (d2 x1 x0) x2) = (d1 x0 (d2 x1 x0) x0)).trans ((e31 x0 x1) : (d1 x0 (d2 x1 x0) x0) = (op x1 x0)))
  have e84 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) (d2 x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d2 x0 x1) x2)) (e31 x1 x0).symm) : (i1 (op x0 x1) (d2 x0 x1) x2) = (i1 (d1 x1 (d2 x0 x1) x1) (d2 x0 x1) x2)).trans ((e72 x1 (d2 x0 x1) x1 x2) : (i1 (d1 x1 (d2 x0 x1) x1) (d2 x0 x1) x2) = x1))
  have e99 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((e71 (d2 x0 x1) x1 x1 x2).symm : (op (d2 x0 x1) (op x1 x2)) = (op (d2 x0 x1) (op x1 x1))).trans ((e20 x0 x1) : (op (d2 x0 x1) (op x1 x1)) = x0))
  have e102 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1)) (e71 x0 x1 x1 x2).symm) : (d2 (op x0 (op x1 x2)) x1) = (d2 (op x0 (op x1 x1)) x1)).trans ((e21 x0 x1) : (d2 (op x0 (op x1 x1)) x1) = x0))
  have e124 : ∀ (x0 x1 x2 : M), (op (d2 x0 (d2 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 x0 (d2 x1 x2)) h)) (e99 x1 x2 x0).symm) : (op (d2 x0 (d2 x1 x2)) x1) = (op (d2 x0 (d2 x1 x2)) (op (d2 x1 x2) (op x2 x0)))).trans ((e99 x0 (d2 x1 x2) (op x2 x0)) : (op (d2 x0 (d2 x1 x2)) (op (d2 x1 x2) (op x2 x0))) = x0))
  have e129 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d2 (d2 x0 x1) x1) := fun x0 x1 => (((e102 (d1 x0 x1 x0) x1 x0).symm : (d1 x0 x1 x0) = (d2 (op (d1 x0 x1 x0) (op x1 x0)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e19 x0 x1)) : (d2 (op (d1 x0 x1 x0) (op x1 x0)) x1) = (d2 (d2 x0 x1) x1)))
  have e157 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d2 (d2 x0 x1) x1) := fun x0 x1 x2 => (((e62 x0 x1 x0 x2).symm : (d1 x0 x1 x2) = (d1 x0 x1 x0)).trans ((e129 x0 x1) : (d1 x0 x1 x0) = (d2 (d2 x0 x1) x1)))
  have e158 : ∀ (x0 x1 x2 : M), (i1 (d2 (d2 x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e129 x0 x1).symm) : (i1 (d2 (d2 x0 x1) x1) x1 x2) = (i1 (d1 x0 x1 x0) x1 x2)).trans ((e72 x0 x1 x0 x2) : (i1 (d1 x0 x1 x0) x1 x2) = x0))
  have e178 : ∀ (x1 x2 x3 : M), (d2 (i1 (d2 x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 (d2 h x1) x1 x2)) (fun (h : M) => ⟨(d2 h x1), (e158 h x1 x2)⟩) (d2 (i1 (d2 x3 x1) x1 x2) x1) x3 (e158 (i1 (d2 x3 x1) x1 x2) x1 x2)
  have e179 : ∀ (x0 x1 x2 : M), (d2 (i1 (d2 x0 x1) x1 x2) x1) = x0 := fun x0 x1 x2 => ((e178 x1 x2 x0) : (d2 (i1 (d2 x0 x1) x1 x2) x1) = x0)
  obtain ⟨d3, e186⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i1 (d2 x0 x1) x1 x0) := ⟨fun x0 x1 => (i1 (d2 x0 x1) x1 x0), fun x0 x1 => rfl⟩
  have e188 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e186 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (i1 (d2 x0 x1) x1 x0) x1)).trans ((e179 x0 x1 x0) : (d2 (i1 (d2 x0 x1) x1 x0) x1) = x0))
  have e199 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (d3 x1 x0) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 h x2)) (e188 x1 x0).symm) : (d1 x0 x1 x2) = (d1 x0 (d2 (d3 x1 x0) x0) x2)).trans ((e83 x0 (d3 x1 x0) x2) : (d1 x0 (d2 (d3 x1 x0) x0) x2) = (op (d3 x1 x0) x0)))
  have e201 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e188 x0 x1).symm) : (op x0 (op x1 x2)) = (op (d2 (d3 x0 x1) x1) (op x1 x2))).trans ((e99 (d3 x0 x1) x1 x2) : (op (d2 (d3 x0 x1) x1) (op x1 x2)) = (d3 x0 x1)))
  have e202 : ∀ (x0 x1 x2 : M), (d3 x0 (d2 x1 x2)) = (op x0 x1) := fun x0 x1 x2 => (((e124 (d3 x0 (d2 x1 x2)) x1 x2).symm : (d3 x0 (d2 x1 x2)) = (op (d2 (d3 x0 (d2 x1 x2)) (d2 x1 x2)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e188 x0 (d2 x1 x2))) : (op (d2 (d3 x0 (d2 x1 x2)) (d2 x1 x2)) x1) = (op x0 x1)))
  have e205 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1) x1 x2) = (d2 x0 x1) := fun x0 x1 x2 => (((e157 (d3 x0 x1) x1 x2) : (d1 (d3 x0 x1) x1 x2) = (d2 (d2 (d3 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e188 x0 x1)) : (d2 (d2 (d3 x0 x1) x1) x1) = (d2 x0 x1)))
  have e206 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1) x1 x2) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (d2 h x1) x1 x2)) (e188 x0 x1).symm) : (i1 (d2 x0 x1) x1 x2) = (i1 (d2 (d2 (d3 x0 x1) x1) x1) x1 x2)).trans ((e158 (d3 x0 x1) x1 x2) : (i1 (d2 (d2 (d3 x0 x1) x1) x1) x1 x2) = (d3 x0 x1)))
  have e220 : ∀ (x0 x1 x2 : M), (op x0 (d3 x1 x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e201 x1 x2 x0).symm) : (op x0 (d3 x1 x2)) = (op x0 (op x1 (op x2 x0)))).trans ((e201 x0 x1 (op x2 x0)) : (op x0 (op x1 (op x2 x0))) = (d3 x0 x1)))
  have e251 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d1 x1 x0 x1) := fun x0 x1 => (((e199 x1 x0 x0).symm : (op (d3 x0 x1) x1) = (d1 x1 x0 x0)).trans ((e66 x1 x0 x0).symm : (d1 x1 x0 x0) = (d1 x1 x0 x1)))
  have e265 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d3 (d3 x0 x1) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e188 x0 x1).symm) : (i1 x0 x1 x2) = (i1 (d2 (d3 x0 x1) x1) x1 x2)).trans ((e206 (d3 x0 x1) x1 x2) : (i1 (d2 (d3 x0 x1) x1) x1 x2) = (d3 (d3 x0 x1) x1)))
  have e281 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = x1 := fun x0 x1 => (((((e202 (op (op x0 x1) x0) x0 x1).symm : (op (op (op x0 x1) x0) x0) = (d3 (op (op x0 x1) x0) (d2 x0 x1))).trans ((congrArg (fun (h : M) => (d3 h (d2 x0 x1))) (e202 (op x0 x1) x0 x1).symm) : (d3 (op (op x0 x1) x0) (d2 x0 x1)) = (d3 (d3 (op x0 x1) (d2 x0 x1)) (d2 x0 x1)))).trans ((e265 (op x0 x1) (d2 x0 x1) x0).symm : (d3 (d3 (op x0 x1) (d2 x0 x1)) (d2 x0 x1)) = (i1 (op x0 x1) (d2 x0 x1) x0))).trans ((e84 x0 x1 x0) : (i1 (op x0 x1) (d2 x0 x1) x0) = x1))
  have e283 : ∀ (x0 x2 : M), (op (op x0 (op x2 x0)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 h) x0), (e281 x0 h)⟩) (op (op x0 (op x2 x0)) x0) x2 (e281 x0 (op x2 x0))
  have e284 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e201 x0 x1 x0).symm) : (op (d3 x0 x1) x0) = (op (op x0 (op x1 x0)) x0)).trans ((e283 x0 x1) : (op (op x0 (op x1 x0)) x0) = x1))
  have e305 : ∀ (x0 : M), (d1 x0 x0 x0) = x0 := fun x0 => (((e251 x0 x0).symm : (d1 x0 x0 x0) = (op (d3 x0 x0) x0)).trans ((e284 x0 x0) : (op (d3 x0 x0) x0) = x0))
  have e307 : ∀ (x0 x1 : M), (d3 (d3 x0 x1) x1) = x1 := fun x0 x1 => (((((e220 (d3 x0 x1) x1 x0).symm : (d3 (d3 x0 x1) x1) = (op (d3 x0 x1) (d3 x1 x0))).trans ((congrArg (fun (h : M) => (op h (d3 x1 x0))) (e220 x0 x1 x0).symm) : (op (d3 x0 x1) (d3 x1 x0)) = (op (op x0 (d3 x1 x0)) (d3 x1 x0)))).trans ((congrArg (fun (h : M) => (op (op h (d3 x1 x0)) (d3 x1 x0))) (e284 x1 x0).symm) : (op (op x0 (d3 x1 x0)) (d3 x1 x0)) = (op (op (op (d3 x1 x0) x1) (d3 x1 x0)) (d3 x1 x0)))).trans ((e281 (d3 x1 x0) x1) : (op (op (op (d3 x1 x0) x1) (d3 x1 x0)) (d3 x1 x0)) = x1))
  have e318 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = x0 := fun x0 x1 => (((e62 x0 x0 x0 x1).symm : (d1 x0 x0 x1) = (d1 x0 x0 x0)).trans ((e305 x0) : (d1 x0 x0 x0) = x0))
  have e331 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e318 x0 x0).symm : x0 = (d1 x0 x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e307 x1 x0).symm) : (d1 x0 x0 x0) = (d1 (d3 (d3 x1 x0) x0) x0 x0))).trans ((e205 (d3 x1 x0) x0 x0) : (d1 (d3 (d3 x1 x0) x0) x0 x0) = (d2 (d3 x1 x0) x0))).trans ((e188 x1 x0) : (d2 (d3 x1 x0) x0) = x1))
  intro ua ub
  exact (e331 ua ua).symm.trans (e331 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x0 x2)) x0) (op x1 x3)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

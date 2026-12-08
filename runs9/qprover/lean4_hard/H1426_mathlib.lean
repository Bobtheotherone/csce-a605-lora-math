import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) (op x1 x0)) (op x1 x3)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) (op x1 x0)) (op x1 x3)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x0 x1)) (op x0 x2)) (op x0 x3)) x0) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 (op x0 x1)) (op x0 x2)) (op x0 x3)) x0) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op (op c910 (op c910 c900)) (op c910 c900)) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 (op c910 c900)) h) (op c910 c900)) c910) c910)) s2_4) : (op (op (op (op (op c910 (op c910 c900)) (op c910 c900)) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 (op c910 c900)) (op c910 c901)) (op c910 c900)) c910) c910))).trans ((s2_3 c910 c900 c901 c900) : (op (op (op (op (op c910 (op c910 c900)) (op c910 c901)) (op c910 c900)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x0 x1)) (op x0 x2)) (op x0 x3)) x0) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 (op x0 x1)) (op x0 x2)) (op x0 x3)) x0) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e21 : ∀ (x0 x1 x3 x4 : M), (op (op (op (op x0 (op x0 x1)) (op x0 (op x4 x0))) (op x0 x3)) x0) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 (op x0 x1)) (op x0 h)) (op x0 x3)) x0), (e6 x0 x1 h x3)⟩) (op (op (op (op x0 (op x0 x1)) (op x0 (op x4 x0))) (op x0 x3)) x0) x4 (e6 x0 x1 (op x4 x0) x3)
  obtain ⟨d1, e22⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 (op x1 x0)) (op x1 x0)) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op (op x1 (op x1 x0)) (op x1 x0)) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e22 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 (op x1 x0)) (op x1 x0)) (op x1 x0)) x1) x1)).trans ((e6 x1 x0 x0 x0) : (op (op (op (op (op x1 (op x1 x0)) (op x1 x0)) (op x1 x0)) x1) x1) = x0))
  have e25 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e22 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op x1 (op x0 x1))) (op x1 (op x0 x1))) (op x1 (op x0 x1))) x1)).trans ((e21 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op (op x1 (op x1 (op x0 x1))) (op x1 (op x0 x1))) (op x1 (op x0 x1))) x1) = x0))
  have e26 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x0 x1)) (op x0 (op x2 x0))) (op x0 x3)) x0) = x2 := fun x0 x1 x2 x3 => ((e21 x0 x1 x3 x2) : (op (op (op (op x0 (op x0 x1)) (op x0 (op x2 x0))) (op x0 x3)) x0) = x2)
  have e27 : ∀ (x0 x1 x3 x4 : M), (op (op (op x0 (op x0 x1)) (op x0 (op (op x4 x0) x0))) (op x0 x3)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op x0 (op x0 x1)) (op x0 h)) (op x0 x3)), (e6 x0 x1 h x3)⟩) (op (op (op x0 (op x0 x1)) (op x0 (op (op x4 x0) x0))) (op x0 x3)) x4 (e6 x0 x1 (op (op x4 x0) x0) x3)
  obtain ⟨d2, e28⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 (op x1 x0)) (op x1 x0)) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op x1 (op x1 x0)) (op x1 x0)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op (op (op x0 (op x0 x1)) (op x0 x1)) (op x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e28 x1 x0).symm : (op (op (op x0 (op x0 x1)) (op x0 x1)) (op x0 x1)) = (d2 x1 x0))
  have e30 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e28 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op (op x1 (op x1 x0)) (op x1 x0)) (op x1 x0)) x1) x1)).trans ((e6 x1 x0 x0 x0) : (op (op (op (op (op x1 (op x1 x0)) (op x1 x0)) (op x1 x0)) x1) x1) = x0))
  have e31 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e28 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op x1 (op x1 (op (op x0 x1) x1))) (op x1 (op (op x0 x1) x1))) (op x1 (op (op x0 x1) x1)))).trans ((e27 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op (op (op x1 (op x1 (op (op x0 x1) x1))) (op x1 (op (op x0 x1) x1))) (op x1 (op (op x0 x1) x1))) = x0))
  have e57 : ∀ (x0 x1 : M), (d1 x0 (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (i1 x0 x1))) (e7 x1 x0).symm) : (d1 x0 (i1 x0 x1)) = (d1 (op x1 (i1 x0 x1)) (i1 x0 x1))).trans ((e25 x1 (i1 x0 x1)) : (d1 (op x1 (i1 x0 x1)) (i1 x0 x1)) = x1))
  have e70 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e25 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e30 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e77 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e24 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e31 (d1 x0 x1) x1) : (d2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e99 : ∀ (x0 x1 : M), (d1 x0 (i1 x1 x0)) = (d2 x1 (i1 x1 x0)) := fun x0 x1 => (((e77 x0 (i1 x1 x0)).symm : (d1 x0 (i1 x1 x0)) = (d2 (op x0 (i1 x1 x0)) (i1 x1 x0))).trans ((congrArg (fun (h : M) => (d2 h (i1 x1 x0))) (e7 x0 x1)) : (d2 (op x0 (i1 x1 x0)) (i1 x1 x0)) = (d2 x1 (i1 x1 x0))))
  have e102 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = (d2 (d1 x0 x1) x1) := fun x0 x1 => (((e77 (d2 x0 x1) x1).symm : (d1 (d2 x0 x1) x1) = (d2 (op (d2 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e70 x0 x1)) : (d2 (op (d2 x0 x1) x1) x1) = (d2 (d1 x0 x1) x1)))
  have e105 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = (op (op (op x1 x0) x0) x0) := fun x0 x1 => (((((e29 x1 (i1 x0 x1)).symm : (d2 (i1 x0 x1) x1) = (op (op (op x1 (op x1 (i1 x0 x1))) (op x1 (i1 x0 x1))) (op x1 (i1 x0 x1)))).trans ((congrArg (fun (h : M) => (op (op (op x1 h) (op x1 (i1 x0 x1))) (op x1 (i1 x0 x1)))) (e7 x1 x0)) : (op (op (op x1 (op x1 (i1 x0 x1))) (op x1 (i1 x0 x1))) (op x1 (i1 x0 x1))) = (op (op (op x1 x0) (op x1 (i1 x0 x1))) (op x1 (i1 x0 x1))))).trans ((congrArg (fun (h : M) => (op (op (op x1 x0) h) (op x1 (i1 x0 x1)))) (e7 x1 x0)) : (op (op (op x1 x0) (op x1 (i1 x0 x1))) (op x1 (i1 x0 x1))) = (op (op (op x1 x0) x0) (op x1 (i1 x0 x1))))).trans ((congrArg (fun (h : M) => (op (op (op x1 x0) x0) h)) (e7 x1 x0)) : (op (op (op x1 x0) x0) (op x1 (i1 x0 x1))) = (op (op (op x1 x0) x0) x0)))
  have e123 : ∀ (x0 : M), (d2 x0 (i1 x0 x0)) = x0 := fun x0 => (((e99 x0 x0).symm : (d2 x0 (i1 x0 x0)) = (d1 x0 (i1 x0 x0))).trans ((e57 x0 x0) : (d1 x0 (i1 x0 x0)) = x0))
  have e158 : ∀ (x0 x1 : M), (d2 (d2 (i1 x0 x1) x1) x0) = (op x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x0)) (e105 x0 x1)) : (d2 (d2 (i1 x0 x1) x1) x0) = (d2 (op (op (op x1 x0) x0) x0) x0)).trans ((e77 (op (op x1 x0) x0) x0) : (d2 (op (op (op x1 x0) x0) x0) x0) = (d1 (op (op x1 x0) x0) x0))).trans ((e25 (op x1 x0) x0) : (d1 (op (op x1 x0) x0) x0) = (op x1 x0)))
  have e175 : ∀ (x0 x1 : M), (d2 (d1 (d2 (i1 x0 x1) x1) x0) x0) = x1 := fun x0 x1 => ((((e102 (d2 (i1 x0 x1) x1) x0).symm : (d2 (d1 (d2 (i1 x0 x1) x1) x0) x0) = (d1 (d2 (d2 (i1 x0 x1) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e158 x0 x1)) : (d1 (d2 (d2 (i1 x0 x1) x1) x0) x0) = (d1 (op x1 x0) x0))).trans ((e25 x1 x0) : (d1 (op x1 x0) x0) = x1))
  have e181 : ∀ (x0 x2 : M), (d1 (d2 (i1 x0 (d2 x2 x0)) (d2 x2 x0)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(d1 (d2 (i1 x0 h) h) x0), (e175 x0 h)⟩) (d1 (d2 (i1 x0 (d2 x2 x0)) (d2 x2 x0)) x0) x2 (e175 x0 (d2 x2 x0))
  obtain ⟨d3, e182⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (d2 (i1 x1 x0) x0) x1) := ⟨fun x0 x1 => (d1 (d2 (i1 x1 x0) x0) x1), fun x0 x1 => rfl⟩
  have e183 : ∀ (x0 x1 : M), (d1 (d2 (i1 x0 x1) x1) x0) = (d3 x1 x0) := fun x0 x1 => ((e182 x1 x0).symm : (d1 (d2 (i1 x0 x1) x1) x0) = (d3 x1 x0))
  have e185 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e182 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (d1 (d2 (i1 x1 (d2 x0 x1)) (d2 x0 x1)) x1)).trans ((e181 x1 x0) : (d1 (d2 (i1 x1 (d2 x0 x1)) (d2 x0 x1)) x1) = x0))
  have e206 : ∀ (x0 : M), (d3 x0 (i1 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h (i1 x0 x0))) (e123 x0).symm) : (d3 x0 (i1 x0 x0)) = (d3 (d2 x0 (i1 x0 x0)) (i1 x0 x0))).trans ((e185 x0 (i1 x0 x0)) : (d3 (d2 x0 (i1 x0 x0)) (i1 x0 x0)) = x0))
  have e213 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d2 (i1 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e183 x1 x0).symm) : (op (d3 x0 x1) x1) = (op (d1 (d2 (i1 x1 x0) x0) x1) x1)).trans ((e24 (d2 (i1 x1 x0) x0) x1) : (op (d1 (d2 (i1 x1 x0) x0) x1) x1) = (d2 (i1 x1 x0) x0)))
  have e225 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => ((((e25 (op (op x0 x1) x1) x1).symm : (op (op x0 x1) x1) = (d1 (op (op (op x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e105 x1 x0).symm) : (d1 (op (op (op x0 x1) x1) x1) x1) = (d1 (d2 (i1 x1 x0) x0) x1))).trans ((e183 x1 x0) : (d1 (d2 (i1 x1 x0) x0) x1) = (d3 x0 x1)))
  have e266 : ∀ (x0 : M), (d2 (i1 (i1 x0 x0) x0) x0) = x0 := fun x0 => ((((e213 x0 (i1 x0 x0)).symm : (d2 (i1 (i1 x0 x0) x0) x0) = (op (d3 x0 (i1 x0 x0)) (i1 x0 x0))).trans ((congrArg (fun (h : M) => (op h (i1 x0 x0))) (e206 x0)) : (op (d3 x0 (i1 x0 x0)) (i1 x0 x0)) = (op x0 (i1 x0 x0)))).trans ((e7 x0 x0) : (op x0 (i1 x0 x0)) = x0))
  have e274 : ∀ (x0 : M), (i1 (i1 x0 x0) x0) = (d3 x0 x0) := fun x0 => (((e185 (i1 (i1 x0 x0) x0) x0).symm : (i1 (i1 x0 x0) x0) = (d3 (d2 (i1 (i1 x0 x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e266 x0)) : (d3 (d2 (i1 (i1 x0 x0) x0) x0) x0) = (d3 x0 x0)))
  have e275 : ∀ (x0 : M), (op x0 (d3 x0 x0)) = (i1 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e274 x0).symm) : (op x0 (d3 x0 x0)) = (op x0 (i1 (i1 x0 x0) x0))).trans ((e7 x0 (i1 x0 x0)) : (op x0 (i1 (i1 x0 x0) x0)) = (i1 x0 x0)))
  have e729 : ∀ (x0 x1 x3 x4 : M), (op (op (op (op (op x0 (op x0 x1)) (op x0 x4)) (op x0 x3)) x0) x0) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op (op (op x0 (op x0 x1)) (op x0 h)) (op x0 x3)) x0)) (fun (h : M) => ⟨(op h x0), (e26 x0 x1 h x3)⟩) (op (op (op (op (op x0 (op x0 x1)) (op x0 x4)) (op x0 x3)) x0) x0) x4 (e26 x0 x1 (op (op (op (op x0 (op x0 x1)) (op x0 x4)) (op x0 x3)) x0) x3)
  have e730 : ∀ (x0 x1 x2 x3 : M), (d3 (op (op (op x0 (op x0 x1)) (op x0 x2)) (op x0 x3)) x0) = x2 := fun x0 x1 x2 x3 => (((e225 (op (op (op x0 (op x0 x1)) (op x0 x2)) (op x0 x3)) x0).symm : (d3 (op (op (op x0 (op x0 x1)) (op x0 x2)) (op x0 x3)) x0) = (op (op (op (op (op x0 (op x0 x1)) (op x0 x2)) (op x0 x3)) x0) x0)).trans ((e729 x0 x1 x3 x2) : (op (op (op (op (op x0 (op x0 x1)) (op x0 x2)) (op x0 x3)) x0) x0) = x2))
  obtain ⟨d5, e798⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (op x1 (op x1 x0)) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e799 : ∀ (x0 x1 : M), (d3 x0 (op x0 x1)) = (d5 x1 x0) := fun x0 x1 => (((e225 x0 (op x0 x1)).symm : (d3 x0 (op x0 x1)) = (op (op x0 (op x0 x1)) (op x0 x1))).trans ((e798 x1 x0).symm : (op (op x0 (op x0 x1)) (op x0 x1)) = (d5 x1 x0)))
  have e800 : ∀ (x0 x1 x2 : M), (d3 (op (d5 x0 x1) (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op h (op x1 x2)) x1)) (e798 x0 x1)) : (d3 (op (d5 x0 x1) (op x1 x2)) x1) = (d3 (op (op (op x1 (op x1 x0)) (op x1 x0)) (op x1 x2)) x1)).trans ((e730 x1 x0 x0 x2) : (d3 (op (op (op x1 (op x1 x0)) (op x1 x0)) (op x1 x2)) x1) = x0))
  have e883 : ∀ (x0 : M), (d5 (d3 x0 x0) x0) = x0 := fun x0 => ((((e799 x0 (d3 x0 x0)).symm : (d5 (d3 x0 x0) x0) = (d3 x0 (op x0 (d3 x0 x0)))).trans ((congrArg (fun (h : M) => (d3 x0 h)) (e275 x0)) : (d3 x0 (op x0 (d3 x0 x0))) = (d3 x0 (i1 x0 x0)))).trans ((e206 x0) : (d3 x0 (i1 x0 x0)) = x0))
  have e898 : ∀ (x1 x2 x3 : M), (op (d5 (d3 x3 x1) x1) (op x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h x1)) (fun (h : M) => ⟨(op (d5 h x1) (op x1 x2)), (e800 h x1 x2)⟩) (op (d5 (d3 x3 x1) x1) (op x1 x2)) x3 (e800 (d3 x3 x1) x1 x2)
  have e899 : ∀ (x0 x1 x2 : M), (op (d5 (d3 x0 x1) x1) (op x1 x2)) = x0 := fun x0 x1 x2 => ((e898 x1 x2 x0) : (op (d5 (d3 x0 x1) x1) (op x1 x2)) = x0)
  have e1028 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x0 x1))) (e883 x0).symm) : (op x0 (op x0 x1)) = (op (d5 (d3 x0 x0) x0) (op x0 x1))).trans ((e899 x0 x0 x1) : (op (d5 (d3 x0 x0) x0) (op x0 x1)) = x0))
  have e1048 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e7 x0 x1).symm) : (op x0 x1) = (op x0 (op x0 (i1 x1 x0)))).trans ((e1028 x0 (i1 x1 x0)) : (op x0 (op x0 (i1 x1 x0))) = x0))
  have e1074 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e1048 x0 (i1 x1 x0)).symm : x0 = (op x0 (i1 x1 x0))).trans ((e7 x0 x1) : (op x0 (i1 x1 x0)) = x1))
  intro ua ub
  exact (e1074 ua ua).symm.trans (e1074 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) (op x1 x0)) (op x1 x3)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

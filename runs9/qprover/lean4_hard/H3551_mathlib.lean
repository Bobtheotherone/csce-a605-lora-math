import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op (op x1 x0) x0) (op x1 x2)) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op (op x1 x0) x0) (op x1 x2)) x0)) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op (op c910 c900) c900) (op c910 c911)) c900) = (op (op (op (op c910 c901) c901) (op c910 c911)) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op (op x0 x1) x1) (op x0 x2)) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op (op (op x0 x1) x1) (op x0 x2)) x1)) x0) = x1)
    have s2_4 : (op (op (op (op c910 c900) c900) (op c910 c911)) c900) = (op (op (op (op c910 c901) c901) (op c910 c911)) c901) := (hyp : (op (op (op (op c910 c900) c900) (op c910 c911)) c900) = (op (op (op (op c910 c901) c901) (op c910 c911)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op (op c910 (op (op (op (op c910 c900) c900) (op c910 c911)) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op c910 h) c910)) s2_4) : (op (op c910 (op (op (op (op c910 c900) c900) (op c910 c911)) c900)) c910) = (op (op c910 (op (op (op (op c910 c901) c901) (op c910 c911)) c901)) c910))).trans ((s2_3 c910 c901 c911) : (op (op c910 (op (op (op (op c910 c901) c901) (op c910 c911)) c901)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op (op x1 (i1 x3 x1 x2)) (i1 x3 x1 x2)) (op x1 x2)) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op (op x1 x0) x0) (op x1 x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op (op x1 x0) x0) (op x1 x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op (op x1 x0) x0) (op x1 x2)) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op (op x1 x0) x0) (op x1 x2)) x0) x1 x2) x0 (e2 x1 x2 (op (op (op (op x1 x0) x0) (op x1 x2)) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op (op x0 x1) x1) (op x0 x2)) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op (op (op x0 x1) x1) (op x0 x2)) x1)) x0) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op (op x0 x1) x1) (op x0 x2)) x1) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op (op (op x0 x1) x1) (op x0 x2)) x1) x0 x2) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (i1 x3 x0 x2)) (i1 x3 x0 x2)) (op x0 x2)) (i1 x3 x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 h x0 x2)) (fun (h : M) => ⟨(op (op (op (op x0 h) h) (op x0 x2)) h), (e6 x0 h x2)⟩) (op (op (op (op x0 (i1 x3 x0 x2)) (i1 x3 x0 x2)) (op x0 x2)) (i1 x3 x0 x2)) x3 (e6 x0 (i1 x3 x0 x2) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op (op x1 x0) x0) (op x1 x2)) x0) := ⟨fun x0 x1 x2 => (op (op (op (op x1 x0) x0) (op x1 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x1) (op x0 x2)) x1) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op (op (op x0 x1) x1) (op x0 x2)) x1) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op (op x1 x0) x0) (op x1 x2)) x0) x1 x2)).trans ((e6 x1 x0 x2) : (i1 (op (op (op (op x1 x0) x0) (op x1 x2)) x0) x1 x2) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op (op x1 (i1 x0 x1 x2)) (i1 x0 x1 x2)) (op x1 x2)) (i1 x0 x1 x2))).trans ((e7 x1 x2 x0) : (op (op (op (op x1 (i1 x0 x1 x2)) (i1 x0 x1 x2)) (op x1 x2)) (i1 x0 x1 x2)) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0 x2)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e9 x0 x1 x2).symm) : (op (op x0 (d1 x1 x0 x2)) x0) = (op (op x0 (op (op (op (op x0 x1) x1) (op x0 x2)) x1)) x0)).trans ((e4 x0 x1 x2) : (op (op x0 (op (op (op (op x0 x1) x1) (op x0 x2)) x1)) x0) = x1))
  have e18 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x3 x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e17 x0 h x2)⟩) (op x0 (d1 (op x3 x0) x0 x2)) x3 (e17 x0 (op x3 x0) x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op x1 (d1 x0 x1 x0)) x1)).trans ((e17 x1 x0 x0) : (op (op x1 (d1 x0 x1 x0)) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op x1 (d1 (op x0 x1) x1 (op x0 x1)))).trans ((e18 x1 (op x0 x1) x0) : (op x1 (d1 (op x0 x1) x1 (op x0 x1))) = x0))
  have e23 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x1 x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e18 x0 x2 x1) : (op x0 (d1 (op x1 x0) x0 x2)) = x1)
  have e24 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x3) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(d1 h x0 x2), (e17 x0 h x2)⟩) (d1 (op (op x0 x3) x0) x0 x2) x3 (e17 x0 (op (op x0 x3) x0) x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e24 x0 x2 x1) : (d1 (op (op x0 x1) x0) x0 x2) = x1)
  have e26 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op (op x1 x0) x1) := fun x0 x1 x2 => (((e17 x1 (i1 x0 x1 x2) x2).symm : (i1 x0 x1 x2) = (op (op x1 (d1 (i1 x0 x1 x2) x1 x2)) x1)).trans ((congrArg (fun (h : M) => (op (op x1 h) x1)) (e11 x0 x1 x2)) : (op (op x1 (d1 (i1 x0 x1 x2) x1 x2)) x1) = (op (op x1 x0) x1)))
  have e34 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x0 x2)) = (d2 x1 x0) := fun x0 x1 x2 => (((e22 (op x0 (d1 x1 x0 x2)) x0).symm : (op x0 (d1 x1 x0 x2)) = (d2 (op (op x0 (d1 x1 x0 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e17 x0 x1 x2)) : (d2 (op (op x0 (d1 x1 x0 x2)) x0) x0) = (d2 x1 x0)))
  have e43 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x0 x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x0 x1) x1 x2))) (e23 x1 x0 x2).symm) : (d2 x0 (d1 (op x0 x1) x1 x2)) = (d2 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2))).trans ((e22 x1 (d1 (op x0 x1) x1 x2)) : (d2 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2)) = x1))
  have e47 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op x1 (d1 x0 x1 x3)) x1) x1 x2)).trans ((e25 x1 (d1 x0 x1 x3) x2) : (d1 (op (op x1 (d1 x0 x1 x3)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e52 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e47 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e53 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e47 (i1 x0 x1 x2) x1 x2 x3).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d1 (i1 x0 x1 x2) x1 x2)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = x0))
  have e61 : ∀ (x0 x1 x2 : M), (op (i1 x0 (op x1 x0) x2) x0) = (d1 x0 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x0)) (e26 x0 (op x1 x0) x2)) : (op (i1 x0 (op x1 x0) x2) x0) = (op (op (op (op x1 x0) x0) (op x1 x0)) x0)).trans ((e9 x1 x0 x0) : (op (op (op (op x1 x0) x0) (op x1 x0)) x0) = (d1 x0 x1 x0)))
  obtain ⟨d3, e76⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e78 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e76 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x0 x1) x1 x1))).trans ((e43 x0 x1 x1) : (d2 x0 (d1 (op x0 x1) x1 x1)) = x1))
  have e84 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e78 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d2 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e21 x1 (d3 x0 x1)) : (op (d2 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e142 : ∀ (x0 x1 x2 : M), (op (i1 x0 x1 x2) x0) = (d1 x0 (d2 x1 x0) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i1 x0 h x2) x0)) (e21 x1 x0).symm) : (op (i1 x0 x1 x2) x0) = (op (i1 x0 (op (d2 x1 x0) x0) x2) x0)).trans ((e61 x0 (d2 x1 x0) x2) : (op (i1 x0 (op (d2 x1 x0) x0) x2) x0) = (d1 x0 (d2 x1 x0) x0)))
  have e161 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d2 (d1 x0 (d2 x1 x0) x0) x0) := fun x0 x1 x2 => (((e22 (i1 x0 x1 x2) x0).symm : (i1 x0 x1 x2) = (d2 (op (i1 x0 x1 x2) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e142 x0 x1 x2)) : (d2 (op (i1 x0 x1 x2) x0) x0) = (d2 (d1 x0 (d2 x1 x0) x0) x0)))
  have e224 : ∀ (x0 x1 x2 : M), (d1 (d2 (d1 x0 (d2 x1 x0) x0) x0) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e161 x0 x1 x0).symm) : (d1 (d2 (d1 x0 (d2 x1 x0) x0) x0) x1 x2) = (d1 (i1 x0 x1 x0) x1 x2)).trans ((e53 x0 x1 x0 x2) : (d1 (i1 x0 x1 x0) x1 x2) = x0))
  have e423 : ∀ (x1 x2 x3 : M), (d2 (d1 (d1 x3 x1 x2) (d2 x1 (d1 x3 x1 x2)) (d1 x3 x1 x2)) (d1 x3 x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x1 x2)) (fun (h : M) => ⟨(d2 (d1 h (d2 x1 h) h) h), (e224 h x1 x2)⟩) (d2 (d1 (d1 x3 x1 x2) (d2 x1 (d1 x3 x1 x2)) (d1 x3 x1 x2)) (d1 x3 x1 x2)) x3 (e224 (d1 x3 x1 x2) x1 x2)
  obtain ⟨d4, e424⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 (d1 x0 (d2 x1 x0) x0) x0) := ⟨fun x0 x1 => (d2 (d1 x0 (d2 x1 x0) x0) x0), fun x0 x1 => rfl⟩
  have e426 : ∀ (x0 x1 x2 : M), (d1 (d4 x0 x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e424 x0 x1)) : (d1 (d4 x0 x1) x1 x2) = (d1 (d2 (d1 x0 (d2 x1 x0) x0) x0) x1 x2)).trans ((e224 x0 x1 x2) : (d1 (d2 (d1 x0 (d2 x1 x0) x0) x0) x1 x2) = x0))
  have e427 : ∀ (x0 x1 x2 : M), (d4 (d1 x0 x1 x2) x1) = x0 := fun x0 x1 x2 => (((e424 (d1 x0 x1 x2) x1) : (d4 (d1 x0 x1 x2) x1) = (d2 (d1 (d1 x0 x1 x2) (d2 x1 (d1 x0 x1 x2)) (d1 x0 x1 x2)) (d1 x0 x1 x2))).trans ((e423 x1 x2 x0) : (d2 (d1 (d1 x0 x1 x2) (d2 x1 (d1 x0 x1 x2)) (d1 x0 x1 x2)) (d1 x0 x1 x2)) = x0))
  have e438 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d4 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e426 x0 x1 x0).symm) : (i1 x0 x1 x2) = (i1 (d1 (d4 x0 x1) x1 x0) x1 x2)).trans ((e52 (d4 x0 x1) x1 x0 x2) : (i1 (d1 (d4 x0 x1) x1 x0) x1 x2) = (d4 x0 x1)))
  have e439 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e34 x1 (d4 x0 x1) x0).symm : (d2 (d4 x0 x1) x1) = (op x1 (d1 (d4 x0 x1) x1 x0))).trans ((congrArg (fun (h : M) => (op x1 h)) (e426 x0 x1 x0)) : (op x1 (d1 (d4 x0 x1) x1 x0)) = (op x1 x0)))
  have e447 : ∀ (x0 x1 x2 : M), (d4 (op (i1 x0 x1 x2) x0) (d2 x1 x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h (d2 x1 x0))) (e142 x0 x1 x2)) : (d4 (op (i1 x0 x1 x2) x0) (d2 x1 x0)) = (d4 (d1 x0 (d2 x1 x0) x0) (d2 x1 x0))).trans ((e427 x0 (d2 x1 x0) x0) : (d4 (d1 x0 (d2 x1 x0) x0) (d2 x1 x0)) = x0))
  have e472 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d4 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e439 x1 x0).symm) : (op (op x0 x1) x0) = (op (d2 (d4 x1 x0) x0) x0)).trans ((e21 (d4 x1 x0) x0) : (op (d2 (d4 x1 x0) x0) x0) = (d4 x1 x0)))
  have e478 : ∀ (x0 x1 : M), (op (op (d4 x0 x0) (op x0 x1)) x0) = (d1 x0 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (op x0 x1)) x0)) (e472 x0 x0).symm) : (op (op (d4 x0 x0) (op x0 x1)) x0) = (op (op (op (op x0 x0) x0) (op x0 x1)) x0)).trans ((e9 x0 x0 x1) : (op (op (op (op x0 x0) x0) (op x0 x1)) x0) = (d1 x0 x0 x1)))
  have e493 : ∀ (x0 x1 : M), (d4 (op (d4 x0 x1) x0) (d2 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (op h x0) (d2 x1 x0))) (e438 x0 x1 x0).symm) : (d4 (op (d4 x0 x1) x0) (d2 x1 x0)) = (d4 (op (i1 x0 x1 x0) x0) (d2 x1 x0))).trans ((e447 x0 x1 x0) : (d4 (op (i1 x0 x1 x0) x0) (d2 x1 x0)) = x0))
  have e494 : ∀ (x0 x1 : M), (d4 (op (d4 x0 (op x1 x0)) x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (op (d4 x0 (op x1 x0)) x0) h)) (e22 x1 x0).symm) : (d4 (op (d4 x0 (op x1 x0)) x0) x1) = (d4 (op (d4 x0 (op x1 x0)) x0) (d2 (op x1 x0) x0))).trans ((e493 x0 (op x1 x0)) : (d4 (op (d4 x0 (op x1 x0)) x0) (d2 (op x1 x0) x0)) = x0))
  obtain ⟨d5, e508⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (d4 x0 (op x1 x0)) x0) := ⟨fun x0 x1 => (op (d4 x0 (op x1 x0)) x0), fun x0 x1 => rfl⟩
  have e510 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e508 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (op (d4 x0 (op x1 x0)) x0) x1)).trans ((e494 x0 x1) : (d4 (op (d4 x0 (op x1 x0)) x0) x1) = x0))
  have e520 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d5 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e510 x0 x1).symm) : (d1 x0 x1 x2) = (d1 (d4 (d5 x0 x1) x1) x1 x2)).trans ((e426 (d5 x0 x1) x1 x2) : (d1 (d4 (d5 x0 x1) x1) x1 x2) = (d5 x0 x1)))
  have e656 : ∀ (x0 x1 : M), (op (op (d4 x0 x0) (op x0 x1)) x0) = (d5 x0 x0) := fun x0 x1 => (((e478 x0 x1) : (op (op (d4 x0 x0) (op x0 x1)) x0) = (d1 x0 x0 x1)).trans ((e520 x0 x0 x1) : (d1 x0 x0 x1) = (d5 x0 x0)))
  have e661 : ∀ (x0 x1 : M), (op (op (d4 x0 x0) x1) x0) = (d5 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (d4 x0 x0) h) x0)) (e84 x0 x1).symm) : (op (op (d4 x0 x0) x1) x0) = (op (op (d4 x0 x0) (op x0 (d3 x0 x1))) x0)).trans ((e656 x0 (d3 x0 x1)) : (op (op (d4 x0 x0) (op x0 (d3 x0 x1))) x0) = (d5 x0 x0)))
  have e682 : ∀ (x0 x1 : M), (op x0 x1) = (d5 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e84 (d4 x1 x1) x0).symm) : (op x0 x1) = (op (op (d4 x1 x1) (d3 (d4 x1 x1) x0)) x1)).trans ((e661 x1 (d3 (d4 x1 x1) x0)) : (op (op (d4 x1 x1) (d3 (d4 x1 x1) x0)) x1) = (d5 x1 x1)))
  have e698 : ∀ (x0 x1 : M), (d5 x0 x0) = x1 := fun x0 x1 => (((e682 (d2 x1 x0) x0).symm : (d5 x0 x0) = (op (d2 x1 x0) x0)).trans ((e21 x1 x0) : (op (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e698 ua ua).symm.trans (e698 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op (op x1 x0) x0) (op x1 x2)) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

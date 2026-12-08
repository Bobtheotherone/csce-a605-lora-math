import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op (op x0 x0) x2)) x0) (op x1 x3)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op (op x0 x0) x2)) x0) (op x1 x3)) (op x1 x1)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op (op c900 c900) c911)) c900) = (op (op c910 (op (op c901 c901) c911)) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op (op x1 x1) x2)) x1) (op x0 x3)) (op x0 x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op x0 (op (op x1 x1) x2)) x1) (op x0 x3)) (op x0 x0)) = x1)
    have s2_4 : (op (op c910 (op (op c900 c900) c911)) c900) = (op (op c910 (op (op c901 c901) c911)) c901) := (hyp : (op (op c910 (op (op c900 c900) c911)) c900) = (op (op c910 (op (op c901 c901) c911)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911 c900).symm : c900 = (op (op (op (op c910 (op (op c900 c900) c911)) c900) (op c910 c900)) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op h (op c910 c900)) (op c910 c910))) s2_4) : (op (op (op (op c910 (op (op c900 c900) c911)) c900) (op c910 c900)) (op c910 c910)) = (op (op (op (op c910 (op (op c901 c901) c911)) c901) (op c910 c900)) (op c910 c910)))).trans ((s2_3 c910 c901 c911 c900) : (op (op (op (op c910 (op (op c901 c901) c911)) c901) (op c910 c900)) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op (op (i1 x3 x1 x2) (i1 x3 x1 x2)) x2)) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op (op x0 x0) x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op (op x0 x0) x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 (op (op x0 x0) x2)) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 (op (op x0 x0) x2)) x0) x1 x2) x0 (e2 x1 x2 (op (op x1 (op (op x0 x0) x2)) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op (op x1 x1) x2)) x1) (op x0 x3)) (op x0 x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op x0 (op (op x1 x1) x2)) x1) (op x0 x3)) (op x0 x0)) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op (op x1 x1) x2)) x1) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op x0 (op (op x1 x1) x2)) x1) x0 x2) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op (op x0 x0) x2)) x0) := ⟨fun x0 x1 x2 => (op (op x1 (op (op x0 x0) x2)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x1) x2)) x1) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op x0 (op (op x1 x1) x2)) x1) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op x1 (op (op x0 x0) x2)) x0) x1 x2)).trans ((e6 x1 x0 x2) : (i1 (op (op x1 (op (op x0 x0) x2)) x0) x1 x2) = x0))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 x1 x2) (op x1 x3)) (op x1 x1)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 x3)) (op x1 x1))) (e9 x1 x0 x2).symm) : (op (op (d1 x0 x1 x2) (op x1 x3)) (op x1 x1)) = (op (op (op (op x1 (op (op x0 x0) x2)) x0) (op x1 x3)) (op x1 x1))).trans ((e4 x1 x0 x2 x3) : (op (op (op (op x1 (op (op x0 x0) x2)) x0) (op x1 x3)) (op x1 x1)) = x0))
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
  have e58 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x0 x1 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) (op x1 x0)) (op x1 x1)) x1 x2)).trans ((e24 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (op (d1 x0 x1 x3) (op x1 x0)) (op x1 x1)) x1 x2) = (d1 x0 x1 x3)))
  have e67 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e24 x0 x1 x3 x0).symm) : (op x0 (op x1 x2)) = (op (d1 (op (op x0 (op x1 x3)) (op x1 x1)) x1 x0) (op x1 x2))).trans ((e22 (op x0 (op x1 x3)) x1 x0 x2) : (op (d1 (op (op x0 (op x1 x3)) (op x1 x1)) x1 x0) (op x1 x2)) = (op x0 (op x1 x3))))
  have e68 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e58 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e84 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((e67 (d2 x0 x1) x1 x1 x2).symm : (op (d2 x0 x1) (op x1 x2)) = (op (d2 x0 x1) (op x1 x1))).trans ((e20 x0 x1) : (op (d2 x0 x1) (op x1 x1)) = x0))
  have e87 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1)) (e67 x0 x1 x1 x2).symm) : (d2 (op x0 (op x1 x2)) x1) = (d2 (op x0 (op x1 x1)) x1)).trans ((e21 x0 x1) : (d2 (op x0 (op x1 x1)) x1) = x0))
  have e100 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 x1 (op x0 x0)) x2) = (op x1 x0) := fun x0 x1 x2 => (((e9 (d2 x1 (op x0 x0)) x0 x2).symm : (d1 x0 (d2 x1 (op x0 x0)) x2) = (op (op (d2 x1 (op x0 x0)) (op (op x0 x0) x2)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e84 x1 (op x0 x0) x2)) : (op (op (d2 x1 (op x0 x0)) (op (op x0 x0) x2)) x0) = (op x1 x0)))
  have e107 : ∀ (x0 x1 x2 : M), (op (d2 x0 (d2 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 x0 (d2 x1 x2)) h)) (e84 x1 x2 x0).symm) : (op (d2 x0 (d2 x1 x2)) x1) = (op (d2 x0 (d2 x1 x2)) (op (d2 x1 x2) (op x2 x0)))).trans ((e84 x0 (d2 x1 x2) (op x2 x0)) : (op (d2 x0 (d2 x1 x2)) (op (d2 x1 x2) (op x2 x0))) = x0))
  have e112 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d2 (d2 x0 x1) x1) := fun x0 x1 => (((e87 (d1 x0 x1 x0) x1 x0).symm : (d1 x0 x1 x0) = (d2 (op (d1 x0 x1 x0) (op x1 x0)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e19 x0 x1)) : (d2 (op (d1 x0 x1 x0) (op x1 x0)) x1) = (d2 (d2 x0 x1) x1)))
  have e136 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d2 (d2 x0 x1) x1) := fun x0 x1 x2 => (((e58 x0 x1 x0 x2).symm : (d1 x0 x1 x2) = (d1 x0 x1 x0)).trans ((e112 x0 x1) : (d1 x0 x1 x0) = (d2 (d2 x0 x1) x1)))
  have e137 : ∀ (x0 x1 x2 : M), (i1 (d2 (d2 x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e112 x0 x1).symm) : (i1 (d2 (d2 x0 x1) x1) x1 x2) = (i1 (d1 x0 x1 x0) x1 x2)).trans ((e68 x0 x1 x0 x2) : (i1 (d1 x0 x1 x0) x1 x2) = x0))
  have e153 : ∀ (x1 x2 x3 : M), (d2 (i1 (d2 x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 (d2 h x1) x1 x2)) (fun (h : M) => ⟨(d2 h x1), (e137 h x1 x2)⟩) (d2 (i1 (d2 x3 x1) x1 x2) x1) x3 (e137 (i1 (d2 x3 x1) x1 x2) x1 x2)
  have e154 : ∀ (x0 x1 x2 : M), (d2 (i1 (d2 x0 x1) x1 x2) x1) = x0 := fun x0 x1 x2 => ((e153 x1 x2 x0) : (d2 (i1 (d2 x0 x1) x1 x2) x1) = x0)
  obtain ⟨d3, e161⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i1 (d2 x0 x1) x1 x0) := ⟨fun x0 x1 => (i1 (d2 x0 x1) x1 x0), fun x0 x1 => rfl⟩
  have e163 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e161 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (i1 (d2 x0 x1) x1 x0) x1)).trans ((e154 x0 x1 x0) : (d2 (i1 (d2 x0 x1) x1 x0) x1) = x0))
  have e172 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e163 x0 x1).symm) : (op x0 (op x1 x2)) = (op (d2 (d3 x0 x1) x1) (op x1 x2))).trans ((e84 (d3 x0 x1) x1 x2) : (op (d2 (d3 x0 x1) x1) (op x1 x2)) = (d3 x0 x1)))
  have e173 : ∀ (x0 x1 x2 : M), (d3 x0 (d2 x1 x2)) = (op x0 x1) := fun x0 x1 x2 => (((e107 (d3 x0 (d2 x1 x2)) x1 x2).symm : (d3 x0 (d2 x1 x2)) = (op (d2 (d3 x0 (d2 x1 x2)) (d2 x1 x2)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e163 x0 (d2 x1 x2))) : (op (d2 (d3 x0 (d2 x1 x2)) (d2 x1 x2)) x1) = (op x0 x1)))
  have e176 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1) x1 x2) = (d2 x0 x1) := fun x0 x1 x2 => (((e136 (d3 x0 x1) x1 x2) : (d1 (d3 x0 x1) x1 x2) = (d2 (d2 (d3 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e163 x0 x1)) : (d2 (d2 (d3 x0 x1) x1) x1) = (d2 x0 x1)))
  have e177 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1) x1 x2) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (d2 h x1) x1 x2)) (e163 x0 x1).symm) : (i1 (d2 x0 x1) x1 x2) = (i1 (d2 (d2 (d3 x0 x1) x1) x1) x1 x2)).trans ((e137 (d3 x0 x1) x1 x2) : (i1 (d2 (d2 (d3 x0 x1) x1) x1) x1 x2) = (d3 x0 x1)))
  have e190 : ∀ (x0 x1 x2 : M), (op x0 (d3 x1 x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e172 x1 x2 x0).symm) : (op x0 (d3 x1 x2)) = (op x0 (op x1 (op x2 x0)))).trans ((e172 x0 x1 (op x2 x0)) : (op x0 (op x1 (op x2 x0))) = (d3 x0 x1)))
  have e216 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d3 (d3 x0 x1) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e163 x0 x1).symm) : (i1 x0 x1 x2) = (i1 (d2 (d3 x0 x1) x1) x1 x2)).trans ((e177 (d3 x0 x1) x1 x2) : (i1 (d2 (d3 x0 x1) x1) x1 x2) = (d3 (d3 x0 x1) x1)))
  have e245 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) (d2 x0 (op x1 x1)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d2 x0 (op x1 x1)) x2)) (e100 x1 x0 x0).symm) : (i1 (op x0 x1) (d2 x0 (op x1 x1)) x2) = (i1 (d1 x1 (d2 x0 (op x1 x1)) x0) (d2 x0 (op x1 x1)) x2)).trans ((e68 x1 (d2 x0 (op x1 x1)) x0 x2) : (i1 (d1 x1 (d2 x0 (op x1 x1)) x0) (d2 x0 (op x1 x1)) x2) = x1))
  have e361 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = x1 := fun x0 x1 => (((((e173 (op (op x0 x1) x0) x0 (op x1 x1)).symm : (op (op (op x0 x1) x0) x0) = (d3 (op (op x0 x1) x0) (d2 x0 (op x1 x1)))).trans ((congrArg (fun (h : M) => (d3 h (d2 x0 (op x1 x1)))) (e173 (op x0 x1) x0 (op x1 x1)).symm) : (d3 (op (op x0 x1) x0) (d2 x0 (op x1 x1))) = (d3 (d3 (op x0 x1) (d2 x0 (op x1 x1))) (d2 x0 (op x1 x1))))).trans ((e216 (op x0 x1) (d2 x0 (op x1 x1)) x0).symm : (d3 (d3 (op x0 x1) (d2 x0 (op x1 x1))) (d2 x0 (op x1 x1))) = (i1 (op x0 x1) (d2 x0 (op x1 x1)) x0))).trans ((e245 x0 x1 x0) : (i1 (op x0 x1) (d2 x0 (op x1 x1)) x0) = x1))
  have e366 : ∀ (x0 x2 : M), (op (op x0 (op x2 x0)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 h) x0), (e361 x0 h)⟩) (op (op x0 (op x2 x0)) x0) x2 (e361 x0 (op x2 x0))
  have e367 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e172 x0 x1 x0).symm) : (op (d3 x0 x1) x0) = (op (op x0 (op x1 x0)) x0)).trans ((e366 x0 x1) : (op (op x0 (op x1 x0)) x0) = x1))
  have e402 : ∀ (x0 x1 : M), (d3 (d3 x0 x1) x1) = x1 := fun x0 x1 => (((((e190 (d3 x0 x1) x1 x0).symm : (d3 (d3 x0 x1) x1) = (op (d3 x0 x1) (d3 x1 x0))).trans ((congrArg (fun (h : M) => (op h (d3 x1 x0))) (e190 x0 x1 x0).symm) : (op (d3 x0 x1) (d3 x1 x0)) = (op (op x0 (d3 x1 x0)) (d3 x1 x0)))).trans ((congrArg (fun (h : M) => (op (op h (d3 x1 x0)) (d3 x1 x0))) (e367 x1 x0).symm) : (op (op x0 (d3 x1 x0)) (d3 x1 x0)) = (op (op (op (d3 x1 x0) x1) (d3 x1 x0)) (d3 x1 x0)))).trans ((e361 (d3 x1 x0) x1) : (op (op (op (d3 x1 x0) x1) (d3 x1 x0)) (d3 x1 x0)) = x1))
  have e427 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d1 h x0 x1)) (e402 x2 x0).symm) : (d1 x0 x0 x1) = (d1 (d3 (d3 x2 x0) x0) x0 x1)).trans ((e176 (d3 x2 x0) x0 x1) : (d1 (d3 (d3 x2 x0) x0) x0 x1) = (d2 (d3 x2 x0) x0))).trans ((e163 x2 x0) : (d2 (d3 x2 x0) x0) = x2))
  intro ua ub
  exact (e427 ua ua ua).symm.trans (e427 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op (op x0 x0) x2)) x0) (op x1 x3)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

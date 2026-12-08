import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x1 x1)) (op (op x0 x1) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x1 x1)) (op (op x0 x1) (op (op x2 x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x0)) (op (op x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op x0 x0)) (op (op x1 x0) (op (op x2 x0) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op c910 c910)) (op (op c900 c910) (op (op c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op (op c910 (op c910 c910)) (op h (op (op c900 c910) c910)))) s2_4) : (op (op c910 (op c910 c910)) (op (op c900 c910) (op (op c900 c910) c910))) = (op (op c910 (op c910 c910)) (op (op c901 c910) (op (op c900 c910) c910))))).trans ((s2_3 c910 c901 c900) : (op (op c910 (op c910 c910)) (op (op c901 c910) (op (op c900 c910) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x0)) (op (op x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op x0 x0)) (op (op x1 x0) (op (op x2 x0) x0))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (op x0 x0)) x3) x0) (op (op x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 (op x0 x0)) h)) (fun (h : M) => ⟨(op (op h x0) (op (op x2 x0) x0)), (e4 x0 h x2)⟩) (op (op (op (op x0 (op x0 x0)) x3) x0) (op (op x2 x0) x0)) x3 (e4 x0 (op (op x0 (op x0 x0)) x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op (op x0 x1) (op (op x0 x1) x1)) = (d1 x0 x1) := fun x0 x1 => ((e10 x0 x1).symm : (op (op x0 x1) (op (op x0 x1) x1)) = (d1 x0 x1))
  have e12 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x0)) h)) (e10 x1 x0)) : (op (op x0 (op x0 x0)) (d1 x1 x0)) = (op (op x0 (op x0 x0)) (op (op x1 x0) (op (op x1 x0) x0)))).trans ((e4 x0 x1 x1) : (op (op x0 (op x0 x0)) (op (op x1 x0) (op (op x1 x0) x0))) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op (op x0 (op x0 x0)) x1) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 (op x0 x0)) x1) x0) : (d1 (op (op x0 (op x0 x0)) x1) x0) = (op (op (op (op x0 (op x0 x0)) x1) x0) (op (op (op (op x0 (op x0 x0)) x1) x0) x0))).trans ((e9 x0 (op (op x0 (op x0 x0)) x1) x1) : (op (op (op (op x0 (op x0 x0)) x1) x0) (op (op (op (op x0 (op x0 x0)) x1) x0) x0)) = x1))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x0)) x1) x0) (op (op x2 x0) x0)) = x1 := fun x0 x1 x2 => ((e9 x0 x2 x1) : (op (op (op (op x0 (op x0 x0)) x1) x0) (op (op x2 x0) x0)) = x1)
  have e21 : ∀ (x0 x1 : M), (op x0 (op x0 x0)) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e6 (op x0 (op x0 x0)) (d1 x1 x0)).symm : (op x0 (op x0 x0)) = (i1 (op (op x0 (op x0 x0)) (d1 x1 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e12 x0 x1)) : (i1 (op (op x0 (op x0 x0)) (d1 x1 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e24 : ∀ (x0 x2 : M), (op (op x0 (op x0 x0)) (d1 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x0)) h), (e13 x0 h)⟩) (op (op x0 (op x0 x0)) (d1 x2 x0)) x2 (e13 x0 (d1 x2 x0))
  obtain ⟨d2, e25⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x1)) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 x1)) x0), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) x1) = (d2 x1 x0) := fun x0 x1 => ((e25 x1 x0).symm : (op (op x0 (op x0 x0)) x1) = (d2 x1 x0))
  have e27 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e25 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (op x1 (op x1 x1)) x0) x1)).trans ((e13 x1 x0) : (d1 (op (op x1 (op x1 x1)) x0) x1) = x0))
  have e28 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e25 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (op x1 (op x1 x1)) (d1 x0 x1))).trans ((e24 x1 x0) : (op (op x1 (op x1 x1)) (d1 x0 x1)) = x0))
  have e34 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d1 (i1 x0 x1) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op h x1))) (e5 x0 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op (op (i1 x0 x1) x1) x1))).trans ((congrArg (fun (h : M) => (op h (op (op (i1 x0 x1) x1) x1))) (e5 x0 x1).symm) : (op x0 (op (op (i1 x0 x1) x1) x1)) = (op (op (i1 x0 x1) x1) (op (op (i1 x0 x1) x1) x1)))).trans ((e11 (i1 x0 x1) x1) : (op (op (i1 x0 x1) x1) (op (op (i1 x0 x1) x1) x1)) = (d1 (i1 x0 x1) x1)))
  have e41 : ∀ (x0 x1 x2 : M), (op (i1 x0 (d1 x0 x1)) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e21 x1 x0).symm) : (op (i1 x0 (d1 x0 x1)) x2) = (op (op x1 (op x1 x1)) x2)).trans ((e26 x1 x2) : (op (op x1 (op x1 x1)) x2) = (d2 x2 x1)))
  have e52 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e34 x0 x1)) : (d2 (op x0 (op x0 x1)) x1) = (d2 (d1 (i1 x0 x1) x1) x1)).trans ((e28 (i1 x0 x1) x1) : (d2 (d1 (i1 x0 x1) x1) x1) = (i1 x0 x1)))
  have e55 : ∀ (x0 x1 : M), (op (d1 (i1 x0 x0) x0) x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e34 x0 x0).symm) : (op (d1 (i1 x0 x0) x0) x1) = (op (op x0 (op x0 x0)) x1)).trans ((e26 x0 x1) : (op (op x0 (op x0 x0)) x1) = (d2 x1 x0)))
  have e105 : ∀ (x0 x1 : M), (d2 (i1 x0 (d1 x0 x1)) x1) = (i1 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e21 x1 x0).symm) : (d2 (i1 x0 (d1 x0 x1)) x1) = (d2 (op x1 (op x1 x1)) x1)).trans ((e52 x1 x1) : (d2 (op x1 (op x1 x1)) x1) = (i1 x1 x1)))
  have e135 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) x1) (op (op x2 x1) x1)) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op h x1) (op (op x2 x1) x1))) (e55 x1 x0).symm) : (op (op (d2 x0 x1) x1) (op (op x2 x1) x1)) = (op (op (op (d1 (i1 x1 x1) x1) x0) x1) (op (op x2 x1) x1))).trans ((congrArg (fun (h : M) => (op (op (op h x0) x1) (op (op x2 x1) x1))) (e34 x1 x1).symm) : (op (op (op (d1 (i1 x1 x1) x1) x0) x1) (op (op x2 x1) x1)) = (op (op (op (op x1 (op x1 x1)) x0) x1) (op (op x2 x1) x1)))).trans ((e14 x1 x0 x2) : (op (op (op (op x1 (op x1 x1)) x0) x1) (op (op x2 x1) x1)) = x0))
  have e136 : ∀ (x1 x2 x3 : M), (op (d2 (op x3 (op (op x2 x1) x1)) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op (op x2 x1) x1))) (fun (h : M) => ⟨(op (d2 h x1) x1), (e135 h x1 x2)⟩) (op (d2 (op x3 (op (op x2 x1) x1)) x1) x1) x3 (e135 (op x3 (op (op x2 x1) x1)) x1 x2)
  have e137 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 (op (op x1 x2) x2)) x2) x2) = x0 := fun x0 x1 x2 => ((e136 x2 x1 x0) : (op (d2 (op x0 (op (op x1 x2) x2)) x2) x2) = x0)
  have e140 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d2 x0 x1) x1) (op h x1))) (e5 x2 x1).symm) : (op (op (d2 x0 x1) x1) (op x2 x1)) = (op (op (d2 x0 x1) x1) (op (op (i1 x2 x1) x1) x1))).trans ((e135 x0 x1 (i1 x2 x1)) : (op (op (d2 x0 x1) x1) (op (op (i1 x2 x1) x1) x1)) = x0))
  have e154 : ∀ (x1 x2 x3 : M), (op (op (d2 x3 x2) x2) (op (op x1 x2) x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (d2 h x2) x2)) (fun (h : M) => ⟨(op h (op (op x1 x2) x2)), (e137 h x1 x2)⟩) (op (op (d2 x3 x2) x2) (op (op x1 x2) x2)) x3 (e137 (op (d2 x3 x2) x2) x1 x2)
  obtain ⟨d3, e155⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op x0 (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e156 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) x1)) = (d3 x0 x1) := fun x0 x1 => ((e155 x0 x1).symm : (op x0 (op (op x0 x1) x1)) = (d3 x0 x1))
  have e157 : ∀ (x0 x1 : M), (op (d2 (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 h x1) x1)) (e155 x0 x1)) : (op (d2 (d3 x0 x1) x1) x1) = (op (d2 (op x0 (op (op x0 x1) x1)) x1) x1)).trans ((e137 x0 x0 x1) : (op (d2 (op x0 (op (op x0 x1) x1)) x1) x1) = x0))
  have e158 : ∀ (x0 x1 : M), (d3 (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((e155 (op (d2 x0 x1) x1) x1) : (d3 (op (d2 x0 x1) x1) x1) = (op (op (d2 x0 x1) x1) (op (op (op (d2 x0 x1) x1) x1) x1))).trans ((e154 (op (d2 x0 x1) x1) x1 x0) : (op (op (d2 x0 x1) x1) (op (op (op (d2 x0 x1) x1) x1) x1)) = x0))
  have e177 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((e6 (d2 (d3 x0 x1) x1) x1).symm : (d2 (d3 x0 x1) x1) = (i1 (op (d2 (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e157 x0 x1)) : (i1 (op (d2 (d3 x0 x1) x1) x1) x1) = (i1 x0 x1)))
  have e186 : ∀ (x0 x1 : M), (d3 x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 h x0)) (e5 x0 x0).symm) : (d3 x0 x0) = (d3 (op (i1 x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 (op h x0) x0)) (e105 x1 x0).symm) : (d3 (op (i1 x0 x0) x0) x0) = (d3 (op (d2 (i1 x1 (d1 x1 x0)) x0) x0) x0))).trans ((e158 (i1 x1 (d1 x1 x0)) x0) : (d3 (op (d2 (i1 x1 (d1 x1 x0)) x0) x0) x0) = (i1 x1 (d1 x1 x0))))
  have e272 : ∀ (x0 x1 : M), (op (d3 x0 x0) x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e186 x0 x0)) : (op (d3 x0 x0) x1) = (op (i1 x0 (d1 x0 x0)) x1)).trans ((e41 x0 x0 x1) : (op (i1 x0 (d1 x0 x0)) x1) = (d2 x1 x0)))
  have e315 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d2 x0 x1) x1) h)) (e5 x2 x1).symm) : (op (op (d2 x0 x1) x1) x2) = (op (op (d2 x0 x1) x1) (op (i1 x2 x1) x1))).trans ((e140 x0 x1 (i1 x2 x1)) : (op (op (d2 x0 x1) x1) (op (i1 x2 x1) x1)) = x0))
  have e336 : ∀ (x1 x2 x3 : M), (op (d2 (op x3 x2) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (d2 h x1) x1), (e315 h x1 x2)⟩) (op (d2 (op x3 x2) x1) x1) x3 (e315 (op x3 x2) x1 x2)
  obtain ⟨d4, e337⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (d2 x0 x0) x0) := ⟨fun x0 => (op (d2 x0 x0) x0), fun x0 => rfl⟩
  have e339 : ∀ (x0 x1 : M), (op (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e337 x0)) : (op (d4 x0) x1) = (op (op (d2 x0 x0) x0) x1)).trans ((e315 x0 x0 x1) : (op (op (d2 x0 x0) x0) x1) = x0))
  have e340 : ∀ (x0 x1 : M), (d4 (op x0 x1)) = x0 := fun x0 x1 => (((e337 (op x0 x1)) : (d4 (op x0 x1)) = (op (d2 (op x0 x1) (op x0 x1)) (op x0 x1))).trans ((e336 (op x0 x1) x1 x0) : (op (d2 (op x0 x1) (op x0 x1)) (op x0 x1)) = x0))
  have e358 : ∀ (x0 x1 : M), (i1 x0 x1) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e339 x0 x1).symm) : (i1 x0 x1) = (i1 (op (d4 x0) x1) x1)).trans ((e6 (d4 x0) x1) : (i1 (op (d4 x0) x1) x1) = (d4 x0)))
  have e362 : ∀ (x0 x1 : M), (d3 (d4 x0) x1) = x0 := fun x0 x1 => (((e156 (d4 x0) x1).symm : (d3 (d4 x0) x1) = (op (d4 x0) (op (op (d4 x0) x1) x1))).trans ((e339 x0 (op (op (d4 x0) x1) x1)) : (op (d4 x0) (op (op (d4 x0) x1) x1)) = x0))
  have e371 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e340 x0 x2).symm) : (op x0 x1) = (op (d4 (op x0 x2)) x1)).trans ((e339 (op x0 x2) x1) : (op (d4 (op x0 x2)) x1) = (op x0 x2)))
  have e409 : ∀ (x0 x1 : M), (d2 x0 x1) = (d4 (d4 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e362 x0 x1).symm) : (d2 x0 x1) = (d2 (d3 (d4 x0) x1) x1)).trans ((e177 (d4 x0) x1) : (d2 (d3 (d4 x0) x1) x1) = (i1 (d4 x0) x1))).trans ((e358 (d4 x0) x1) : (i1 (d4 x0) x1) = (d4 (d4 x0))))
  have e427 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x2 x1) := fun x0 x1 x2 => ((((e272 x1 x0).symm : (d2 x0 x1) = (op (d3 x1 x1) x0)).trans ((e371 (d3 x1 x1) x0 x2) : (op (d3 x1 x1) x0) = (op (d3 x1 x1) x2))).trans ((e272 x1 x2) : (op (d3 x1 x1) x2) = (d2 x2 x1)))
  have e433 : ∀ (x0 x1 : M), (d1 (d4 (d4 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e409 x0 x1).symm) : (d1 (d4 (d4 x0)) x1) = (d1 (d2 x0 x1) x1)).trans ((e27 x0 x1) : (d1 (d2 x0 x1) x1) = x0))
  have e449 : ∀ (x0 x1 : M), (d4 (d4 x0)) = (d4 (d4 x1)) := fun x0 x1 => ((((e409 x0 x0).symm : (d4 (d4 x0)) = (d2 x0 x0)).trans ((e427 x0 x0 x1) : (d2 x0 x0) = (d2 x1 x0))).trans ((e409 x1 x0) : (d2 x1 x0) = (d4 (d4 x1))))
  have e452 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e433 x0 x0).symm : x0 = (d1 (d4 (d4 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e449 x1 x0).symm) : (d1 (d4 (d4 x0)) x0) = (d1 (d4 (d4 x1)) x0))).trans ((e433 x1 x0) : (d1 (d4 (d4 x1)) x0) = x1))
  intro ua ub
  exact (e452 ua ua).symm.trans (e452 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x1 x1)) (op (op x0 x1) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

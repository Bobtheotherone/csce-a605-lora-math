import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x1 x1)) (op (op x0 x1) (op (op (op x1 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x1 x1)) (op (op x0 x1) (op (op (op x1 x2) x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x0)) (op (op x1 x0) (op (op (op x0 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op x0 x0)) (op (op x1 x0) (op (op (op x0 x2) x0) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op c910 c910)) (op (op c900 c910) (op (op (op c910 c900) c910) c910)))).trans ((congrArg (fun (h : M) => (op (op c910 (op c910 c910)) (op h (op (op (op c910 c900) c910) c910)))) s2_4) : (op (op c910 (op c910 c910)) (op (op c900 c910) (op (op (op c910 c900) c910) c910))) = (op (op c910 (op c910 c910)) (op (op c901 c910) (op (op (op c910 c900) c910) c910))))).trans ((s2_3 c910 c901 c900) : (op (op c910 (op c910 c910)) (op (op c901 c910) (op (op (op c910 c900) c910) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x0)) (op (op x1 x0) (op (op (op x0 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op x0 x0)) (op (op x1 x0) (op (op (op x0 x2) x0) x0))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (op x0 x0)) x3) x0) (op (op (op x0 x2) x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 (op x0 x0)) h)) (fun (h : M) => ⟨(op (op h x0) (op (op (op x0 x2) x0) x0)), (e4 x0 h x2)⟩) (op (op (op (op x0 (op x0 x0)) x3) x0) (op (op (op x0 x2) x0) x0)) x3 (e4 x0 (op (op x0 (op x0 x0)) x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op (op (op x1 x0) x1) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op (op x1 x0) x1) x1)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x0)) h)) (e10 x1 x0)) : (op (op x0 (op x0 x0)) (d1 x1 x0)) = (op (op x0 (op x0 x0)) (op (op x1 x0) (op (op (op x0 x1) x0) x0)))).trans ((e4 x0 x1 x1) : (op (op x0 (op x0 x0)) (op (op x1 x0) (op (op (op x0 x1) x0) x0))) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op (op x0 (op x0 x0)) x1) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 (op x0 x0)) x1) x0) : (d1 (op (op x0 (op x0 x0)) x1) x0) = (op (op (op (op x0 (op x0 x0)) x1) x0) (op (op (op x0 (op (op x0 (op x0 x0)) x1)) x0) x0))).trans ((e9 x0 (op (op x0 (op x0 x0)) x1) x1) : (op (op (op (op x0 (op x0 x0)) x1) x0) (op (op (op x0 (op (op x0 (op x0 x0)) x1)) x0) x0)) = x1))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x0)) x1) x0) (op (op (op x0 x2) x0) x0)) = x1 := fun x0 x1 x2 => ((e9 x0 x2 x1) : (op (op (op (op x0 (op x0 x0)) x1) x0) (op (op (op x0 x2) x0) x0)) = x1)
  have e22 : ∀ (x0 x1 : M), (op x0 (op x0 x0)) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e6 (op x0 (op x0 x0)) (d1 x1 x0)).symm : (op x0 (op x0 x0)) = (i1 (op (op x0 (op x0 x0)) (d1 x1 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e12 x0 x1)) : (i1 (op (op x0 (op x0 x0)) (d1 x1 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  obtain ⟨d2, e25⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x1)) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 x1)) x0), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) x1) = (d2 x1 x0) := fun x0 x1 => ((e25 x1 x0).symm : (op (op x0 (op x0 x0)) x1) = (d2 x1 x0))
  have e27 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e25 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (op x1 (op x1 x1)) x0) x1)).trans ((e13 x1 x0) : (d1 (op (op x1 (op x1 x1)) x0) x1) = x0))
  have e32 : ∀ (x0 x1 : M), (op x0 (op x0 x0)) = (i1 (d2 x1 x0) x1) := fun x0 x1 => (((e6 (op x0 (op x0 x0)) x1).symm : (op x0 (op x0 x0)) = (i1 (op (op x0 (op x0 x0)) x1) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e26 x0 x1)) : (i1 (op (op x0 (op x0 x0)) x1) x1) = (i1 (d2 x1 x0) x1)))
  have e50 : ∀ (x0 x1 x2 : M), (op (i1 (d2 x0 x1) x0) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e32 x1 x0).symm) : (op (i1 (d2 x0 x1) x0) x2) = (op (op x1 (op x1 x1)) x2)).trans ((e26 x1 x2) : (op (op x1 (op x1 x1)) x2) = (d2 x2 x1)))
  have e72 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) x1) (op (op (op x1 x2) x1) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (op (op (op x1 x2) x1) x1))) (e26 x1 x0).symm) : (op (op (d2 x0 x1) x1) (op (op (op x1 x2) x1) x1)) = (op (op (op (op x1 (op x1 x1)) x0) x1) (op (op (op x1 x2) x1) x1))).trans ((e14 x1 x0 x2) : (op (op (op (op x1 (op x1 x1)) x0) x1) (op (op (op x1 x2) x1) x1)) = x0))
  have e73 : ∀ (x1 x2 x3 : M), (op (d2 (op x3 (op (op (op x1 x2) x1) x1)) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op (op (op x1 x2) x1) x1))) (fun (h : M) => ⟨(op (d2 h x1) x1), (e72 h x1 x2)⟩) (op (d2 (op x3 (op (op (op x1 x2) x1) x1)) x1) x1) x3 (e72 (op x3 (op (op (op x1 x2) x1) x1)) x1 x2)
  have e74 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 (op (op (op x1 x2) x1) x1)) x1) x1) = x0 := fun x0 x1 x2 => ((e73 x1 x2 x0) : (op (d2 (op x0 (op (op (op x1 x2) x1) x1)) x1) x1) = x0)
  have e79 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) (op (d2 x1 x1) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (d2 x0 x1) x1) (op h x1))) (e26 x1 x1).symm) : (op (op (d2 x0 x1) x1) (op (d2 x1 x1) x1)) = (op (op (d2 x0 x1) x1) (op (op (op x1 (op x1 x1)) x1) x1))).trans ((e72 x0 x1 (op x1 x1)) : (op (op (d2 x0 x1) x1) (op (op (op x1 (op x1 x1)) x1) x1)) = x0))
  obtain ⟨d3, e87⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (op (op x1 x0) x1) x1)) := ⟨fun x0 x1 => (op x0 (op (op (op x1 x0) x1) x1)), fun x0 x1 => rfl⟩
  have e89 : ∀ (x0 x1 : M), (op (d2 (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 h x1) x1)) (e87 x0 x1)) : (op (d2 (d3 x0 x1) x1) x1) = (op (d2 (op x0 (op (op (op x1 x0) x1) x1)) x1) x1)).trans ((e74 x0 x1 x0) : (op (d2 (op x0 (op (op (op x1 x0) x1) x1)) x1) x1) = x0))
  have e108 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((e6 (d2 (d3 x0 x1) x1) x1).symm : (d2 (d3 x0 x1) x1) = (i1 (op (d2 (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e89 x0 x1)) : (i1 (op (d2 (d3 x0 x1) x1) x1) x1) = (i1 x0 x1)))
  have e111 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x2) x1) x1)) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (op (op x1 x2) x1) x1))) (e89 x0 x1).symm) : (op x0 (op (op (op x1 x2) x1) x1)) = (op (op (d2 (d3 x0 x1) x1) x1) (op (op (op x1 x2) x1) x1))).trans ((e72 (d3 x0 x1) x1 x2) : (op (op (d2 (d3 x0 x1) x1) x1) (op (op (op x1 x2) x1) x1)) = (d3 x0 x1)))
  have e199 : ∀ (x0 x1 : M), (op x0 (op (d2 x1 x1) x1)) = (d3 x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (op (d2 x1 x1) x1))) (e5 x0 x1).symm) : (op x0 (op (d2 x1 x1) x1)) = (op (op (i1 x0 x1) x1) (op (d2 x1 x1) x1))).trans ((congrArg (fun (h : M) => (op (op h x1) (op (d2 x1 x1) x1))) (e108 x0 x1).symm) : (op (op (i1 x0 x1) x1) (op (d2 x1 x1) x1)) = (op (op (d2 (d3 x0 x1) x1) x1) (op (d2 x1 x1) x1)))).trans ((e79 (d3 x0 x1) x1) : (op (op (d2 (d3 x0 x1) x1) x1) (op (d2 x1 x1) x1)) = (d3 x0 x1)))
  have e203 : ∀ (x0 x1 : M), (d3 (i1 x0 (op (d2 x1 x1) x1)) x1) = x0 := fun x0 x1 => (((e199 (i1 x0 (op (d2 x1 x1) x1)) x1).symm : (d3 (i1 x0 (op (d2 x1 x1) x1)) x1) = (op (i1 x0 (op (d2 x1 x1) x1)) (op (d2 x1 x1) x1))).trans ((e5 x0 (op (d2 x1 x1) x1)) : (op (i1 x0 (op (d2 x1 x1) x1)) (op (d2 x1 x1) x1)) = x0))
  obtain ⟨d4, e218⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (i1 x0 (op (d2 x1 x1) x1)) := ⟨fun x0 x1 => (i1 x0 (op (d2 x1 x1) x1)), fun x0 x1 => rfl⟩
  have e220 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e218 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (i1 x0 (op (d2 x1 x1) x1)) x1)).trans ((e203 x0 x1) : (d3 (i1 x0 (op (d2 x1 x1) x1)) x1) = x0))
  have e225 : ∀ (x0 x1 : M), (i1 (d4 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((e108 (d4 x0 x1) x1).symm : (i1 (d4 x0 x1) x1) = (d2 (d3 (d4 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e220 x0 x1)) : (d2 (d3 (d4 x0 x1) x1) x1) = (d2 x0 x1)))
  have e235 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e225 x0 x1).symm) : (op (d2 x0 x1) x1) = (op (i1 (d4 x0 x1) x1) x1)).trans ((e5 (d4 x0 x1) x1) : (op (i1 (d4 x0 x1) x1) x1) = (d4 x0 x1)))
  have e243 : ∀ (x0 x1 : M), (op x0 (d4 x1 x1)) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e235 x1 x1).symm) : (op x0 (d4 x1 x1)) = (op x0 (op (d2 x1 x1) x1))).trans ((e199 x0 x1) : (op x0 (op (d2 x1 x1) x1)) = (d3 x0 x1)))
  have e255 : ∀ (x0 x1 x2 : M), (d2 (d4 x0 x0) x1) = (d3 (i1 (d2 x2 x1) x2) x0) := fun x0 x1 x2 => (((e50 x2 x1 (d4 x0 x0)).symm : (d2 (d4 x0 x0) x1) = (op (i1 (d2 x2 x1) x2) (d4 x0 x0))).trans ((e243 (i1 (d2 x2 x1) x2) x0) : (op (i1 (d2 x2 x1) x2) (d4 x0 x0)) = (d3 (i1 (d2 x2 x1) x2) x0)))
  have e273 : ∀ (x0 x1 x2 : M), (d3 (i1 x0 (op (op (op x1 x2) x1) x1)) x1) = x0 := fun x0 x1 x2 => (((e111 (i1 x0 (op (op (op x1 x2) x1) x1)) x1 x2).symm : (d3 (i1 x0 (op (op (op x1 x2) x1) x1)) x1) = (op (i1 x0 (op (op (op x1 x2) x1) x1)) (op (op (op x1 x2) x1) x1))).trans ((e5 x0 (op (op (op x1 x2) x1) x1)) : (op (i1 x0 (op (op (op x1 x2) x1) x1)) (op (op (op x1 x2) x1) x1)) = x0))
  have e533 : ∀ (x0 x1 x2 : M), (d4 x0 x0) = (d1 (d3 (i1 (d2 x1 x2) x1) x0) x2) := fun x0 x1 x2 => (((e27 (d4 x0 x0) x2).symm : (d4 x0 x0) = (d1 (d2 (d4 x0 x0) x2) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e255 x0 x2 x1)) : (d1 (d2 (d4 x0 x0) x2) x2) = (d1 (d3 (i1 (d2 x1 x2) x1) x0) x2)))
  have e807 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (d4 x0 x0) := fun x0 x1 => ((((e27 (op (op (op x0 x1) x0) x0) x0).symm : (op (op (op x0 x1) x0) x0) = (d1 (d2 (op (op (op x0 x1) x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e273 (d2 (op (op (op x0 x1) x0) x0) x0) x0 x1).symm) : (d1 (d2 (op (op (op x0 x1) x0) x0) x0) x0) = (d1 (d3 (i1 (d2 (op (op (op x0 x1) x0) x0) x0) (op (op (op x0 x1) x0) x0)) x0) x0))).trans ((e533 x0 (op (op (op x0 x1) x0) x0) x0).symm : (d1 (d3 (i1 (d2 (op (op (op x0 x1) x0) x0) x0) (op (op (op x0 x1) x0) x0)) x0) x0) = (d4 x0 x0)))
  have e811 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d2 x0 x0) := fun x0 x1 => ((((e6 (op (op x0 x1) x0) x0).symm : (op (op x0 x1) x0) = (i1 (op (op (op x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e807 x0 x1)) : (i1 (op (op (op x0 x1) x0) x0) x0) = (i1 (d4 x0 x0) x0))).trans ((e225 x0 x0) : (i1 (d4 x0 x0) x0) = (d2 x0 x0)))
  have e825 : ∀ (x0 x1 : M), (op x0 x1) = (i1 (d2 x0 x0) x0) := fun x0 x1 => (((e6 (op x0 x1) x0).symm : (op x0 x1) = (i1 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e811 x0 x1)) : (i1 (op (op x0 x1) x0) x0) = (i1 (d2 x0 x0) x0)))
  have e838 : ∀ (x0 x1 : M), (i1 (i1 (d2 x0 x0) x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e825 x0 x1).symm) : (i1 (i1 (d2 x0 x0) x0) x1) = (i1 (op x0 x1) x1)).trans ((e6 x0 x1) : (i1 (op x0 x1) x1) = x0))
  have e892 : ∀ (x0 x1 : M), (i1 (d2 x0 x0) x0) = x1 := fun x0 x1 => ((((e825 x0 (op x0 x0)).symm : (i1 (d2 x0 x0) x0) = (op x0 (op x0 x0))).trans ((e22 x0 (i1 (d2 x1 x1) x1)) : (op x0 (op x0 x0)) = (i1 (i1 (d2 x1 x1) x1) (d1 (i1 (d2 x1 x1) x1) x0)))).trans ((e838 x1 (d1 (i1 (d2 x1 x1) x1) x0)) : (i1 (i1 (d2 x1 x1) x1) (d1 (i1 (d2 x1 x1) x1) x0)) = x1))
  intro ua ub
  exact (e892 ua ua).symm.trans (e892 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x1 x1)) (op (op x0 x1) (op (op (op x1 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

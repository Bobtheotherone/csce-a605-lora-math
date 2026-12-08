import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op x2 x1))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op x2 x1))) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op (op x1 x1) (op x1 x1)) (op x2 x0))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op (op x1 x1) (op x1 x1)) (op x2 x0))) x0) x0) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c900 c900 c900).symm : c900 = (op (op (op c900 (op (op (op c900 c900) (op c900 c900)) (op c900 c900))) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op (op h (op c900 c900)) (op c900 c900))) c900) c900)) s2_4) : (op (op (op c900 (op (op (op c900 c900) (op c900 c900)) (op c900 c900))) c900) c900) = (op (op (op c900 (op (op (op c901 c901) (op c900 c900)) (op c900 c900))) c900) c900))).trans ((congrArg (fun (h : M) => (op (op (op c900 (op (op (op c901 c901) h) (op c900 c900))) c900) c900)) s2_4) : (op (op (op c900 (op (op (op c901 c901) (op c900 c900)) (op c900 c900))) c900) c900) = (op (op (op c900 (op (op (op c901 c901) (op c901 c901)) (op c900 c900))) c900) c900))).trans ((s2_3 c900 c901 c900) : (op (op (op c900 (op (op (op c901 c901) (op c901 c901)) (op c900 c900))) c900) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op (op x1 x1) (op x1 x1)) (op x2 x0))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op (op x1 x1) (op x1 x1)) (op x2 x0))) x0) x0) = x1)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e15 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op (op (op x3 x0) (op x3 x0)) (op (op x3 x0) (op x3 x0))) (op x2 x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op (op h h) (op h h)) (op x2 x0))) x0), (e6 x0 h x2)⟩) (op (op x0 (op (op (op (op x3 x0) (op x3 x0)) (op (op x3 x0) (op x3 x0))) (op x2 x0))) x0) x3 (e6 x0 (op x3 x0) x2)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op x0 x1))) x1) := ⟨fun x0 x1 => (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op x0 x1))) x1), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e16 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op x0 x1))) x1) x1)).trans ((e6 x1 x0 x0) : (op (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op x0 x1))) x1) x1) = x0))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e16 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) x1))) x1)).trans ((e15 x1 (op x0 x1) x0) : (op (op x1 (op (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) x1))) x1) = x0))
  have e27 : ∀ (x0 x2 x3 : M), (op (op (op (op (op (op x0 x3) x0) x0) (op (op (op x0 x3) x0) x0)) (op (op (op (op x0 x3) x0) x0) (op (op (op x0 x3) x0) x0))) (op x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (op (op h h) (op h h)) (op x2 x0)), (e6 x0 h x2)⟩) (op (op (op (op (op (op x0 x3) x0) x0) (op (op (op x0 x3) x0) x0)) (op (op (op (op x0 x3) x0) x0) (op (op (op x0 x3) x0) x0))) (op x2 x0)) x3 (e6 x0 (op (op (op x0 x3) x0) x0) x2)
  obtain ⟨d3, e28⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x0 x0) (op x0 x0)) (op x0 x1)) := ⟨fun x0 x1 => (op (op (op x0 x0) (op x0 x0)) (op x0 x1)), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op (op (op x0 x0) (op x0 x0)) (op x0 x1)) = (d3 x0 x1) := fun x0 x1 => ((e28 x0 x1).symm : (op (op (op x0 x0) (op x0 x0)) (op x0 x1)) = (d3 x0 x1))
  have e30 : ∀ (x0 x1 : M), (op (op (op x0 (d3 x1 x0)) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e28 x1 x0)) : (op (op (op x0 (d3 x1 x0)) x0) x0) = (op (op (op x0 (op (op (op x1 x1) (op x1 x1)) (op x1 x0))) x0) x0)).trans ((e6 x0 x1 x1) : (op (op (op x0 (op (op (op x1 x1) (op x1 x1)) (op x1 x0))) x0) x0) = x1))
  have e31 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x0) x0) x0) = x1 := fun x0 x1 => (((e28 (op (op (op x0 x1) x0) x0) x0) : (d3 (op (op (op x0 x1) x0) x0) x0) = (op (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0))) (op (op (op (op x0 x1) x0) x0) x0))).trans ((e27 x0 (op (op (op x0 x1) x0) x0) x1) : (op (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0))) (op (op (op (op x0 x1) x0) x0) x0)) = x1))
  have e58 : ∀ (x0 x2 : M), (op x0 (d3 (op (op x2 x0) x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d3 h x0)), (e30 x0 h)⟩) (op x0 (d3 (op (op x2 x0) x0) x0)) x2 (e30 x0 (op (op x2 x0) x0))
  have e59 : ∀ (x0 x1 : M), (op x0 (d3 (op (op x1 x0) x0) x0)) = x1 := fun x0 x1 => ((e58 x0 x1) : (op x0 (d3 (op (op x1 x0) x0) x0)) = x1)
  have e65 : ∀ (x0 x2 : M), (op (op (op x0 (d3 x2 x0)) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op (op (op x0 h) x0) x0), (e31 x0 h)⟩) (op (op (op x0 (d3 x2 x0)) x0) x0) x2 (e31 x0 (d3 x2 x0))
  obtain ⟨d4, e66⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x1 x0) x1) x1) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) x1), fun x0 x1 => rfl⟩
  have e69 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e66 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op (op x1 (d3 x0 x1)) x1) x1)).trans ((e65 x1 x0) : (op (op (op x1 (d3 x0 x1)) x1) x1) = x0))
  have e72 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x0 x0)) (op x1 x2)) = (d3 x0 x2) := fun x0 x1 x2 => (((e31 x2 (op (op (op x0 x0) (op x0 x0)) (op x1 x2))).symm : (op (op (op x0 x0) (op x0 x0)) (op x1 x2)) = (d3 (op (op (op x2 (op (op (op x0 x0) (op x0 x0)) (op x1 x2))) x2) x2) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e6 x2 x0 x1)) : (d3 (op (op (op x2 (op (op (op x0 x0) (op x0 x0)) (op x1 x2))) x2) x2) x2) = (d3 x0 x2)))
  have e100 : ∀ (x0 x1 : M), (d1 x0 (d3 (op (op x0 x1) x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op (op x0 x1) x1) x1))) (e59 x1 x0).symm) : (d1 x0 (d3 (op (op x0 x1) x1) x1)) = (d1 (op x1 (d3 (op (op x0 x1) x1) x1)) (d3 (op (op x0 x1) x1) x1))).trans ((e19 x1 (d3 (op (op x0 x1) x1) x1)) : (d1 (op x1 (d3 (op (op x0 x1) x1) x1)) (d3 (op (op x0 x1) x1) x1)) = x1))
  have e106 : ∀ (x0 x1 : M), (op (op x0 x0) (op (i1 x0) x1)) = (d3 (i1 x0) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 h) (op (i1 x0) x1))) (e7 x0).symm) : (op (op x0 x0) (op (i1 x0) x1)) = (op (op x0 (op (i1 x0) (i1 x0))) (op (i1 x0) x1))).trans ((congrArg (fun (h : M) => (op (op h (op (i1 x0) (i1 x0))) (op (i1 x0) x1))) (e7 x0).symm) : (op (op x0 (op (i1 x0) (i1 x0))) (op (i1 x0) x1)) = (op (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0))) (op (i1 x0) x1)))).trans ((e29 (i1 x0) x1) : (op (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0))) (op (i1 x0) x1)) = (d3 (i1 x0) x1)))
  have e145 : ∀ (x0 x2 : M), (d3 (op (op x0 (d1 x0 x2)) (d1 x0 x2)) (d1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d3 (op (op x0 h) h) h), (e100 x0 h)⟩) (d3 (op (op x0 (d1 x0 x2)) (d1 x0 x2)) (d1 x0 x2)) x2 (e100 x0 (d1 x0 x2))
  obtain ⟨d5, e146⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op (op x1 x0) x0) x0) := ⟨fun x0 x1 => (d3 (op (op x1 x0) x0) x0), fun x0 x1 => rfl⟩
  have e148 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e146 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op (op x0 x1) x1) x1))).trans ((e100 x0 x1) : (d1 x0 (d3 (op (op x0 x1) x1) x1)) = x1))
  have e149 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e146 (d1 x0 x1) x0) : (d5 (d1 x0 x1) x0) = (d3 (op (op x0 (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1))).trans ((e145 x0 x1) : (d3 (op (op x0 (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1)) = x1))
  have e156 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e148 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d1 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e18 x1 (d5 x0 x1)) : (op (d1 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e159 : ∀ (x0 x1 : M), (d5 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (op x0 x1))) (e19 x0 x1).symm) : (d5 x0 (op x0 x1)) = (d5 (d1 (op x0 x1) x1) (op x0 x1))).trans ((e149 (op x0 x1) x1) : (d5 (d1 (op x0 x1) x1) (op x0 x1)) = x1))
  have e293 : ∀ (x0 x1 : M), (d3 (i1 x0) (d5 (i1 x0) x1)) = (op (op x0 x0) x1) := fun x0 x1 => (((e106 x0 (d5 (i1 x0) x1)).symm : (d3 (i1 x0) (d5 (i1 x0) x1)) = (op (op x0 x0) (op (i1 x0) (d5 (i1 x0) x1)))).trans ((congrArg (fun (h : M) => (op (op x0 x0) h)) (e156 (i1 x0) x1)) : (op (op x0 x0) (op (i1 x0) (d5 (i1 x0) x1))) = (op (op x0 x0) x1)))
  have e337 : ∀ (x0 x1 : M), (d4 (op (op x0 x0) x1) (d5 (i1 x0) x1)) = (i1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d5 (i1 x0) x1))) (e293 x0 x1).symm) : (d4 (op (op x0 x0) x1) (d5 (i1 x0) x1)) = (d4 (d3 (i1 x0) (d5 (i1 x0) x1)) (d5 (i1 x0) x1))).trans ((e69 (i1 x0) (d5 (i1 x0) x1)) : (d4 (d3 (i1 x0) (d5 (i1 x0) x1)) (d5 (i1 x0) x1)) = (i1 x0)))
  have e350 : ∀ (x0 x1 : M), (d4 x0 (d5 (i1 x1) (d5 (op x1 x1) x0))) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d5 (i1 x1) (d5 (op x1 x1) x0)))) (e156 (op x1 x1) x0).symm) : (d4 x0 (d5 (i1 x1) (d5 (op x1 x1) x0))) = (d4 (op (op x1 x1) (d5 (op x1 x1) x0)) (d5 (i1 x1) (d5 (op x1 x1) x0)))).trans ((e337 x1 (d5 (op x1 x1) x0)) : (d4 (op (op x1 x1) (d5 (op x1 x1) x0)) (d5 (i1 x1) (d5 (op x1 x1) x0))) = (i1 x1)))
  have e419 : ∀ (x0 x1 x2 : M), (d4 (d3 x0 x1) (d5 x0 (op x2 x1))) = x0 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d4 (d3 x0 x1) (d5 h (op x2 x1)))) (e8 x0).symm) : (d4 (d3 x0 x1) (d5 x0 (op x2 x1))) = (d4 (d3 x0 x1) (d5 (i1 (op x0 x0)) (op x2 x1)))).trans ((congrArg (fun (h : M) => (d4 h (d5 (i1 (op x0 x0)) (op x2 x1)))) (e72 x0 x2 x1).symm) : (d4 (d3 x0 x1) (d5 (i1 (op x0 x0)) (op x2 x1))) = (d4 (op (op (op x0 x0) (op x0 x0)) (op x2 x1)) (d5 (i1 (op x0 x0)) (op x2 x1))))).trans ((e337 (op x0 x0) (op x2 x1)) : (d4 (op (op (op x0 x0) (op x0 x0)) (op x2 x1)) (d5 (i1 (op x0 x0)) (op x2 x1))) = (i1 (op x0 x0)))).trans ((e8 x0) : (i1 (op x0 x0)) = x0))
  have e427 : ∀ (x0 x1 x2 : M), (d4 (d3 x0 x1) (d5 x0 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 (d3 x0 x1) (d5 x0 h))) (e18 x2 x1).symm) : (d4 (d3 x0 x1) (d5 x0 x2)) = (d4 (d3 x0 x1) (d5 x0 (op (d1 x2 x1) x1)))).trans ((e419 x0 x1 (d1 x2 x1)) : (d4 (d3 x0 x1) (d5 x0 (op (d1 x2 x1) x1))) = x0))
  have e456 : ∀ (x0 x1 x2 : M), (d4 (d3 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 (d3 x0 x1) h)) (e159 x0 x2).symm) : (d4 (d3 x0 x1) x2) = (d4 (d3 x0 x1) (d5 x0 (op x0 x2)))).trans ((e427 x0 x1 (op x0 x2)) : (d4 (d3 x0 x1) (d5 x0 (op x0 x2))) = x0))
  have e495 : ∀ (x0 x1 : M), (i1 x0) = x1 := fun x0 x1 => (((e350 (d3 x1 x0) x0).symm : (i1 x0) = (d4 (d3 x1 x0) (d5 (i1 x0) (d5 (op x0 x0) (d3 x1 x0))))).trans ((e456 x1 x0 (d5 (i1 x0) (d5 (op x0 x0) (d3 x1 x0)))) : (d4 (d3 x1 x0) (d5 (i1 x0) (d5 (op x0 x0) (d3 x1 x0)))) = x1))
  intro ua ub
  exact (e495 ua ua).symm.trans (e495 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op x2 x1))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op (op x0 (op x2 x3)) x1) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op (op x0 (op x2 x3)) x1) (op x0 x0)) x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op (op x1 (op x2 x3)) x0) (op x1 x1)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op (op (op x1 (op x2 x3)) x0) (op x1 x1)) x0))) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 x2)) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op h x0) (op x2 x2)) x0)))) (s2_3 x2 x1 x0 x0).symm) : (op x0 (op x0 (op (op (op x1 x0) (op x2 x2)) x0))) = (op x0 (op x0 (op (op (op (op x2 (op x2 (op (op (op (op x1 (op x0 x0)) x2) (op x1 x1)) x2))) x0) (op x2 x2)) x0)))).trans ((s2_3 x0 x2 x2 (op (op (op (op x1 (op x0 x0)) x2) (op x1 x1)) x2)) : (op x0 (op x0 (op (op (op (op x2 (op x2 (op (op (op (op x1 (op x0 x0)) x2) (op x1 x1)) x2))) x0) (op x2 x2)) x0))) = x2))
    have s2_9 : c900 = c901 := ((((s2_6 c900 c900 c900).symm : c900 = (op c900 (op c900 (op (op (op c900 c900) (op c900 c900)) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op (op (op c900 c900) h) c900)))) s2_4) : (op c900 (op c900 (op (op (op c900 c900) (op c900 c900)) c900))) = (op c900 (op c900 (op (op (op c900 c900) (op c901 c901)) c900))))).trans ((s2_6 c900 c900 c901) : (op c900 (op c900 (op (op (op c900 c900) (op c901 c901)) c900))) = c901))
    exact (s2_9 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op (op x1 (op x2 x3)) x0) (op x1 x1)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op (op (op x1 (op x2 x3)) x0) (op x1 x1)) x0))) = x1)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e15 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op (op (op (op x0 x4) (op x2 x3)) x0) (op (op x0 x4) (op x0 x4))) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op (op (op h (op x2 x3)) x0) (op h h)) x0)), (e6 x0 h x2 x3)⟩) (op x0 (op (op (op (op (op x0 x4) (op x2 x3)) x0) (op (op x0 x4) (op x0 x4))) x0)) x4 (e6 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op (op x0 (op x0 x0)) x1) (op x0 x0)) x1)) := ⟨fun x0 x1 => (op x1 (op (op (op (op x0 (op x0 x0)) x1) (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e16 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op (op (op x1 (op x1 x1)) x0) (op x1 x1)) x0)))).trans ((e6 x0 x1 x1 x1) : (op x0 (op x0 (op (op (op (op x1 (op x1 x1)) x0) (op x1 x1)) x0))) = x1))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e16 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0) (op (op x0 x1) (op x0 x1))) x0))).trans ((e15 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0) (op (op x0 x1) (op x0 x1))) x0)) = x1))
  have e27 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op x0 (op x0 (op x4 x0))) (op x2 x3)) x0) (op (op x0 (op x0 (op x4 x0))) (op x0 (op x0 (op x4 x0))))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(op (op (op h (op x2 x3)) x0) (op h h)), (e6 x0 h x2 x3)⟩) (op (op (op (op x0 (op x0 (op x4 x0))) (op x2 x3)) x0) (op (op x0 (op x0 (op x4 x0))) (op x0 (op x0 (op x4 x0))))) x4 (e6 x0 (op x0 (op x0 (op x4 x0))) x2 x3)
  obtain ⟨d3, e28⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x0 (op x0 x0)) x1) (op x0 x0)) := ⟨fun x0 x1 => (op (op (op x0 (op x0 x0)) x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op (op (op x0 (op x0 x0)) x1) (op x0 x0)) = (d3 x0 x1) := fun x0 x1 => ((e28 x0 x1).symm : (op (op (op x0 (op x0 x0)) x1) (op x0 x0)) = (d3 x0 x1))
  have e30 : ∀ (x0 x1 : M), (op x0 (op x0 (op (d3 x1 x0) x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e28 x1 x0)) : (op x0 (op x0 (op (d3 x1 x0) x0))) = (op x0 (op x0 (op (op (op (op x1 (op x1 x1)) x0) (op x1 x1)) x0)))).trans ((e6 x0 x1 x1 x1) : (op x0 (op x0 (op (op (op (op x1 (op x1 x1)) x0) (op x1 x1)) x0))) = x1))
  have e31 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 (op x1 x0))) x0) = x1 := fun x0 x1 => (((e28 (op x0 (op x0 (op x1 x0))) x0) : (d3 (op x0 (op x0 (op x1 x0))) x0) = (op (op (op (op x0 (op x0 (op x1 x0))) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) x0) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))))).trans ((e27 x0 (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))) x1) : (op (op (op (op x0 (op x0 (op x1 x0))) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) x0) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) = x1))
  have e37 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 x2)) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op h x0) (op x2 x2)) x0)))) (e6 x2 x1 x0 x0).symm) : (op x0 (op x0 (op (op (op x1 x0) (op x2 x2)) x0))) = (op x0 (op x0 (op (op (op (op x2 (op x2 (op (op (op (op x1 (op x0 x0)) x2) (op x1 x1)) x2))) x0) (op x2 x2)) x0)))).trans ((e6 x0 x2 x2 (op (op (op (op x1 (op x0 x0)) x2) (op x1 x1)) x2)) : (op x0 (op x0 (op (op (op (op x2 (op x2 (op (op (op (op x1 (op x0 x0)) x2) (op x1 x1)) x2))) x0) (op x2 x2)) x0))) = x2))
  have e58 : ∀ (x0 x2 : M), (op (d3 (op x0 (op x0 x2)) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d3 h x0) x0), (e30 x0 h)⟩) (op (d3 (op x0 (op x0 x2)) x0) x0) x2 (e30 x0 (op x0 (op x0 x2)))
  have e59 : ∀ (x0 x1 : M), (op (d3 (op x0 (op x0 x1)) x0) x0) = x1 := fun x0 x1 => ((e58 x0 x1) : (op (d3 (op x0 (op x0 x1)) x0) x0) = x1)
  have e65 : ∀ (x0 x2 : M), (op x0 (op x0 (op (d3 x2 x0) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op x0 (op x0 (op h x0))), (e31 x0 h)⟩) (op x0 (op x0 (op (d3 x2 x0) x0))) x2 (e31 x0 (d3 x2 x0))
  obtain ⟨d4, e66⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (op x0 x1))) := ⟨fun x0 x1 => (op x1 (op x1 (op x0 x1))), fun x0 x1 => rfl⟩
  have e67 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = (d4 x1 x0) := fun x0 x1 => ((e66 x1 x0).symm : (op x0 (op x0 (op x1 x0))) = (d4 x1 x0))
  have e69 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e66 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op x1 (op x1 (op (d3 x0 x1) x1)))).trans ((e65 x1 x0) : (op x1 (op x1 (op (d3 x0 x1) x1))) = x0))
  have e86 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 (d4 x1 x0) x0) := fun x0 x1 => (((e19 x0 (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (d1 (op x0 (op x0 (op x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e67 x0 x1)) : (d1 (op x0 (op x0 (op x1 x0))) x0) = (d1 (d4 x1 x0) x0)))
  have e100 : ∀ (x0 x1 : M), (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op x1 (op x1 x0)) x1))) (e59 x1 x0).symm) : (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = (d1 (op (d3 (op x1 (op x1 x0)) x1) x1) (d3 (op x1 (op x1 x0)) x1))).trans ((e19 (d3 (op x1 (op x1 x0)) x1) x1) : (d1 (op (d3 (op x1 (op x1 x0)) x1) x1) (d3 (op x1 (op x1 x0)) x1)) = x1))
  have e106 : ∀ (x0 x1 : M), (op (op (op (i1 x0) x0) x1) x0) = (d3 (i1 x0) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op (i1 x0) x0) x1) h)) (e7 x0).symm) : (op (op (op (i1 x0) x0) x1) x0) = (op (op (op (i1 x0) x0) x1) (op (i1 x0) (i1 x0)))).trans ((congrArg (fun (h : M) => (op (op (op (i1 x0) h) x1) (op (i1 x0) (i1 x0)))) (e7 x0).symm) : (op (op (op (i1 x0) x0) x1) (op (i1 x0) (i1 x0))) = (op (op (op (i1 x0) (op (i1 x0) (i1 x0))) x1) (op (i1 x0) (i1 x0))))).trans ((e29 (i1 x0) x1) : (op (op (op (i1 x0) (op (i1 x0) (i1 x0))) x1) (op (i1 x0) (i1 x0))) = (d3 (i1 x0) x1)))
  have e137 : ∀ (x0 x2 : M), (d3 (op (d1 x0 x2) (op (d1 x0 x2) x0)) (d1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d3 (op h (op h x0)) h), (e100 x0 h)⟩) (d3 (op (d1 x0 x2) (op (d1 x0 x2) x0)) (d1 x0 x2)) x2 (e100 x0 (d1 x0 x2))
  obtain ⟨d5, e138⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op x0 (op x0 x1)) x0) := ⟨fun x0 x1 => (d3 (op x0 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e139 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = (d5 x0 x1) := fun x0 x1 => ((e138 x0 x1).symm : (d3 (op x0 (op x0 x1)) x0) = (d5 x0 x1))
  have e140 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e138 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op x1 (op x1 x0)) x1))).trans ((e100 x0 x1) : (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = x1))
  have e141 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e138 (d1 x0 x1) x0) : (d5 (d1 x0 x1) x0) = (d3 (op (d1 x0 x1) (op (d1 x0 x1) x0)) (d1 x0 x1))).trans ((e137 x0 x1) : (d3 (op (d1 x0 x1) (op (d1 x0 x1) x0)) (d1 x0 x1)) = x1))
  have e146 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e140 x1 x0).symm) : (op (d5 x0 x1) x0) = (op (d5 x0 x1) (d1 x1 (d5 x0 x1)))).trans ((e18 (d5 x0 x1) x1) : (op (d5 x0 x1) (d1 x1 (d5 x0 x1))) = x1))
  have e149 : ∀ (x0 x1 : M), (d5 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (op x1 x0))) (e19 x1 x0).symm) : (d5 x0 (op x1 x0)) = (d5 (d1 (op x1 x0) x1) (op x1 x0))).trans ((e141 (op x1 x0) x1) : (d5 (d1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e156 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d4 (d5 x0 x1) x0) := fun x0 x1 => (((e69 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d4 (d3 (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e139 x0 x1)) : (d4 (d3 (op x0 (op x0 x1)) x0) x0) = (d4 (d5 x0 x1) x0)))
  have e190 : ∀ (x0 : M), (d1 (d4 x0 x0) x0) = (d4 (d5 x0 x0) x0) := fun x0 => (((e86 x0 x0).symm : (d1 (d4 x0 x0) x0) = (op x0 (op x0 x0))).trans ((e156 x0 x0) : (op x0 (op x0 x0)) = (d4 (d5 x0 x0) x0)))
  have e245 : ∀ (x0 x1 : M), (d3 (i1 x0) (d1 x1 (op (i1 x0) x0))) = (op x1 x0) := fun x0 x1 => (((e106 x0 (d1 x1 (op (i1 x0) x0))).symm : (d3 (i1 x0) (d1 x1 (op (i1 x0) x0))) = (op (op (op (i1 x0) x0) (d1 x1 (op (i1 x0) x0))) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e18 (op (i1 x0) x0) x1)) : (op (op (op (i1 x0) x0) (d1 x1 (op (i1 x0) x0))) x0) = (op x1 x0)))
  have e251 : ∀ (x0 x1 : M), (op (op (i1 x0) x0) x1) = (d5 x0 (d3 (i1 x0) x1)) := fun x0 x1 => (((e149 x0 (op (op (i1 x0) x0) x1)).symm : (op (op (i1 x0) x0) x1) = (d5 x0 (op (op (op (i1 x0) x0) x1) x0))).trans ((congrArg (fun (h : M) => (d5 x0 h)) (e106 x0 x1)) : (d5 x0 (op (op (op (i1 x0) x0) x1) x0)) = (d5 x0 (d3 (i1 x0) x1))))
  have e290 : ∀ (x0 x1 : M), (d1 (d5 x0 (d3 (i1 x0) x1)) (op (i1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op (i1 x0) x0))) (e251 x0 x1).symm) : (d1 (d5 x0 (d3 (i1 x0) x1)) (op (i1 x0) x0)) = (d1 (op (op (i1 x0) x0) x1) (op (i1 x0) x0))).trans ((e19 (op (i1 x0) x0) x1) : (d1 (op (op (i1 x0) x0) x1) (op (i1 x0) x0)) = x1))
  have e319 : ∀ (x0 x2 : M), (d5 x0 (d3 (i1 x0) (d1 x2 (op (i1 x0) x0)))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 h (op (i1 x0) x0))) (fun (h : M) => ⟨(d5 x0 (d3 (i1 x0) h)), (e290 x0 h)⟩) (d5 x0 (d3 (i1 x0) (d1 x2 (op (i1 x0) x0)))) x2 (e290 x0 (d1 x2 (op (i1 x0) x0)))
  obtain ⟨d6, e320⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d5 x1 (d3 (i1 x1) x0)) := ⟨fun x0 x1 => (d5 x1 (d3 (i1 x1) x0)), fun x0 x1 => rfl⟩
  have e322 : ∀ (x0 x1 : M), (d1 (d6 x0 x1) (op (i1 x1) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op (i1 x1) x1))) (e320 x0 x1)) : (d1 (d6 x0 x1) (op (i1 x1) x1)) = (d1 (d5 x1 (d3 (i1 x1) x0)) (op (i1 x1) x1))).trans ((e290 x1 x0) : (d1 (d5 x1 (d3 (i1 x1) x0)) (op (i1 x1) x1)) = x0))
  have e323 : ∀ (x0 x1 : M), (d6 (d1 x0 (op (i1 x1) x1)) x1) = x0 := fun x0 x1 => (((e320 (d1 x0 (op (i1 x1) x1)) x1) : (d6 (d1 x0 (op (i1 x1) x1)) x1) = (d5 x1 (d3 (i1 x1) (d1 x0 (op (i1 x1) x1))))).trans ((e319 x1 x0) : (d5 x1 (d3 (i1 x1) (d1 x0 (op (i1 x1) x1)))) = x0))
  have e338 : ∀ (x0 x1 : M), (op (d6 x0 x1) x1) = (d3 (i1 x1) x0) := fun x0 x1 => (((e245 x1 (d6 x0 x1)).symm : (op (d6 x0 x1) x1) = (d3 (i1 x1) (d1 (d6 x0 x1) (op (i1 x1) x1)))).trans ((congrArg (fun (h : M) => (d3 (i1 x1) h)) (e322 x0 x1)) : (d3 (i1 x1) (d1 (d6 x0 x1) (op (i1 x1) x1))) = (d3 (i1 x1) x0)))
  have e340 : ∀ (x1 x2 : M), (d1 (d6 x2 x1) (op (i1 x1) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d6 h x1)) (fun (h : M) => ⟨(d1 h (op (i1 x1) x1)), (e323 h x1)⟩) (d1 (d6 x2 x1) (op (i1 x1) x1)) x2 (e323 (d6 x2 x1) x1)
  obtain ⟨d7, e341⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (d1 x0 (op (i1 x1) x1)) := ⟨fun x0 x1 => (d1 x0 (op (i1 x1) x1)), fun x0 x1 => rfl⟩
  have e343 : ∀ (x0 x1 : M), (d6 (d7 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h x1)) (e341 x0 x1)) : (d6 (d7 x0 x1) x1) = (d6 (d1 x0 (op (i1 x1) x1)) x1)).trans ((e323 x0 x1) : (d6 (d1 x0 (op (i1 x1) x1)) x1) = x0))
  have e344 : ∀ (x0 x1 : M), (d7 (d6 x0 x1) x1) = x0 := fun x0 x1 => (((e341 (d6 x0 x1) x1) : (d7 (d6 x0 x1) x1) = (d1 (d6 x0 x1) (op (i1 x1) x1))).trans ((e340 x1 x0) : (d1 (d6 x0 x1) (op (i1 x1) x1)) = x0))
  have e345 : ∀ (x0 x1 : M), (d6 (d1 x0 (d4 (d5 x1 x1) x1)) (op x1 x1)) = x0 := fun x0 x1 => (((((congrArg (fun (h : M) => (d6 (d1 x0 h) (op x1 x1))) (e190 x1).symm) : (d6 (d1 x0 (d4 (d5 x1 x1) x1)) (op x1 x1)) = (d6 (d1 x0 (d1 (d4 x1 x1) x1)) (op x1 x1))).trans ((congrArg (fun (h : M) => (d6 (d1 x0 h) (op x1 x1))) (e86 x1 x1).symm) : (d6 (d1 x0 (d1 (d4 x1 x1) x1)) (op x1 x1)) = (d6 (d1 x0 (op x1 (op x1 x1))) (op x1 x1)))).trans ((congrArg (fun (h : M) => (d6 (d1 x0 (op h (op x1 x1))) (op x1 x1))) (e8 x1).symm) : (d6 (d1 x0 (op x1 (op x1 x1))) (op x1 x1)) = (d6 (d1 x0 (op (i1 (op x1 x1)) (op x1 x1))) (op x1 x1)))).trans ((e323 x0 (op x1 x1)) : (d6 (d1 x0 (op (i1 (op x1 x1)) (op x1 x1))) (op x1 x1)) = x0))
  have e392 : ∀ (x0 x1 : M), (d3 (i1 x0) (d7 x1 x0)) = (op x1 x0) := fun x0 x1 => (((e338 (d7 x1 x0) x0).symm : (d3 (i1 x0) (d7 x1 x0)) = (op (d6 (d7 x1 x0) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e343 x1 x0)) : (op (d6 (d7 x1 x0) x0) x0) = (op x1 x0)))
  have e420 : ∀ (x0 x1 : M), (d4 (op x0 x1) (d7 x0 x1)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d7 x0 x1))) (e392 x1 x0).symm) : (d4 (op x0 x1) (d7 x0 x1)) = (d4 (d3 (i1 x1) (d7 x0 x1)) (d7 x0 x1))).trans ((e69 (i1 x1) (d7 x0 x1)) : (d4 (d3 (i1 x1) (d7 x0 x1)) (d7 x0 x1)) = (i1 x1)))
  have e434 : ∀ (x0 x1 : M), (d4 x0 (d7 (d5 x1 x0) x1)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d7 (d5 x1 x0) x1))) (e146 x1 x0).symm) : (d4 x0 (d7 (d5 x1 x0) x1)) = (d4 (op (d5 x1 x0) x1) (d7 (d5 x1 x0) x1))).trans ((e420 (d5 x1 x0) x1) : (d4 (op (d5 x1 x0) x1) (d7 (d5 x1 x0) x1)) = (i1 x1)))
  obtain ⟨d8, e584⟩ : ∃ d8 : M → M → M, ∀ (x0 x1 : M), (d8 x0 x1) = (d1 x0 (d4 (d5 x1 x1) x1)) := ⟨fun x0 x1 => (d1 x0 (d4 (d5 x1 x1) x1)), fun x0 x1 => rfl⟩
  have e586 : ∀ (x0 x1 : M), (d6 (d8 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h (op x1 x1))) (e584 x0 x1)) : (d6 (d8 x0 x1) (op x1 x1)) = (d6 (d1 x0 (d4 (d5 x1 x1) x1)) (op x1 x1))).trans ((e345 x0 x1) : (d6 (d1 x0 (d4 (d5 x1 x1) x1)) (op x1 x1)) = x0))
  have e600 : ∀ (x0 x1 : M), (d7 x0 (op x1 x1)) = (d8 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d7 h (op x1 x1))) (e586 x0 x1).symm) : (d7 x0 (op x1 x1)) = (d7 (d6 (d8 x0 x1) (op x1 x1)) (op x1 x1))).trans ((e344 (d8 x0 x1) (op x1 x1)) : (d7 (d6 (d8 x0 x1) (op x1 x1)) (op x1 x1)) = (d8 x0 x1)))
  have e602 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d3 x1 (d8 x0 x1)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (op x1 x1))) (e586 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d6 (d8 x0 x1) (op x1 x1)) (op x1 x1))).trans ((e338 (d8 x0 x1) (op x1 x1)) : (op (d6 (d8 x0 x1) (op x1 x1)) (op x1 x1)) = (d3 (i1 (op x1 x1)) (d8 x0 x1)))).trans ((congrArg (fun (h : M) => (d3 h (d8 x0 x1))) (e8 x1)) : (d3 (i1 (op x1 x1)) (d8 x0 x1)) = (d3 x1 (d8 x0 x1))))
  have e647 : ∀ (x0 x1 : M), (d4 x0 (d8 (d5 (op x1 x1) x0) x1)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d4 x0 h)) (e600 (d5 (op x1 x1) x0) x1).symm) : (d4 x0 (d8 (d5 (op x1 x1) x0) x1)) = (d4 x0 (d7 (d5 (op x1 x1) x0) (op x1 x1)))).trans ((e434 x0 (op x1 x1)) : (d4 x0 (d7 (d5 (op x1 x1) x0) (op x1 x1))) = (i1 (op x1 x1)))).trans ((e8 x1) : (i1 (op x1 x1)) = x1))
  have e787 : ∀ (x0 x2 : M), (d8 (d5 (op (d4 x0 x2) (d4 x0 x2)) x0) (d4 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(d8 (d5 (op h h) x0) h), (e647 x0 h)⟩) (d8 (d5 (op (d4 x0 x2) (d4 x0 x2)) x0) (d4 x0 x2)) x2 (e647 x0 (d4 x0 x2))
  obtain ⟨d10, e788⟩ : ∃ d10 : M → M → M, ∀ (x0 x1 : M), (d10 x0 x1) = (d8 (d5 (op x0 x0) x1) x0) := ⟨fun x0 x1 => (d8 (d5 (op x0 x0) x1) x0), fun x0 x1 => rfl⟩
  have e791 : ∀ (x0 x1 : M), (d10 (d4 x0 x1) x0) = x1 := fun x0 x1 => (((e788 (d4 x0 x1) x0) : (d10 (d4 x0 x1) x0) = (d8 (d5 (op (d4 x0 x1) (d4 x0 x1)) x0) (d4 x0 x1))).trans ((e787 x0 x1) : (d8 (d5 (op (d4 x0 x1) (d4 x0 x1)) x0) (d4 x0 x1)) = x1))
  have e812 : ∀ (x0 x1 : M), (d10 x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d10 h (d3 x0 x1))) (e69 x0 x1).symm) : (d10 x0 (d3 x0 x1)) = (d10 (d4 (d3 x0 x1) x1) (d3 x0 x1))).trans ((e791 (d3 x0 x1) x1) : (d10 (d4 (d3 x0 x1) x1) (d3 x0 x1)) = x1))
  have e4513 : ∀ (x0 x1 x2 : M), (d4 (d3 x0 (d8 (op x1 x2) x0)) x2) = x0 := fun x0 x1 x2 => (((((e18 x2 (d4 (d3 x0 (d8 (op x1 x2) x0)) x2)).symm : (d4 (d3 x0 (d8 (op x1 x2) x0)) x2) = (op x2 (d1 (d4 (d3 x0 (d8 (op x1 x2) x0)) x2) x2))).trans ((congrArg (fun (h : M) => (op x2 h)) (e86 x2 (d3 x0 (d8 (op x1 x2) x0))).symm) : (op x2 (d1 (d4 (d3 x0 (d8 (op x1 x2) x0)) x2) x2)) = (op x2 (op x2 (op (d3 x0 (d8 (op x1 x2) x0)) x2))))).trans ((congrArg (fun (h : M) => (op x2 (op x2 (op h x2)))) (e602 (op x1 x2) x0).symm) : (op x2 (op x2 (op (d3 x0 (d8 (op x1 x2) x0)) x2))) = (op x2 (op x2 (op (op (op x1 x2) (op x0 x0)) x2))))).trans ((e37 x2 x1 x0) : (op x2 (op x2 (op (op (op x1 x2) (op x0 x0)) x2))) = x0))
  have e4532 : ∀ (x0 x1 x2 : M), (d8 (op x0 x1) x2) = x1 := fun x0 x1 x2 => ((((e812 x2 (d8 (op x0 x1) x2)).symm : (d8 (op x0 x1) x2) = (d10 x2 (d3 x2 (d8 (op x0 x1) x2)))).trans ((congrArg (fun (h : M) => (d10 h (d3 x2 (d8 (op x0 x1) x2)))) (e4513 x2 x0 x1).symm) : (d10 x2 (d3 x2 (d8 (op x0 x1) x2))) = (d10 (d4 (d3 x2 (d8 (op x0 x1) x2)) x1) (d3 x2 (d8 (op x0 x1) x2))))).trans ((e791 (d3 x2 (d8 (op x0 x1) x2)) x1) : (d10 (d4 (d3 x2 (d8 (op x0 x1) x2)) x1) (d3 x2 (d8 (op x0 x1) x2))) = x1))
  have e4557 : ∀ (x0 x1 x2 : M), (d8 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d8 h x1)) (e146 x2 x0).symm) : (d8 x0 x1) = (d8 (op (d5 x2 x0) x2) x1)).trans ((e4532 (d5 x2 x0) x2 x1) : (d8 (op (d5 x2 x0) x2) x1) = x2))
  intro ua ub
  exact (e4557 ua ua ua).symm.trans (e4557 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op (op x0 (op x2 x3)) x1) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

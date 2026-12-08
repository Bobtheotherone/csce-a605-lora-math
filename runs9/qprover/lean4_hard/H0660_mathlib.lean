import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op (op x2 x3) x2))) x1) (op x1 x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op (op x2 x3) x2))) x1) (op x1 x2)) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op (op x2 x3) x2))) x0) (op x0 x2)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op (op x2 x3) x2))) x0) (op x0 x2)) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op c900 (op (op c900 c900) (op (op c900 c900) c900))) c900) (op c900 c900))).trans ((congrArg (fun (h : M) => (op (op (op c900 (op h (op (op c900 c900) c900))) c900) (op c900 c900))) s2_4) : (op (op (op c900 (op (op c900 c900) (op (op c900 c900) c900))) c900) (op c900 c900)) = (op (op (op c900 (op (op c901 c901) (op (op c900 c900) c900))) c900) (op c900 c900)))).trans ((s2_3 c900 c901 c900 c900) : (op (op (op c900 (op (op c901 c901) (op (op c900 c900) c900))) c900) (op c900 c900)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op (op x2 x3) x2))) x0) (op x0 x2)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op (op x2 x3) x2))) x0) (op x0 x2)) = x1)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  obtain ⟨d1, e13⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x0) (op (op x1 x2) x1)) := ⟨fun x0 x1 x2 => (op (op x0 x0) (op (op x1 x2) x1)), fun x0 x1 x2 => rfl⟩
  have e14 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 x2) x1)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e13 x0 x1 x2).symm : (op (op x0 x0) (op (op x1 x2) x1)) = (d1 x0 x1 x2))
  have e23 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x1)) = (d1 (i1 x0) x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (op x1 x2) x1))) (e7 x0).symm) : (op x0 (op (op x1 x2) x1)) = (op (op (i1 x0) (i1 x0)) (op (op x1 x2) x1))).trans ((e14 (i1 x0) x1 x2) : (op (op (i1 x0) (i1 x0)) (op (op x1 x2) x1)) = (d1 (i1 x0) x1 x2)))
  have e42 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (d1 x1 x2 x3)) x0) (op x0 x2)) = x1 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op (op x0 (d1 h x2 x3)) x0) (op x0 x2))) (e8 x1).symm) : (op (op (op x0 (d1 x1 x2 x3)) x0) (op x0 x2)) = (op (op (op x0 (d1 (i1 (op x1 x1)) x2 x3)) x0) (op x0 x2))).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) (op x0 x2))) (e23 (op x1 x1) x2 x3).symm) : (op (op (op x0 (d1 (i1 (op x1 x1)) x2 x3)) x0) (op x0 x2)) = (op (op (op x0 (op (op x1 x1) (op (op x2 x3) x2))) x0) (op x0 x2)))).trans ((e6 x0 x1 x2 x3) : (op (op (op x0 (op (op x1 x1) (op (op x2 x3) x2))) x0) (op x0 x2)) = x1))
  have e43 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (d1 (op x4 (op x0 x2)) x2 x3)) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x0 x2))) (fun (h : M) => ⟨(op (op x0 (d1 h x2 x3)) x0), (e42 x0 h x2 x3)⟩) (op (op x0 (d1 (op x4 (op x0 x2)) x2 x3)) x0) x4 (e42 x0 (op x4 (op x0 x2)) x2 x3)
  obtain ⟨d2, e44⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op x1 (d1 x0 x2 x0)) x1) := ⟨fun x0 x1 x2 => (op (op x1 (d1 x0 x2 x0)) x1), fun x0 x1 x2 => rfl⟩
  have e45 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x2 x1)) x0) = (d2 x1 x0 x2) := fun x0 x1 x2 => ((e44 x1 x0 x2).symm : (op (op x0 (d1 x1 x2 x1)) x0) = (d2 x1 x0 x2))
  have e46 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e44 x0 x1 x2)) : (op (d2 x0 x1 x2) (op x1 x2)) = (op (op (op x1 (d1 x0 x2 x0)) x1) (op x1 x2))).trans ((e42 x1 x0 x2 x0) : (op (op (op x1 (d1 x0 x2 x0)) x1) (op x1 x2)) = x0))
  have e47 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => (((e44 (op x0 (op x1 x2)) x1 x2) : (d2 (op x0 (op x1 x2)) x1 x2) = (op (op x1 (d1 (op x0 (op x1 x2)) x2 (op x0 (op x1 x2)))) x1)).trans ((e43 x1 x2 (op x0 (op x1 x2)) x0) : (op (op x1 (d1 (op x0 (op x1 x2)) x2 (op x0 (op x1 x2)))) x1) = x0))
  have e49 : ∀ (x0 x2 x3 x4 : M), (op x0 (d1 (op (op x4 x0) (op x0 x2)) x2 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) (op x0 x2))) (fun (h : M) => ⟨(op x0 (d1 h x2 x3)), (e42 x0 h x2 x3)⟩) (op x0 (d1 (op (op x4 x0) (op x0 x2)) x2 x3)) x4 (e42 x0 (op (op x4 x0) (op x0 x2)) x2 x3)
  have e50 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 (op (op x1 x0) (op x0 x2)) x2 x3)) = x1 := fun x0 x1 x2 x3 => ((e49 x0 x2 x3 x1) : (op x0 (d1 (op (op x1 x0) (op x0 x2)) x2 x3)) = x1)
  have e51 : ∀ (x0 x2 x3 x4 : M), (d1 (op (op (op x0 x4) x0) (op x0 x2)) x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) (op x0 x2))) (fun (h : M) => ⟨(d1 h x2 x3), (e42 x0 h x2 x3)⟩) (d1 (op (op (op x0 x4) x0) (op x0 x2)) x2 x3) x4 (e42 x0 (op (op (op x0 x4) x0) (op x0 x2)) x2 x3)
  have e52 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 x1) x0) (op x0 x2)) x2 x3) = x1 := fun x0 x1 x2 x3 => ((e51 x0 x2 x3 x1) : (d1 (op (op (op x0 x1) x0) (op x0 x2)) x2 x3) = x1)
  have e65 : ∀ (x0 x1 : M), (op (d2 x0 (i1 x1) (i1 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 (i1 x1) (i1 x1)) h)) (e7 x1).symm) : (op (d2 x0 (i1 x1) (i1 x1)) x1) = (op (d2 x0 (i1 x1) (i1 x1)) (op (i1 x1) (i1 x1)))).trans ((e46 x0 (i1 x1) (i1 x1)) : (op (d2 x0 (i1 x1) (i1 x1)) (op (i1 x1) (i1 x1))) = x0))
  have e77 : ∀ (x0 x1 x2 : M), (d2 (d1 (i1 x0) x1 x2) (op x1 x2) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x1 x2) x1)) (e23 x0 x1 x2).symm) : (d2 (d1 (i1 x0) x1 x2) (op x1 x2) x1) = (d2 (op x0 (op (op x1 x2) x1)) (op x1 x2) x1)).trans ((e47 x0 (op x1 x2) x1) : (d2 (op x0 (op (op x1 x2) x1)) (op x1 x2) x1) = x0))
  have e155 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e42 x0 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (op x0 (d1 x0 x1 x3)) x0) (op x0 x1)) x1 x2)).trans ((e52 x0 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (op x0 (d1 x0 x1 x3)) x0) (op x0 x1)) x1 x2) = (d1 x0 x1 x3)))
  have e180 : ∀ (x1 x2 : M), (d2 (op x2 x1) (i1 x1) (i1 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(d2 h (i1 x1) (i1 x1)), (e65 h x1)⟩) (d2 (op x2 x1) (i1 x1) (i1 x1)) x2 (e65 (op x2 x1) x1)
  obtain ⟨d3, e181⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 x0 (i1 x1) (i1 x1)) := ⟨fun x0 x1 => (d2 x0 (i1 x1) (i1 x1)), fun x0 x1 => rfl⟩
  have e183 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e181 x0 x1)) : (op (d3 x0 x1) x1) = (op (d2 x0 (i1 x1) (i1 x1)) x1)).trans ((e65 x0 x1) : (op (d2 x0 (i1 x1) (i1 x1)) x1) = x0))
  have e184 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = x0 := fun x0 x1 => (((e181 (op x0 x1) x1) : (d3 (op x0 x1) x1) = (d2 (op x0 x1) (i1 x1) (i1 x1))).trans ((e180 x1 x0) : (d2 (op x0 x1) (i1 x1) (i1 x1)) = x0))
  have e209 : ∀ (x0 x1 x2 : M), (op (d2 x0 (d3 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 x0 (d3 x1 x2) x2) h)) (e183 x1 x2).symm) : (op (d2 x0 (d3 x1 x2) x2) x1) = (op (d2 x0 (d3 x1 x2) x2) (op (d3 x1 x2) x2))).trans ((e46 x0 (d3 x1 x2) x2) : (op (d2 x0 (d3 x1 x2) x2) (op (d3 x1 x2) x2)) = x0))
  have e210 : ∀ (x0 x1 x2 : M), (d3 x0 (op x1 x2)) = (d2 x0 x1 x2) := fun x0 x1 x2 => (((e47 (d3 x0 (op x1 x2)) x1 x2).symm : (d3 x0 (op x1 x2)) = (d2 (op (d3 x0 (op x1 x2)) (op x1 x2)) x1 x2)).trans ((congrArg (fun (h : M) => (d2 h x1 x2)) (e183 x0 (op x1 x2))) : (d2 (op (d3 x0 (op x1 x2)) (op x1 x2)) x1 x2) = (d2 x0 x1 x2)))
  have e220 : ∀ (x0 : M), (d3 x0 (i1 x0)) = (i1 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h (i1 x0))) (e7 x0).symm) : (d3 x0 (i1 x0)) = (d3 (op (i1 x0) (i1 x0)) (i1 x0))).trans ((e184 (i1 x0) (i1 x0)) : (d3 (op (i1 x0) (i1 x0)) (i1 x0)) = (i1 x0)))
  have e245 : ∀ (x0 x1 x2 : M), (d2 x0 (d3 x1 x2) x2) = (d3 x0 x1) := fun x0 x1 x2 => (((e184 (d2 x0 (d3 x1 x2) x2) x1).symm : (d2 x0 (d3 x1 x2) x2) = (d3 (op (d2 x0 (d3 x1 x2) x2) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e209 x0 x1 x2)) : (d3 (op (d2 x0 (d3 x1 x2) x2) x1) x1) = (d3 x0 x1)))
  have e317 : ∀ (x0 x1 x2 x3 : M), (d2 (d1 (i1 x0) x1 x2) (op x1 x3) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h (op x1 x3) x1)) (e155 (i1 x0) x1 x3 x2).symm) : (d2 (d1 (i1 x0) x1 x2) (op x1 x3) x1) = (d2 (d1 (i1 x0) x1 x3) (op x1 x3) x1)).trans ((e77 x0 x1 x3) : (d2 (d1 (i1 x0) x1 x3) (op x1 x3) x1) = x0))
  have e333 : ∀ (x0 x1 x2 x3 : M), (d2 (d1 (i1 x0) x1 x2) x3 x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 (d1 (i1 x0) x1 x2) h x1)) (e50 x1 x3 x0 x0).symm) : (d2 (d1 (i1 x0) x1 x2) x3 x1) = (d2 (d1 (i1 x0) x1 x2) (op x1 (d1 (op (op x3 x1) (op x1 x0)) x0 x0)) x1)).trans ((e317 x0 x1 x2 (d1 (op (op x3 x1) (op x1 x0)) x0 x0)) : (d2 (d1 (i1 x0) x1 x2) (op x1 (d1 (op (op x3 x1) (op x1 x0)) x0 x0)) x1) = x0))
  have e345 : ∀ (x0 x1 x2 x3 : M), (d3 (d1 (i1 x0) x1 x2) x3) = x0 := fun x0 x1 x2 x3 => (((e245 (d1 (i1 x0) x1 x2) x3 x1).symm : (d3 (d1 (i1 x0) x1 x2) x3) = (d2 (d1 (i1 x0) x1 x2) (d3 x3 x1) x1)).trans ((e333 x0 x1 x2 (d3 x3 x1)) : (d2 (d1 (i1 x0) x1 x2) (d3 x3 x1) x1) = x0))
  have e367 : ∀ (x1 x2 x3 x4 : M), (d1 (i1 (d3 x4 x3)) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d3 h x3)) (fun (h : M) => ⟨(d1 (i1 h) x1 x2), (e345 h x1 x2 x3)⟩) (d1 (i1 (d3 x4 x3)) x1 x2) x4 (e345 (d3 x4 x3) x1 x2 x3)
  obtain ⟨d5, e368⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (d1 (i1 x0) x0 x0) := ⟨fun x0 => (d1 (i1 x0) x0 x0), fun x0 => rfl⟩
  have e369 : ∀ (x0 : M), (d1 (i1 x0) x0 x0) = (d5 x0) := fun x0 => ((e368 x0).symm : (d1 (i1 x0) x0 x0) = (d5 x0))
  have e370 : ∀ (x0 x1 : M), (d3 (d5 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e368 x0)) : (d3 (d5 x0) x1) = (d3 (d1 (i1 x0) x0 x0) x1)).trans ((e345 x0 x0 x0 x1) : (d3 (d1 (i1 x0) x0 x0) x1) = x0))
  have e371 : ∀ (x0 x1 : M), (d5 (d3 x0 x1)) = x0 := fun x0 x1 => (((e368 (d3 x0 x1)) : (d5 (d3 x0 x1)) = (d1 (i1 (d3 x0 x1)) (d3 x0 x1) (d3 x0 x1))).trans ((e367 (d3 x0 x1) (d3 x0 x1) x1 x0) : (d1 (i1 (d3 x0 x1)) (d3 x0 x1) (d3 x0 x1)) = x0))
  have e377 : ∀ (x0 x1 x2 : M), (i1 (d1 (i1 x0) x1 x2)) = x0 := fun x0 x1 x2 => (((e220 (d1 (i1 x0) x1 x2)).symm : (i1 (d1 (i1 x0) x1 x2)) = (d3 (d1 (i1 x0) x1 x2) (i1 (d1 (i1 x0) x1 x2)))).trans ((e345 x0 x1 x2 (i1 (d1 (i1 x0) x1 x2))) : (d3 (d1 (i1 x0) x1 x2) (i1 (d1 (i1 x0) x1 x2))) = x0))
  have e384 : ∀ (x0 x1 : M), (op x0 x1) = (d5 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e370 x0 x1).symm) : (op x0 x1) = (op (d3 (d5 x0) x1) x1)).trans ((e183 (d5 x0) x1) : (op (d3 (d5 x0) x1) x1) = (d5 x0)))
  have e386 : ∀ (x0 x1 x2 : M), (d2 (d5 x0) x1 x2) = x0 := fun x0 x1 x2 => (((e210 (d5 x0) x1 x2).symm : (d2 (d5 x0) x1 x2) = (d3 (d5 x0) (op x1 x2))).trans ((e370 x0 (op x1 x2)) : (d3 (d5 x0) (op x1 x2)) = x0))
  have e389 : ∀ (x0 : M), (d5 (i1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d5 h)) (e220 x0).symm) : (d5 (i1 x0)) = (d5 (d3 x0 (i1 x0)))).trans ((e371 x0 (i1 x0)) : (d5 (d3 x0 (i1 x0))) = x0))
  have e419 : ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (i1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e389 x0).symm) : (d2 x0 x1 x2) = (d2 (d5 (i1 x0)) x1 x2)).trans ((e386 (i1 x0) x1 x2) : (d2 (d5 (i1 x0)) x1 x2) = (i1 x0)))
  have e422 : ∀ (x1 x2 x3 : M), (d1 (i1 (i1 x3)) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(d1 (i1 h) x1 x2), (e377 h x1 x2)⟩) (d1 (i1 (i1 x3)) x1 x2) x3 (e377 (i1 x3) x1 x2)
  obtain ⟨d6, e423⟩ : ∃ d6 : M → M, ∀ (x0 : M), (d6 x0) = (d1 (i1 x0) x0 x0) := ⟨fun x0 => (d1 (i1 x0) x0 x0), fun x0 => rfl⟩
  have e424 : ∀ (x0 : M), (d5 x0) = (d6 x0) := fun x0 => (((e369 x0).symm : (d5 x0) = (d1 (i1 x0) x0 x0)).trans ((e423 x0).symm : (d1 (i1 x0) x0 x0) = (d6 x0)))
  have e425 : ∀ (x0 : M), (i1 (d6 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e423 x0)) : (i1 (d6 x0)) = (i1 (d1 (i1 x0) x0 x0))).trans ((e377 x0 x0 x0) : (i1 (d1 (i1 x0) x0 x0)) = x0))
  have e426 : ∀ (x0 : M), (d6 (i1 x0)) = x0 := fun x0 => (((e423 (i1 x0)) : (d6 (i1 x0)) = (d1 (i1 (i1 x0)) (i1 x0) (i1 x0))).trans ((e422 (i1 x0) (i1 x0) x0) : (d1 (i1 (i1 x0)) (i1 x0) (i1 x0)) = x0))
  have e438 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2)) = (d6 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (d1 h x1 x2))) (e425 x0).symm) : (i1 (d1 x0 x1 x2)) = (i1 (d1 (i1 (d6 x0)) x1 x2))).trans ((e377 (d6 x0) x1 x2) : (i1 (d1 (i1 (d6 x0)) x1 x2)) = (d6 x0)))
  have e460 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d6 (d6 x0)) := fun x0 x1 x2 => (((e426 (d1 x0 x1 x2)).symm : (d1 x0 x1 x2) = (d6 (i1 (d1 x0 x1 x2)))).trans ((congrArg (fun (h : M) => (d6 h)) (e438 x0 x1 x2)) : (d6 (i1 (d1 x0 x1 x2))) = (d6 (d6 x0))))
  have e465 : ∀ (x0 x1 : M), (i1 x0) = (d6 (d6 x1)) := fun x0 x1 => ((((((((e419 x0 x1 x0).symm : (i1 x0) = (d2 x0 x1 x0)).trans ((e45 x1 x0 x0).symm : (d2 x0 x1 x0) = (op (op x1 (d1 x0 x0 x0)) x1))).trans ((congrArg (fun (h : M) => (op (op x1 h) x1)) (e460 x0 x0 x0)) : (op (op x1 (d1 x0 x0 x0)) x1) = (op (op x1 (d6 (d6 x0))) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e384 x1 (d6 (d6 x0)))) : (op (op x1 (d6 (d6 x0))) x1) = (op (d5 x1) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e424 x1)) : (op (d5 x1) x1) = (op (d6 x1) x1))).trans ((e384 (d6 x1) x1) : (op (d6 x1) x1) = (d5 (d6 x1)))).trans ((e424 (d6 x1)) : (d5 (d6 x1)) = (d6 (d6 x1))))
  have e466 : ∀ (x0 x1 : M), (d6 (d6 x0)) = x1 := fun x0 x1 => (((e465 (d6 x1) x0).symm : (d6 (d6 x0)) = (i1 (d6 x1))).trans ((e425 x1) : (i1 (d6 x1)) = x1))
  intro ua ub
  exact (e466 ua ua).symm.trans (e466 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op (op x2 x3) x2))) x1) (op x1 x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

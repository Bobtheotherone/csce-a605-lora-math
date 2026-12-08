import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op x2 x3))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op x2 x3))) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op (op x1 x1) (op x1 x1)) (op x2 x3))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op (op x1 x1) (op x1 x1)) (op x2 x3))) x0) x0) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op c900 (op (op (op c900 c900) (op c900 c900)) (op c900 c900))) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op (op h (op c900 c900)) (op c900 c900))) c900) c900)) s2_4) : (op (op (op c900 (op (op (op c900 c900) (op c900 c900)) (op c900 c900))) c900) c900) = (op (op (op c900 (op (op (op c901 c901) (op c900 c900)) (op c900 c900))) c900) c900))).trans ((congrArg (fun (h : M) => (op (op (op c900 (op (op (op c901 c901) h) (op c900 c900))) c900) c900)) s2_4) : (op (op (op c900 (op (op (op c901 c901) (op c900 c900)) (op c900 c900))) c900) c900) = (op (op (op c900 (op (op (op c901 c901) (op c901 c901)) (op c900 c900))) c900) c900))).trans ((s2_3 c900 c901 c900 c900) : (op (op (op c900 (op (op (op c901 c901) (op c901 c901)) (op c900 c900))) c900) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op (op x1 x1) (op x1 x1)) (op x2 x3))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op (op x1 x1) (op x1 x1)) (op x2 x3))) x0) x0) = x1)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e15 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op (op (op x4 x0) (op x4 x0)) (op (op x4 x0) (op x4 x0))) (op x2 x3))) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op (op h h) (op h h)) (op x2 x3))) x0), (e6 x0 h x2 x3)⟩) (op (op x0 (op (op (op (op x4 x0) (op x4 x0)) (op (op x4 x0) (op x4 x0))) (op x2 x3))) x0) x4 (e6 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op x0 x0))) x1) := ⟨fun x0 x1 => (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op x0 x0))) x1), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e16 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op x0 x0))) x1) x1)).trans ((e6 x1 x0 x0 x0) : (op (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op x0 x0))) x1) x1) = x0))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e16 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) (op x0 x1)))) x1)).trans ((e15 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) (op x0 x1)))) x1) = x0))
  have e21 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op (op (op (op x4 x0) x0) (op (op x4 x0) x0)) (op (op (op x4 x0) x0) (op (op x4 x0) x0))) (op x2 x3))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (op (op (op h h) (op h h)) (op x2 x3))), (e6 x0 h x2 x3)⟩) (op x0 (op (op (op (op (op x4 x0) x0) (op (op x4 x0) x0)) (op (op (op x4 x0) x0) (op (op x4 x0) x0))) (op x2 x3))) x4 (e6 x0 (op (op x4 x0) x0) x2 x3)
  obtain ⟨d2, e22⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (op (op x0 x0) (op x0 x0)) (op x0 x0))) := ⟨fun x0 x1 => (op x1 (op (op (op x0 x0) (op x0 x0)) (op x0 x0))), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e22 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op x1 (op (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op (op x0 x1) x1) (op (op x0 x1) x1))) (op (op (op x0 x1) x1) (op (op x0 x1) x1))))).trans ((e21 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op x1 (op (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op (op x0 x1) x1) (op (op x0 x1) x1))) (op (op (op x0 x1) x1) (op (op x0 x1) x1)))) = x0))
  have e27 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op (op (op x0 x4) x0) x0) (op (op (op x0 x4) x0) x0)) (op (op (op (op x0 x4) x0) x0) (op (op (op x0 x4) x0) x0))) (op x2 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (op (op h h) (op h h)) (op x2 x3)), (e6 x0 h x2 x3)⟩) (op (op (op (op (op (op x0 x4) x0) x0) (op (op (op x0 x4) x0) x0)) (op (op (op (op x0 x4) x0) x0) (op (op (op x0 x4) x0) x0))) (op x2 x3)) x4 (e6 x0 (op (op (op x0 x4) x0) x0) x2 x3)
  obtain ⟨d3, e28⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) := ⟨fun x0 => (op (op (op x0 x0) (op x0 x0)) (op x0 x0)), fun x0 => rfl⟩
  have e29 : ∀ (x0 : M), (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) = (d3 x0) := fun x0 => ((e28 x0).symm : (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) = (d3 x0))
  have e30 : ∀ (x0 x1 : M), (op (op (op x0 (d3 x1)) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e28 x1)) : (op (op (op x0 (d3 x1)) x0) x0) = (op (op (op x0 (op (op (op x1 x1) (op x1 x1)) (op x1 x1))) x0) x0)).trans ((e6 x0 x1 x1 x1) : (op (op (op x0 (op (op (op x1 x1) (op x1 x1)) (op x1 x1))) x0) x0) = x1))
  have e31 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x0) x0)) = x1 := fun x0 x1 => (((e28 (op (op (op x0 x1) x0) x0)) : (d3 (op (op (op x0 x1) x0) x0)) = (op (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0))) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)))).trans ((e27 x0 (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0) x1) : (op (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0))) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0))) = x1))
  have e55 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e18 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e25 (d1 x0 x1) x1) : (d2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e59 : ∀ (x0 x2 : M), (op x0 (d3 (op (op x2 x0) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d3 h)), (e30 x0 h)⟩) (op x0 (d3 (op (op x2 x0) x0))) x2 (e30 x0 (op (op x2 x0) x0))
  have e60 : ∀ (x0 x1 : M), (op x0 (d3 (op (op x1 x0) x0))) = x1 := fun x0 x1 => ((e59 x0 x1) : (op x0 (d3 (op (op x1 x0) x0))) = x1)
  have e68 : ∀ (x0 x1 : M), (op x0 (d3 x1)) = (d2 x1 x0) := fun x0 x1 => (((e25 (op x0 (d3 x1)) x0).symm : (op x0 (d3 x1)) = (d2 (op (op (op x0 (d3 x1)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e30 x0 x1)) : (d2 (op (op (op x0 (d3 x1)) x0) x0) x0) = (d2 x1 x0)))
  have e78 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x0 x0)) (op x1 x2)) = (d3 x0) := fun x0 x1 x2 => (((e31 x0 (op (op (op x0 x0) (op x0 x0)) (op x1 x2))).symm : (op (op (op x0 x0) (op x0 x0)) (op x1 x2)) = (d3 (op (op (op x0 (op (op (op x0 x0) (op x0 x0)) (op x1 x2))) x0) x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e6 x0 x0 x1 x2)) : (d3 (op (op (op x0 (op (op (op x0 x0) (op x0 x0)) (op x1 x2))) x0) x0)) = (d3 x0)))
  have e115 : ∀ (x0 x1 : M), (d1 x0 (d3 (op (op x0 x1) x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op (op x0 x1) x1)))) (e60 x1 x0).symm) : (d1 x0 (d3 (op (op x0 x1) x1))) = (d1 (op x1 (d3 (op (op x0 x1) x1))) (d3 (op (op x0 x1) x1)))).trans ((e19 x1 (d3 (op (op x0 x1) x1))) : (d1 (op x1 (d3 (op (op x0 x1) x1))) (d3 (op (op x0 x1) x1))) = x1))
  have e121 : ∀ (x0 : M), (op (op x0 x0) x0) = (d3 (i1 x0)) := fun x0 => (((((congrArg (fun (h : M) => (op (op x0 x0) h)) (e7 x0).symm) : (op (op x0 x0) x0) = (op (op x0 x0) (op (i1 x0) (i1 x0)))).trans ((congrArg (fun (h : M) => (op (op x0 h) (op (i1 x0) (i1 x0)))) (e7 x0).symm) : (op (op x0 x0) (op (i1 x0) (i1 x0))) = (op (op x0 (op (i1 x0) (i1 x0))) (op (i1 x0) (i1 x0))))).trans ((congrArg (fun (h : M) => (op (op h (op (i1 x0) (i1 x0))) (op (i1 x0) (i1 x0)))) (e7 x0).symm) : (op (op x0 (op (i1 x0) (i1 x0))) (op (i1 x0) (i1 x0))) = (op (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0))) (op (i1 x0) (i1 x0))))).trans ((e29 (i1 x0)) : (op (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0))) (op (i1 x0) (i1 x0))) = (d3 (i1 x0))))
  have e134 : ∀ (x0 : M), (i1 (d2 x0 (d3 x0))) = (d3 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e68 (d3 x0) x0).symm) : (i1 (d2 x0 (d3 x0))) = (i1 (op (d3 x0) (d3 x0)))).trans ((e8 (d3 x0)) : (i1 (op (d3 x0) (d3 x0))) = (d3 x0)))
  have e171 : ∀ (x0 : M), (d3 (op (d3 (i1 x0)) x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 (op h x0))) (e121 x0).symm) : (d3 (op (d3 (i1 x0)) x0)) = (d3 (op (op (op x0 x0) x0) x0))).trans ((e31 x0 x0) : (d3 (op (op (op x0 x0) x0) x0)) = x0))
  have e184 : ∀ (x0 : M), (i1 (d1 (d3 (i1 x0)) x0)) = x0 := fun x0 => (((((congrArg (fun (h : M) => (i1 h)) (e55 (d3 (i1 x0)) x0).symm) : (i1 (d1 (d3 (i1 x0)) x0)) = (i1 (d2 (op (d3 (i1 x0)) x0) x0))).trans ((congrArg (fun (h : M) => (i1 (d2 (op (d3 (i1 x0)) x0) h))) (e171 x0).symm) : (i1 (d2 (op (d3 (i1 x0)) x0) x0)) = (i1 (d2 (op (d3 (i1 x0)) x0) (d3 (op (d3 (i1 x0)) x0)))))).trans ((e134 (op (d3 (i1 x0)) x0)) : (i1 (d2 (op (d3 (i1 x0)) x0) (d3 (op (d3 (i1 x0)) x0)))) = (d3 (op (d3 (i1 x0)) x0)))).trans ((e171 x0) : (d3 (op (d3 (i1 x0)) x0)) = x0))
  obtain ⟨d5, e197⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (d1 (d3 (i1 x0)) x0) := ⟨fun x0 => (d1 (d3 (i1 x0)) x0), fun x0 => rfl⟩
  have e198 : ∀ (x0 : M), (d1 (d3 (i1 x0)) x0) = (d5 x0) := fun x0 => ((e197 x0).symm : (d1 (d3 (i1 x0)) x0) = (d5 x0))
  have e199 : ∀ (x0 : M), (i1 (d5 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e197 x0)) : (i1 (d5 x0)) = (i1 (d1 (d3 (i1 x0)) x0))).trans ((e184 x0) : (i1 (d1 (d3 (i1 x0)) x0)) = x0))
  have e210 : ∀ (x0 : M), (op x0 x0) = (d5 x0) := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e199 x0).symm) : (op x0 x0) = (op x0 (i1 (d5 x0)))).trans ((congrArg (fun (h : M) => (op h (i1 (d5 x0)))) (e199 x0).symm) : (op x0 (i1 (d5 x0))) = (op (i1 (d5 x0)) (i1 (d5 x0))))).trans ((e7 (d5 x0)) : (op (i1 (d5 x0)) (i1 (d5 x0))) = (d5 x0)))
  have e222 : ∀ (x0 : M), (d1 (d3 x0) (d5 x0)) = (d5 (d5 x0)) := fun x0 => (((congrArg (fun (h : M) => (d1 (d3 h) (d5 x0))) (e199 x0).symm) : (d1 (d3 x0) (d5 x0)) = (d1 (d3 (i1 (d5 x0))) (d5 x0))).trans ((e198 (d5 x0)) : (d1 (d3 (i1 (d5 x0))) (d5 x0)) = (d5 (d5 x0))))
  have e349 : ∀ (x0 x2 : M), (d3 (op (op x0 (d1 x0 x2)) (d1 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d3 (op (op x0 h) h)), (e115 x0 h)⟩) (d3 (op (op x0 (d1 x0 x2)) (d1 x0 x2))) x2 (e115 x0 (d1 x0 x2))
  obtain ⟨d6, e350⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d3 (op (op x1 x0) x0)) := ⟨fun x0 x1 => (d3 (op (op x1 x0) x0)), fun x0 x1 => rfl⟩
  have e353 : ∀ (x0 x1 : M), (d6 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e350 (d1 x0 x1) x0) : (d6 (d1 x0 x1) x0) = (d3 (op (op x0 (d1 x0 x1)) (d1 x0 x1)))).trans ((e349 x0 x1) : (d3 (op (op x0 (d1 x0 x1)) (d1 x0 x1))) = x1))
  have e366 : ∀ (x0 x1 : M), (d6 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h (op x0 x1))) (e19 x0 x1).symm) : (d6 x0 (op x0 x1)) = (d6 (d1 (op x0 x1) x1) (op x0 x1))).trans ((e353 (op x0 x1) x1) : (d6 (d1 (op x0 x1) x1) (op x0 x1)) = x1))
  have e376 : ∀ (x0 : M), (d6 (d5 (d5 x0)) (d3 x0)) = (d5 x0) := fun x0 => (((congrArg (fun (h : M) => (d6 h (d3 x0))) (e222 x0).symm) : (d6 (d5 (d5 x0)) (d3 x0)) = (d6 (d1 (d3 x0) (d5 x0)) (d3 x0))).trans ((e353 (d3 x0) (d5 x0)) : (d6 (d1 (d3 x0) (d5 x0)) (d3 x0)) = (d5 x0)))
  have e16076 : ∀ (x0 x1 x2 : M), (op (d5 (d5 x0)) (op x1 x2)) = (d3 x0) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op h (op x1 x2))) (e210 (d5 x0)).symm) : (op (d5 (d5 x0)) (op x1 x2)) = (op (op (d5 x0) (d5 x0)) (op x1 x2))).trans ((congrArg (fun (h : M) => (op (op (d5 x0) h) (op x1 x2))) (e210 x0).symm) : (op (op (d5 x0) (d5 x0)) (op x1 x2)) = (op (op (d5 x0) (op x0 x0)) (op x1 x2)))).trans ((congrArg (fun (h : M) => (op (op h (op x0 x0)) (op x1 x2))) (e210 x0).symm) : (op (op (d5 x0) (op x0 x0)) (op x1 x2)) = (op (op (op x0 x0) (op x0 x0)) (op x1 x2)))).trans ((e78 x0 x1 x2) : (op (op (op x0 x0) (op x0 x0)) (op x1 x2)) = (d3 x0)))
  have e16093 : ∀ (x0 x1 x2 : M), (d5 x0) = (op x1 x2) := fun x0 x1 x2 => ((((e376 x0).symm : (d5 x0) = (d6 (d5 (d5 x0)) (d3 x0))).trans ((congrArg (fun (h : M) => (d6 (d5 (d5 x0)) h)) (e16076 x0 x1 x2).symm) : (d6 (d5 (d5 x0)) (d3 x0)) = (d6 (d5 (d5 x0)) (op (d5 (d5 x0)) (op x1 x2))))).trans ((e366 (d5 (d5 x0)) (op x1 x2)) : (d6 (d5 (d5 x0)) (op (d5 (d5 x0)) (op x1 x2))) = (op x1 x2)))
  have e16151 : ∀ (x0 x1 : M), (d5 x0) = x1 := fun x0 x1 => (((e16093 x0 (d1 x1 x0) x0) : (d5 x0) = (op (d1 x1 x0) x0)).trans ((e18 x1 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e16151 ua ua).symm.trans (e16151 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op x2 x3))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

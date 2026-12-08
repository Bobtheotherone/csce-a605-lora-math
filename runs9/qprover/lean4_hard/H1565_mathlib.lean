import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op x2 x0)) (op x1 (op x3 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op x2 x0)) (op x1 (op x3 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op x1 (op x2 x1)) (op x0 (op x3 x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op x1 (op x2 x1)) (op x0 (op x3 x0))))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c910 c900).symm : c900 = (op c900 (op c900 (op (op c900 (op c910 c900)) (op c900 (op c900 c900)))))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op h (op c900 (op c900 c900)))))) s2_4) : (op c900 (op c900 (op (op c900 (op c910 c900)) (op c900 (op c900 c900))))) = (op c900 (op c900 (op (op c901 (op c910 c901)) (op c900 (op c900 c900))))))).trans ((s2_3 c900 c901 c910 c900) : (op c900 (op c900 (op (op c901 (op c910 c901)) (op c900 (op c900 c900))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op x1 (op x2 x1)) (op x0 (op x3 x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op x1 (op x2 x1)) (op x0 (op x3 x0))))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  have e9 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op (op x0 x4) (op x2 (op x0 x4))) (op x0 (op x3 x0)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op h (op x2 h)) (op x0 (op x3 x0)))), (e4 x0 h x2 x3)⟩) (op x0 (op (op (op x0 x4) (op x2 (op x0 x4))) (op x0 (op x3 x0)))) x4 (e4 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 (op x0 x0)) (op x1 (op x0 x1)))) := ⟨fun x0 x1 => (op x1 (op (op x0 (op x0 x0)) (op x1 (op x0 x1)))), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e10 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op x1 (op x1 x1)) (op x0 (op x1 x0)))))).trans ((e4 x0 x1 x1 x1) : (op x0 (op x0 (op (op x1 (op x1 x1)) (op x0 (op x1 x0))))) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e10 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 (op (op x0 x1) x0))))).trans ((e9 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 (op (op x0 x1) x0)))) = x1))
  have e14 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op (op x0 x1) (op x2 (op x0 x1))) (op x0 (op x3 x0)))) = x1 := fun x0 x1 x2 x3 => ((e9 x0 x2 x3 x1) : (op x0 (op (op (op x0 x1) (op x2 (op x0 x1))) (op x0 (op x3 x0)))) = x1)
  have e15 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (op x0 x4)) (op x2 (op x0 (op x0 x4)))) (op x0 (op x3 x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (op h (op x2 h)) (op x0 (op x3 x0))), (e4 x0 h x2 x3)⟩) (op (op (op x0 (op x0 x4)) (op x2 (op x0 (op x0 x4)))) (op x0 (op x3 x0))) x4 (e4 x0 (op x0 (op x0 x4)) x2 x3)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x0 x0)) (op x1 (op x0 x1))) := ⟨fun x0 x1 => (op (op x0 (op x0 x0)) (op x1 (op x0 x1))), fun x0 x1 => rfl⟩
  have e17 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) (op x1 (op x0 x1))) = (d2 x0 x1) := fun x0 x1 => ((e16 x0 x1).symm : (op (op x0 (op x0 x0)) (op x1 (op x0 x1))) = (d2 x0 x1))
  have e19 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e16 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op (op x0 (op x0 x1)) (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) (op x0 (op (op x0 (op x0 x1)) x0)))).trans ((e15 x0 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x1) : (op (op (op x0 (op x0 x1)) (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) (op x0 (op (op x0 (op x0 x1)) x0))) = x1))
  have e34 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = (d1 x1 (i1 x1 x0)) := fun x0 x1 => (((e13 (i1 x1 x0) (op x0 (i1 x1 x0))).symm : (op x0 (i1 x1 x0)) = (d1 (op (i1 x1 x0) (op x0 (i1 x1 x0))) (i1 x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (i1 x1 x0))) (e5 x1 x0)) : (d1 (op (i1 x1 x0) (op x0 (i1 x1 x0))) (i1 x1 x0)) = (d1 x1 (i1 x1 x0))))
  have e47 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e12 x0 x1).symm) : (d2 (op x0 x1) x0) = (d2 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e19 x0 (d1 x1 x0)) : (d2 (op x0 (op x0 (d1 x1 x0))) x0) = (d1 x1 x0)))
  have e56 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) x1) = (d2 x0 (i1 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x0)) h)) (e5 x1 x0).symm) : (op (op x0 (op x0 x0)) x1) = (op (op x0 (op x0 x0)) (op (i1 x1 x0) (op x0 (i1 x1 x0))))).trans ((e17 x0 (i1 x1 x0)) : (op (op x0 (op x0 x0)) (op (i1 x1 x0) (op x0 (i1 x1 x0)))) = (d2 x0 (i1 x1 x0))))
  have e93 : ∀ (x0 x1 : M), (d2 x0 (i1 (d1 x1 (op x0 (op x0 x0))) x0)) = x1 := fun x0 x1 => (((e56 x0 (d1 x1 (op x0 (op x0 x0)))).symm : (d2 x0 (i1 (d1 x1 (op x0 (op x0 x0))) x0)) = (op (op x0 (op x0 x0)) (d1 x1 (op x0 (op x0 x0))))).trans ((e12 (op x0 (op x0 x0)) x1) : (op (op x0 (op x0 x0)) (d1 x1 (op x0 (op x0 x0)))) = x1))
  have e102 : ∀ (x0 x2 : M), (i1 (d1 (d2 x0 x2) (op x0 (op x0 x0))) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(i1 (d1 h (op x0 (op x0 x0))) x0), (e93 x0 h)⟩) (i1 (d1 (d2 x0 x2) (op x0 (op x0 x0))) x0) x2 (e93 x0 (d2 x0 x2))
  obtain ⟨d3, e103⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i1 (d1 x0 (op x1 (op x1 x1))) x1) := ⟨fun x0 x1 => (i1 (d1 x0 (op x1 (op x1 x1))) x1), fun x0 x1 => rfl⟩
  have e106 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e103 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (i1 (d1 (d2 x0 x1) (op x0 (op x0 x0))) x0)).trans ((e102 x0 x1) : (i1 (d1 (d2 x0 x1) (op x0 (op x0 x0))) x0) = x1))
  have e108 : ∀ (x0 x2 : M), (d1 (d2 x0 (i1 x2 x0)) (op x0 (op x0 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 (i1 h x0))) (fun (h : M) => ⟨(d1 h (op x0 (op x0 x0))), (e93 x0 h)⟩) (d1 (d2 x0 (i1 x2 x0)) (op x0 (op x0 x0))) x2 (e93 x0 (d2 x0 (i1 x2 x0)))
  obtain ⟨d4, e109⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 x0 (op x1 (op x1 x1))) := ⟨fun x0 x1 => (d1 x0 (op x1 (op x1 x1))), fun x0 x1 => rfl⟩
  have e110 : ∀ (x0 x1 : M), (d1 x0 (op x1 (op x1 x1))) = (d4 x0 x1) := fun x0 x1 => ((e109 x0 x1).symm : (d1 x0 (op x1 (op x1 x1))) = (d4 x0 x1))
  have e111 : ∀ (x0 x1 : M), (d2 x0 (i1 (d4 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 (i1 h x0))) (e109 x1 x0)) : (d2 x0 (i1 (d4 x1 x0) x0)) = (d2 x0 (i1 (d1 x1 (op x0 (op x0 x0))) x0))).trans ((e93 x0 x1) : (d2 x0 (i1 (d1 x1 (op x0 (op x0 x0))) x0)) = x1))
  have e112 : ∀ (x0 x1 : M), (d4 (d2 x0 (i1 x1 x0)) x0) = x1 := fun x0 x1 => (((e109 (d2 x0 (i1 x1 x0)) x0) : (d4 (d2 x0 (i1 x1 x0)) x0) = (d1 (d2 x0 (i1 x1 x0)) (op x0 (op x0 x0)))).trans ((e108 x0 x1) : (d1 (d2 x0 (i1 x1 x0)) (op x0 (op x0 x0))) = x1))
  have e123 : ∀ (x0 x1 : M), (d3 (d1 x0 x1) (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x1 x0))) (e47 x1 x0).symm) : (d3 (d1 x0 x1) (op x1 x0)) = (d3 (d2 (op x1 x0) x1) (op x1 x0))).trans ((e106 (op x1 x0) x1) : (d3 (d2 (op x1 x0) x1) (op x1 x0)) = x1))
  have e131 : ∀ (x0 x1 : M), (i1 (d4 x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((e106 x1 (i1 (d4 x0 x1) x1)).symm : (i1 (d4 x0 x1) x1) = (d3 (d2 x1 (i1 (d4 x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e111 x1 x0)) : (d3 (d2 x1 (i1 (d4 x0 x1) x1)) x1) = (d3 x0 x1)))
  have e133 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d4 (d2 x1 x0) x1) := fun x0 x1 => (((e112 x1 (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (d4 (d2 x1 (i1 (op x0 (op x1 x0)) x1)) x1)).trans ((congrArg (fun (h : M) => (d4 (d2 x1 h) x1)) (e6 x0 x1)) : (d4 (d2 x1 (i1 (op x0 (op x1 x0)) x1)) x1) = (d4 (d2 x1 x0) x1)))
  have e183 : ∀ (x0 x1 : M), (d1 x0 (d4 (d2 x1 x1) x1)) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e133 x1 x1).symm) : (d1 x0 (d4 (d2 x1 x1) x1)) = (d1 x0 (op x1 (op x1 x1)))).trans ((e110 x0 x1) : (d1 x0 (op x1 (op x1 x1))) = (d4 x0 x1)))
  have e199 : ∀ (x0 x1 : M), (d4 (op (d4 (d2 x0 x0) x0) x1) x0) = x1 := fun x0 x1 => (((e183 (op (d4 (d2 x0 x0) x0) x1) x0).symm : (d4 (op (d4 (d2 x0 x0) x0) x1) x0) = (d1 (op (d4 (d2 x0 x0) x0) x1) (d4 (d2 x0 x0) x0))).trans ((e13 (d4 (d2 x0 x0) x0) x1) : (d1 (op (d4 (d2 x0 x0) x0) x1) (d4 (d2 x0 x0) x0)) = x1))
  have e214 : ∀ (x0 x2 : M), (op (d4 (d2 x0 x0) x0) (d4 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 h x0)) (fun (h : M) => ⟨(op (d4 (d2 x0 x0) x0) h), (e199 x0 h)⟩) (op (d4 (d2 x0 x0) x0) (d4 x2 x0)) x2 (e199 x0 (d4 x2 x0))
  obtain ⟨d5, e215⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (d4 (d2 x1 x1) x1) x0) := ⟨fun x0 x1 => (op (d4 (d2 x1 x1) x1) x0), fun x0 x1 => rfl⟩
  have e217 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e215 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (op (d4 (d2 x1 x1) x1) x0) x1)).trans ((e199 x1 x0) : (d4 (op (d4 (d2 x1 x1) x1) x0) x1) = x0))
  have e218 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((e215 (d4 x0 x1) x1) : (d5 (d4 x0 x1) x1) = (op (d4 (d2 x1 x1) x1) (d4 x0 x1))).trans ((e214 x1 x0) : (op (d4 (d2 x1 x1) x1) (d4 x0 x1)) = x0))
  have e222 : ∀ (x0 x1 : M), (d3 (d5 x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((e131 (d5 x0 x1) x1).symm : (d3 (d5 x0 x1) x1) = (i1 (d4 (d5 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e217 x0 x1)) : (i1 (d4 (d5 x0 x1) x1) x1) = (i1 x0 x1)))
  have e224 : ∀ (x0 x1 : M), (d2 x0 (i1 x1 x0)) = (d5 x1 x0) := fun x0 x1 => (((e218 (d2 x0 (i1 x1 x0)) x0).symm : (d2 x0 (i1 x1 x0)) = (d5 (d4 (d2 x0 (i1 x1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d5 h x0)) (e112 x0 x1)) : (d5 (d4 (d2 x0 (i1 x1 x0)) x0) x0) = (d5 x1 x0)))
  have e1047 : ∀ (x0 x1 x2 : M), (op x0 (d5 (op x0 (op x1 x0)) (op x0 x2))) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 h)) (e224 (op x0 x2) (op x0 (op x1 x0))).symm) : (op x0 (d5 (op x0 (op x1 x0)) (op x0 x2))) = (op x0 (d2 (op x0 x2) (i1 (op x0 (op x1 x0)) (op x0 x2))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e56 (op x0 x2) (op x0 (op x1 x0))).symm) : (op x0 (d2 (op x0 x2) (i1 (op x0 (op x1 x0)) (op x0 x2)))) = (op x0 (op (op (op x0 x2) (op (op x0 x2) (op x0 x2))) (op x0 (op x1 x0)))))).trans ((e14 x0 x2 (op x0 x2) x1) : (op x0 (op (op (op x0 x2) (op (op x0 x2) (op x0 x2))) (op x0 (op x1 x0)))) = x2))
  have e1080 : ∀ (x0 x1 x3 : M), (op x0 (op x0 (d5 (op x0 (op x1 x0)) x3))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (d5 (op x0 (op x1 x0)) h))) (fun (h : M) => ⟨(op x0 h), (e1047 x0 x1 h)⟩) (op x0 (op x0 (d5 (op x0 (op x1 x0)) x3))) x3 (e1047 x0 x1 (op x0 (d5 (op x0 (op x1 x0)) x3)))
  have e1081 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d5 (op x0 (op x1 x0)) x2))) = x2 := fun x0 x1 x2 => ((e1080 x0 x1 x2) : (op x0 (op x0 (d5 (op x0 (op x1 x0)) x2))) = x2)
  have e1181 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 x0)) x2) = x0 := fun x0 x1 x2 => (((((e222 (op x0 (op x1 x0)) x2).symm : (i1 (op x0 (op x1 x0)) x2) = (d3 (d5 (op x0 (op x1 x0)) x2) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e13 x0 (d5 (op x0 (op x1 x0)) x2)).symm) : (d3 (d5 (op x0 (op x1 x0)) x2) x2) = (d3 (d1 (op x0 (d5 (op x0 (op x1 x0)) x2)) x0) x2))).trans ((congrArg (fun (h : M) => (d3 (d1 (op x0 (d5 (op x0 (op x1 x0)) x2)) x0) h)) (e1081 x0 x1 x2).symm) : (d3 (d1 (op x0 (d5 (op x0 (op x1 x0)) x2)) x0) x2) = (d3 (d1 (op x0 (d5 (op x0 (op x1 x0)) x2)) x0) (op x0 (op x0 (d5 (op x0 (op x1 x0)) x2)))))).trans ((e123 (op x0 (d5 (op x0 (op x1 x0)) x2)) x0) : (d3 (d1 (op x0 (d5 (op x0 (op x1 x0)) x2)) x0) (op x0 (op x0 (d5 (op x0 (op x1 x0)) x2)))) = x0))
  have e1215 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op x0 h)) (e1181 x1 x2 x0).symm) : (op x0 x1) = (op x0 (i1 (op x1 (op x2 x1)) x0))).trans ((e34 x0 (op x1 (op x2 x1))) : (op x0 (i1 (op x1 (op x2 x1)) x0)) = (d1 (op x1 (op x2 x1)) (i1 (op x1 (op x2 x1)) x0)))).trans ((congrArg (fun (h : M) => (d1 (op x1 (op x2 x1)) h)) (e1181 x1 x2 x0)) : (d1 (op x1 (op x2 x1)) (i1 (op x1 (op x2 x1)) x0)) = (d1 (op x1 (op x2 x1)) x1))).trans ((e13 x1 (op x2 x1)) : (d1 (op x1 (op x2 x1)) x1) = (op x2 x1)))
  have e1329 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x1 (op x0 (op x2 x0))))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e1215 (op x3 (op x0 x3)) (op x0 (op x2 x0)) x1).symm) : (op x0 (op x0 (op x1 (op x0 (op x2 x0))))) = (op x0 (op x0 (op (op x3 (op x0 x3)) (op x0 (op x2 x0)))))).trans ((e4 x0 x3 x0 x2) : (op x0 (op x0 (op (op x3 (op x0 x3)) (op x0 (op x2 x0))))) = x3))
  intro ua ub
  exact (e1329 ua ua ua ua).symm.trans (e1329 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op x2 x0)) (op x1 (op x3 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op (op (op x1 x0) x2) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op (op (op x1 x0) x2) x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x1) x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x1) x2) x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) (op (op x1 x0) (op h x0))))) (s2_3 (op x0 x1) x2 x0).symm) : (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 x0)))) = (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x1) (op (op (op x0 x1) (op x0 x1)) (op (op x2 (op x0 x1)) (op (op (op (op x0 x1) x2) x0) (op x0 x1))))) x0))))).trans ((s2_3 x0 x1 (op (op (op x0 x1) (op x0 x1)) (op (op x2 (op x0 x1)) (op (op (op (op x0 x1) x2) x0) (op x0 x1))))) : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x1) (op (op (op x0 x1) (op x0 x1)) (op (op x2 (op x0 x1)) (op (op (op (op x0 x1) x2) x0) (op x0 x1))))) x0)))) = x1))
    have s2_8 : c900 = c901 := ((((s2_7 c910 c900 c900).symm : c900 = (op c910 (op (op c910 c910) (op (op c900 c910) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c910 c910) (op h (op c900 c910))))) s2_4) : (op c910 (op (op c910 c910) (op (op c900 c910) (op c900 c910)))) = (op c910 (op (op c910 c910) (op (op c901 c910) (op c900 c910)))))).trans ((s2_7 c910 c901 c900) : (op c910 (op (op c910 c910) (op (op c901 c910) (op c900 c910)))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x1) x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x1) x2) x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_15 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) (op (op x1 x0) (op h x0))))) (s4_5 (op x0 x1) x2 x0).symm) : (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 x0)))) = (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x1) (op (op (op x0 x1) (op x0 x1)) (op (op x2 (op x0 x1)) (op (op (op (op x0 x1) x2) x0) (op x0 x1))))) x0))))).trans ((s4_5 x0 x1 (op (op (op x0 x1) (op x0 x1)) (op (op x2 (op x0 x1)) (op (op (op (op x0 x1) x2) x0) (op x0 x1))))) : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x1) (op (op (op x0 x1) (op x0 x1)) (op (op x2 (op x0 x1)) (op (op (op (op x0 x1) x2) x0) (op x0 x1))))) x0)))) = x1))
    have s4_17 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) (op (op x1 x0) h)))) (s4_6 x2 x0).symm) : (op x0 (op (op x0 x0) (op (op x1 x0) x2))) = (op x0 (op (op x0 x0) (op (op x1 x0) (op (i1 x2 x0) x0))))).trans ((s4_15 x0 x1 (i1 x2 x0)) : (op x0 (op (op x0 x0) (op (op x1 x0) (op (i1 x2 x0) x0)))) = x1))
    have s4_24 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) h))) (s4_17 (op x2 x0) x1 x0).symm) : (op x0 (op (op x0 x0) x1)) = (op x0 (op (op x0 x0) (op (op x2 x0) (op (op (op x2 x0) (op x2 x0)) (op (op x1 (op x2 x0)) x0)))))).trans ((s4_17 x0 x2 (op (op (op x2 x0) (op x2 x0)) (op (op x1 (op x2 x0)) x0))) : (op x0 (op (op x0 x0) (op (op x2 x0) (op (op (op x2 x0) (op x2 x0)) (op (op x1 (op x2 x0)) x0))))) = x2))
    exact (((s4_24 c900 c900 c900).symm : c900 = (op c900 (op (op c900 c900) c900))).trans ((s4_24 c900 c900 c901) : (op c900 (op (op c900 c900) c900)) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x1) x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x1) x2) x0)))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x0 x1) x2) x0) := ⟨fun x0 x1 x2 => (op (op (op x0 x1) x2) x0), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e24 x0 x1 x2).symm : (op (op (op x0 x1) x2) x0) = (d1 x0 x1 x2))
  have e37 : ∀ (x0 x1 x2 : M), (i2 (d1 x0 x1 x2) (op (op x0 x1) x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h (op (op x0 x1) x2))) (e25 x0 x1 x2).symm) : (i2 (d1 x0 x1 x2) (op (op x0 x1) x2)) = (i2 (op (op (op x0 x1) x2) x0) (op (op x0 x1) x2))).trans ((e12 (op (op x0 x1) x2) x0) : (i2 (op (op (op x0 x1) x2) x0) (op (op x0 x1) x2)) = x0))
  have e290 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (d1 x0 x1 x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) (op (op x1 x0) h)))) (e25 x0 x1 x2).symm) : (op x0 (op (op x0 x0) (op (op x1 x0) (d1 x0 x1 x2)))) = (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x1) x2) x0))))).trans ((e8 x0 x1 x2) : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x1) x2) x0)))) = x1))
  have e291 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op (op (op x0 x3) x0) (d1 x0 (op x0 x3) x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 x0) (op (op h x0) (d1 x0 h x2))), (e290 x0 h x2)⟩) (op (op x0 x0) (op (op (op x0 x3) x0) (d1 x0 (op x0 x3) x2))) x3 (e290 x0 (op x0 x3) x2)
  obtain ⟨d2, e292⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 x1) (op (op x0 x1) (d1 x1 x0 x0))) := ⟨fun x0 x1 => (op (op x1 x1) (op (op x0 x1) (d1 x1 x0 x0))), fun x0 x1 => rfl⟩
  have e294 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e292 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (op x0 x0) (op (op x1 x0) (d1 x0 x1 x1))))).trans ((e290 x0 x1 x1) : (op x0 (op (op x0 x0) (op (op x1 x0) (d1 x0 x1 x1)))) = x1))
  have e295 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e292 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op x0 x0) (op (op (op x0 x1) x0) (d1 x0 (op x0 x1) (op x0 x1))))).trans ((e291 x0 (op x0 x1) x1) : (op (op x0 x0) (op (op (op x0 x1) x0) (d1 x0 (op x0 x1) (op x0 x1)))) = x1))
  have e297 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op (op x0 x0) x3)) x0) (d1 x0 (op x0 (op (op x0 x0) x3)) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (op x0 x0) h))) (fun (h : M) => ⟨(op (op h x0) (d1 x0 h x2)), (e290 x0 h x2)⟩) (op (op (op x0 (op (op x0 x0) x3)) x0) (d1 x0 (op x0 (op (op x0 x0) x3)) x2)) x3 (e290 x0 (op x0 (op (op x0 x0) x3)) x2)
  obtain ⟨d3, e298⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (d1 x1 x0 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (d1 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e300 : ∀ (x0 x1 : M), (op x0 (op (op x0 x0) (d3 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) h))) (e298 x1 x0)) : (op x0 (op (op x0 x0) (d3 x1 x0))) = (op x0 (op (op x0 x0) (op (op x1 x0) (d1 x0 x1 x1))))).trans ((e290 x0 x1 x1) : (op x0 (op (op x0 x0) (op (op x1 x0) (d1 x0 x1 x1)))) = x1))
  have e301 : ∀ (x0 x1 : M), (d3 (op x0 (op (op x0 x0) x1)) x0) = x1 := fun x0 x1 => (((e298 (op x0 (op (op x0 x0) x1)) x0) : (d3 (op x0 (op (op x0 x0) x1)) x0) = (op (op (op x0 (op (op x0 x0) x1)) x0) (d1 x0 (op x0 (op (op x0 x0) x1)) (op x0 (op (op x0 x0) x1))))).trans ((e297 x0 (op x0 (op (op x0 x0) x1)) x1) : (op (op (op x0 (op (op x0 x0) x1)) x0) (d1 x0 (op x0 (op (op x0 x0) x1)) (op x0 (op (op x0 x0) x1)))) = x1))
  have e349 : ∀ (x0 x1 : M), (i2 x0 x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e294 x1 x0).symm) : (i2 x0 x1) = (i2 (op x1 (d2 x0 x1)) x1)).trans ((e12 x1 (d2 x0 x1)) : (i2 (op x1 (d2 x0 x1)) x1) = (d2 x0 x1)))
  have e357 : ∀ (x0 x1 x2 : M), (i2 (d1 x0 x1 (d2 x2 (op x0 x1))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (d1 x0 x1 (d2 x2 (op x0 x1))) h)) (e294 (op x0 x1) x2).symm) : (i2 (d1 x0 x1 (d2 x2 (op x0 x1))) x2) = (i2 (d1 x0 x1 (d2 x2 (op x0 x1))) (op (op x0 x1) (d2 x2 (op x0 x1))))).trans ((e37 x0 x1 (d2 x2 (op x0 x1))) : (i2 (d1 x0 x1 (d2 x2 (op x0 x1))) (op (op x0 x1) (d2 x2 (op x0 x1)))) = x0))
  have e381 : ∀ (x0 x1 : M), (d2 x0 (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i1 x0 x1))) (e9 x0 x1).symm) : (d2 x0 (i1 x0 x1)) = (d2 (op (i1 x0 x1) x1) (i1 x0 x1))).trans ((e295 (i1 x0 x1) x1) : (d2 (op (i1 x0 x1) x1) (i1 x0 x1)) = x1))
  have e390 : ∀ (x0 x2 : M), (op (op x0 x0) (d3 (op x0 x2) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 x0) (d3 h x0)), (e300 x0 h)⟩) (op (op x0 x0) (d3 (op x0 x2) x0)) x2 (e300 x0 (op x0 x2))
  have e391 : ∀ (x0 x1 : M), (op (op x0 x0) (d3 (op x0 x1) x0)) = x1 := fun x0 x1 => ((e390 x0 x1) : (op (op x0 x0) (d3 (op x0 x1) x0)) = x1)
  have e393 : ∀ (x0 x1 : M), (i1 x0 (op (op x1 x1) (d3 x0 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op (op x1 x1) (d3 x0 x1)))) (e300 x1 x0).symm) : (i1 x0 (op (op x1 x1) (d3 x0 x1))) = (i1 (op x1 (op (op x1 x1) (d3 x0 x1))) (op (op x1 x1) (d3 x0 x1)))).trans ((e10 x1 (op (op x1 x1) (d3 x0 x1))) : (i1 (op x1 (op (op x1 x1) (d3 x0 x1))) (op (op x1 x1) (d3 x0 x1))) = x1))
  obtain ⟨d4, e427⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op (op x1 x1) x0)) := ⟨fun x0 x1 => (op x1 (op (op x1 x1) x0)), fun x0 x1 => rfl⟩
  have e428 : ∀ (x0 x1 : M), (op x0 (op (op x0 x0) x1)) = (d4 x1 x0) := fun x0 x1 => ((e427 x1 x0).symm : (op x0 (op (op x0 x0) x1)) = (d4 x1 x0))
  have e429 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e427 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op x1 (op (op x1 x1) x0)) x1)).trans ((e301 x1 x0) : (d3 (op x1 (op (op x1 x1) x0)) x1) = x0))
  have e435 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 x1 x0 x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((e301 x1 (op (op x0 x1) (d1 x1 x0 x2))).symm : (op (op x0 x1) (d1 x1 x0 x2)) = (d3 (op x1 (op (op x1 x1) (op (op x0 x1) (d1 x1 x0 x2)))) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e290 x1 x0 x2)) : (d3 (op x1 (op (op x1 x1) (op (op x0 x1) (d1 x1 x0 x2)))) x1) = (d3 x0 x1)))
  have e539 : ∀ (x0 x1 : M), (d1 x0 x0 (d3 (op x0 x1) x0)) = (op x1 x0) := fun x0 x1 => (((e25 x0 x0 (d3 (op x0 x1) x0)).symm : (d1 x0 x0 (d3 (op x0 x1) x0)) = (op (op (op x0 x0) (d3 (op x0 x1) x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e391 x0 x1)) : (op (op (op x0 x0) (d3 (op x0 x1) x0)) x0) = (op x1 x0)))
  have e552 : ∀ (x0 x2 : M), (op (op (i1 x0 x2) (i1 x0 x2)) (d3 x0 (i1 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (op h h) (d3 x0 h)), (e393 x0 h)⟩) (op (op (i1 x0 x2) (i1 x0 x2)) (d3 x0 (i1 x0 x2))) x2 (e393 x0 (i1 x0 x2))
  obtain ⟨d5, e553⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (op x0 x0) (d3 x1 x0)) := ⟨fun x0 x1 => (op (op x0 x0) (d3 x1 x0)), fun x0 x1 => rfl⟩
  have e555 : ∀ (x0 x1 : M), (i1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e553 x1 x0)) : (i1 x0 (d5 x1 x0)) = (i1 x0 (op (op x1 x1) (d3 x0 x1)))).trans ((e393 x0 x1) : (i1 x0 (op (op x1 x1) (d3 x0 x1))) = x1))
  have e556 : ∀ (x0 x1 : M), (d5 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e553 (i1 x0 x1) x0) : (d5 (i1 x0 x1) x0) = (op (op (i1 x0 x1) (i1 x0 x1)) (d3 x0 (i1 x0 x1)))).trans ((e552 x0 x1) : (op (op (i1 x0 x1) (i1 x0 x1)) (d3 x0 (i1 x0 x1))) = x1))
  have e561 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e555 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (i1 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e9 x1 (d5 x0 x1)) : (op (i1 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e569 : ∀ (x0 x1 : M), (d2 x0 x1) = (d5 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e555 x0 x1).symm) : (d2 x0 x1) = (d2 x0 (i1 x0 (d5 x1 x0)))).trans ((e381 x0 (d5 x1 x0)) : (d2 x0 (i1 x0 (d5 x1 x0))) = (d5 x1 x0)))
  have e587 : ∀ (x0 x1 : M), (d4 (d5 (op x0 x0) x1) x0) = (op x0 x1) := fun x0 x1 => (((e428 x0 (d5 (op x0 x0) x1)).symm : (d4 (d5 (op x0 x0) x1) x0) = (op x0 (op (op x0 x0) (d5 (op x0 x0) x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e561 (op x0 x0) x1)) : (op x0 (op (op x0 x0) (d5 (op x0 x0) x1))) = (op x0 x1)))
  have e677 : ∀ (x0 x1 x2 : M), (d5 x0 (d1 x1 x2 (d5 (op x1 x2) x0))) = x1 := fun x0 x1 x2 => (((((e569 (d1 x1 x2 (d5 (op x1 x2) x0)) x0).symm : (d5 x0 (d1 x1 x2 (d5 (op x1 x2) x0))) = (d2 (d1 x1 x2 (d5 (op x1 x2) x0)) x0)).trans ((e349 (d1 x1 x2 (d5 (op x1 x2) x0)) x0).symm : (d2 (d1 x1 x2 (d5 (op x1 x2) x0)) x0) = (i2 (d1 x1 x2 (d5 (op x1 x2) x0)) x0))).trans ((congrArg (fun (h : M) => (i2 (d1 x1 x2 h) x0)) (e569 x0 (op x1 x2)).symm) : (i2 (d1 x1 x2 (d5 (op x1 x2) x0)) x0) = (i2 (d1 x1 x2 (d2 x0 (op x1 x2))) x0))).trans ((e357 x1 x2 x0) : (i2 (d1 x1 x2 (d2 x0 (op x1 x2))) x0) = x1))
  have e678 : ∀ (x0 x2 x3 : M), (d1 (d5 x0 x3) x2 (d5 (op (d5 x0 x3) x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d5 x0 h)) (fun (h : M) => ⟨(d1 h x2 (d5 (op h x2) x0)), (e677 x0 h x2)⟩) (d1 (d5 x0 x3) x2 (d5 (op (d5 x0 x3) x2) x0)) x3 (e677 x0 (d5 x0 x3) x2)
  obtain ⟨d6, e679⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d1 x0 x0 (d5 (op x0 x0) x1)) := ⟨fun x0 x1 => (d1 x0 x0 (d5 (op x0 x0) x1)), fun x0 x1 => rfl⟩
  have e681 : ∀ (x0 x1 : M), (d5 x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 x0 h)) (e679 x1 x0)) : (d5 x0 (d6 x1 x0)) = (d5 x0 (d1 x1 x1 (d5 (op x1 x1) x0)))).trans ((e677 x0 x1 x1) : (d5 x0 (d1 x1 x1 (d5 (op x1 x1) x0))) = x1))
  have e682 : ∀ (x0 x1 : M), (d6 (d5 x0 x1) x0) = x1 := fun x0 x1 => (((e679 (d5 x0 x1) x0) : (d6 (d5 x0 x1) x0) = (d1 (d5 x0 x1) (d5 x0 x1) (d5 (op (d5 x0 x1) (d5 x0 x1)) x0))).trans ((e678 x0 (d5 x0 x1) x1) : (d1 (d5 x0 x1) (d5 x0 x1) (d5 (op (d5 x0 x1) (d5 x0 x1)) x0)) = x1))
  have e705 : ∀ (x0 x1 : M), (op x0 x1) = (d6 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e681 x0 x1).symm) : (op x0 x1) = (op x0 (d5 x0 (d6 x1 x0)))).trans ((e561 x0 (d6 x1 x0)) : (op x0 (d5 x0 (d6 x1 x0))) = (d6 x1 x0)))
  have e715 : ∀ (x0 x1 : M), (d6 x0 (i1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h (i1 x1 x0))) (e556 x1 x0).symm) : (d6 x0 (i1 x1 x0)) = (d6 (d5 (i1 x1 x0) x1) (i1 x1 x0))).trans ((e682 (i1 x1 x0) x1) : (d6 (d5 (i1 x1 x0) x1) (i1 x1 x0)) = x1))
  have e741 : ∀ (x0 x1 : M), (d4 (d5 (d6 x0 x0) x1) x0) = (d6 x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (d4 (d5 h x1) x0)) (e705 x0 x0).symm) : (d4 (d5 (d6 x0 x0) x1) x0) = (d4 (d5 (op x0 x0) x1) x0)).trans ((e587 x0 x1) : (d4 (d5 (op x0 x0) x1) x0) = (op x0 x1))).trans ((e705 x0 x1) : (op x0 x1) = (d6 x1 x0)))
  have e742 : ∀ (x0 x1 : M), (d3 (d6 x0 x1) x1) = (d5 (d6 x1 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e741 x1 x0).symm) : (d3 (d6 x0 x1) x1) = (d3 (d4 (d5 (d6 x1 x1) x0) x1) x1)).trans ((e429 (d5 (d6 x1 x1) x0) x1) : (d3 (d4 (d5 (d6 x1 x1) x0) x1) x1) = (d5 (d6 x1 x1) x0)))
  have e797 : ∀ (x0 x1 x2 : M), (d6 (d1 x0 x1 x2) (d6 x0 x1)) = (d3 x1 x0) := fun x0 x1 x2 => ((((e705 (d6 x0 x1) (d1 x0 x1 x2)).symm : (d6 (d1 x0 x1 x2) (d6 x0 x1)) = (op (d6 x0 x1) (d1 x0 x1 x2))).trans ((congrArg (fun (h : M) => (op h (d1 x0 x1 x2))) (e705 x1 x0).symm) : (op (d6 x0 x1) (d1 x0 x1 x2)) = (op (op x1 x0) (d1 x0 x1 x2)))).trans ((e435 x1 x0 x2) : (op (op x1 x0) (d1 x0 x1 x2)) = (d3 x1 x0)))
  have e831 : ∀ (x0 x1 : M), (d1 x0 x0 (d5 (d6 x0 x0) x1)) = (d6 x0 x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (d1 x0 x0 h)) (e742 x1 x0).symm) : (d1 x0 x0 (d5 (d6 x0 x0) x1)) = (d1 x0 x0 (d3 (d6 x1 x0) x0))).trans ((congrArg (fun (h : M) => (d1 x0 x0 (d3 h x0))) (e705 x0 x1).symm) : (d1 x0 x0 (d3 (d6 x1 x0) x0)) = (d1 x0 x0 (d3 (op x0 x1) x0)))).trans ((e539 x0 x1) : (d1 x0 x0 (d3 (op x0 x1) x0)) = (op x1 x0))).trans ((e705 x1 x0) : (op x1 x0) = (d6 x0 x1)))
  have e836 : ∀ (x0 x1 : M), (d6 (d6 x0 x1) (d6 x0 x0)) = (d3 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h (d6 x0 x0))) (e831 x0 x1).symm) : (d6 (d6 x0 x1) (d6 x0 x0)) = (d6 (d1 x0 x0 (d5 (d6 x0 x0) x1)) (d6 x0 x0))).trans ((e797 x0 x0 (d5 (d6 x0 x0) x1)) : (d6 (d1 x0 x0 (d5 (d6 x0 x0) x1)) (d6 x0 x0)) = (d3 x0 x0)))
  have e840 : ∀ (x0 x1 : M), (d6 x0 (d6 x1 x1)) = (d3 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h (d6 x1 x1))) (e715 x1 x0).symm) : (d6 x0 (d6 x1 x1)) = (d6 (d6 x1 (i1 x0 x1)) (d6 x1 x1))).trans ((e836 x1 (i1 x0 x1)) : (d6 (d6 x1 (i1 x0 x1)) (d6 x1 x1)) = (d3 x1 x1)))
  have e860 : ∀ (x0 x1 : M), (d5 (d6 x0 x0) (d3 x0 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 (d6 x0 x0) h)) (e840 x1 x0).symm) : (d5 (d6 x0 x0) (d3 x0 x0)) = (d5 (d6 x0 x0) (d6 x1 (d6 x0 x0)))).trans ((e681 (d6 x0 x0) x1) : (d5 (d6 x0 x0) (d6 x1 (d6 x0 x0))) = x1))
  intro ua ub
  exact (e860 ua ua).symm.trans (e860 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op (op (op x1 x0) x2) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

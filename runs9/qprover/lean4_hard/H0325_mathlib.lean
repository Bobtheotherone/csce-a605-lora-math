import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x2) (op x2 (op (op x0 (op x3 x0)) (op x2 x2))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x2) (op x2 (op (op x0 (op x3 x0)) (op x2 x2)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op x1 (op (op x2 (op x3 x2)) (op x1 x1)))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op x0 x1) (op x1 (op (op x2 (op x3 x2)) (op x1 x1)))) = x2)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900 c910).symm : c900 = (op (op c900 c900) (op c900 (op (op c900 (op c910 c900)) (op c900 c900))))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op c900 (op h (op c900 c900))))) s2_4) : (op (op c900 c900) (op c900 (op (op c900 (op c910 c900)) (op c900 c900)))) = (op (op c900 c900) (op c900 (op (op c901 (op c910 c901)) (op c900 c900)))))).trans ((s2_3 c900 c900 c901 c910) : (op (op c900 c900) (op c900 (op (op c901 (op c910 c901)) (op c900 c900)))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op x1 (op (op x2 (op x3 x2)) (op x1 x1)))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op x0 x1) (op x1 (op (op x2 (op x3 x2)) (op x1 x1)))) = x2)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e9 : ∀ (x0 x1 x3 x4 : M), (op x1 (op (op (op (op x0 x1) x4) (op x3 (op (op x0 x1) x4))) (op x1 x1))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op x0 x1) h)) (fun (h : M) => ⟨(op x1 (op (op h (op x3 h)) (op x1 x1))), (e4 x0 x1 h x3)⟩) (op x1 (op (op (op (op x0 x1) x4) (op x3 (op (op x0 x1) x4))) (op x1 x1))) x4 (e4 x0 x1 (op (op x0 x1) x4) x3)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 (op x0 x0)) (op x1 x1))) := ⟨fun x0 x1 => (op x1 (op (op x0 (op x0 x0)) (op x1 x1))), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e10 x2 x1)) : (op (op x0 x1) (d1 x2 x1)) = (op (op x0 x1) (op x1 (op (op x2 (op x2 x2)) (op x1 x1))))).trans ((e4 x0 x1 x2 x2) : (op (op x0 x1) (op x1 (op (op x2 (op x2 x2)) (op x1 x1)))) = x2))
  have e13 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x2) x1) = x2 := fun x0 x1 x2 => (((e10 (op (op x0 x1) x2) x1) : (d1 (op (op x0 x1) x2) x1) = (op x1 (op (op (op (op x0 x1) x2) (op (op (op x0 x1) x2) (op (op x0 x1) x2))) (op x1 x1)))).trans ((e9 x0 x1 (op (op x0 x1) x2) x2) : (op x1 (op (op (op (op x0 x1) x2) (op (op (op x0 x1) x2) (op (op x0 x1) x2))) (op x1 x1))) = x2))
  have e15 : ∀ (x0 x1 x3 x4 : M), (op (op (op (op x0 x1) (op x1 x4)) (op x3 (op (op x0 x1) (op x1 x4)))) (op x1 x1)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op x0 x1) (op x1 h))) (fun (h : M) => ⟨(op (op h (op x3 h)) (op x1 x1)), (e4 x0 x1 h x3)⟩) (op (op (op (op x0 x1) (op x1 x4)) (op x3 (op (op x0 x1) (op x1 x4)))) (op x1 x1)) x4 (e4 x0 x1 (op (op x0 x1) (op x1 x4)) x3)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x0 x0)) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 (op x0 x0)) (op x1 x1)), fun x0 x1 => rfl⟩
  have e17 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) (op x1 x1)) = (d2 x0 x1) := fun x0 x1 => ((e16 x0 x1).symm : (op (op x0 (op x0 x0)) (op x1 x1)) = (d2 x0 x1))
  have e18 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x1 (d2 x2 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) (op x1 h))) (e16 x2 x1)) : (op (op x0 x1) (op x1 (d2 x2 x1))) = (op (op x0 x1) (op x1 (op (op x2 (op x2 x2)) (op x1 x1))))).trans ((e4 x0 x1 x2 x2) : (op (op x0 x1) (op x1 (op (op x2 (op x2 x2)) (op x1 x1)))) = x2))
  have e19 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) (op x1 x2)) x1) = x2 := fun x0 x1 x2 => (((e16 (op (op x0 x1) (op x1 x2)) x1) : (d2 (op (op x0 x1) (op x1 x2)) x1) = (op (op (op (op x0 x1) (op x1 x2)) (op (op (op x0 x1) (op x1 x2)) (op (op x0 x1) (op x1 x2)))) (op x1 x1))).trans ((e15 x0 x1 (op (op x0 x1) (op x1 x2)) x2) : (op (op (op (op x0 x1) (op x1 x2)) (op (op (op x0 x1) (op x1 x2)) (op (op x0 x1) (op x1 x2)))) (op x1 x1)) = x2))
  have e30 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (op x2 (i1 x0 x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x1 (op x2 (i1 x0 x2))))) (e5 x0 x2).symm) : (op x0 (d1 x1 (op x2 (i1 x0 x2)))) = (op (op (i1 x0 x2) (op x2 (i1 x0 x2))) (d1 x1 (op x2 (i1 x0 x2))))).trans ((e12 (i1 x0 x2) (op x2 (i1 x0 x2)) x1) : (op (op (i1 x0 x2) (op x2 (i1 x0 x2))) (d1 x1 (op x2 (i1 x0 x2)))) = x1))
  have e51 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e13 x0 x0 (op x0 (d2 x1 x0))).symm : (op x0 (d2 x1 x0)) = (d1 (op (op x0 x0) (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e18 x0 x0 x1)) : (d1 (op (op x0 x0) (op x0 (d2 x1 x0))) x0) = (d1 x1 x0)))
  obtain ⟨d3, e55⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e56 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x0)) = (d3 x0 x1) := fun x0 x1 => ((e55 x0 x1).symm : (op (op x0 x1) (op x1 x0)) = (d3 x0 x1))
  have e57 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e55 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x0 x1) (op x1 x0)) x1)).trans ((e19 x0 x1 x0) : (d2 (op (op x0 x1) (op x1 x0)) x1) = x0))
  have e84 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e56 x0 x1).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x0 x1) (op x1 x0)) x1)).trans ((e13 x0 x1 (op x1 x0)) : (d1 (op (op x0 x1) (op x1 x0)) x1) = (op x1 x0)))
  have e97 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (d1 x2 (op x1 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x2 (op x1 x1)))) (e17 x0 x1).symm) : (op (d2 x0 x1) (d1 x2 (op x1 x1))) = (op (op (op x0 (op x0 x0)) (op x1 x1)) (d1 x2 (op x1 x1)))).trans ((e12 (op x0 (op x0 x0)) (op x1 x1) x2) : (op (op (op x0 (op x0 x0)) (op x1 x1)) (d1 x2 (op x1 x1))) = x2))
  have e158 : ∀ (x0 x2 x3 : M), (d1 (op x0 x3) (op x2 (i1 x0 x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 h (op x2 (i1 x0 x2))), (e30 x0 h x2)⟩) (d1 (op x0 x3) (op x2 (i1 x0 x2))) x3 (e30 x0 (op x0 x3) x2)
  obtain ⟨d4, e159⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 x0 (op x0 (i1 x1 x0))) := ⟨fun x0 x1 => (d1 x0 (op x0 (i1 x1 x0))), fun x0 x1 => rfl⟩
  have e160 : ∀ (x0 x1 : M), (d1 x0 (op x0 (i1 x1 x0))) = (d4 x0 x1) := fun x0 x1 => ((e159 x0 x1).symm : (d1 x0 (op x0 (i1 x1 x0))) = (d4 x0 x1))
  have e162 : ∀ (x0 x1 : M), (d4 (op x0 x1) x0) = x1 := fun x0 x1 => (((e159 (op x0 x1) x0) : (d4 (op x0 x1) x0) = (d1 (op x0 x1) (op (op x0 x1) (i1 x0 (op x0 x1))))).trans ((e158 x0 (op x0 x1) x1) : (d1 (op x0 x1) (op (op x0 x1) (i1 x0 (op x0 x1)))) = x1))
  have e191 : ∀ (x0 x1 : M), (d4 (d1 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e51 x1 x0).symm) : (d4 (d1 x0 x1) x1) = (d4 (op x1 (d2 x0 x1)) x1)).trans ((e162 x1 (d2 x0 x1)) : (d4 (op x1 (d2 x0 x1)) x1) = (d2 x0 x1)))
  have e311 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (op x2 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x1 (op x2 x2)))) (e57 x0 x2).symm) : (op x0 (d1 x1 (op x2 x2))) = (op (d2 (d3 x0 x2) x2) (d1 x1 (op x2 x2)))).trans ((e97 (d3 x0 x2) x2 x1) : (op (d2 (d3 x0 x2) x2) (d1 x1 (op x2 x2))) = x1))
  have e321 : ∀ (x0 x2 x3 : M), (d1 (op x0 x3) (op x2 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 h (op x2 x2)), (e311 x0 h x2)⟩) (d1 (op x0 x3) (op x2 x2)) x3 (e311 x0 (op x0 x3) x2)
  have e322 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e321 x0 x2 x1) : (d1 (op x0 x1) (op x2 x2)) = x1)
  have e338 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (d1 x1 h))) (e311 (d1 x2 (op x0 x0)) x2 x0).symm) : (op x0 (d1 x1 x2)) = (op x0 (d1 x1 (op (d1 x2 (op x0 x0)) (d1 x2 (op x0 x0)))))).trans ((e311 x0 x1 (d1 x2 (op x0 x0))) : (op x0 (d1 x1 (op (d1 x2 (op x0 x0)) (d1 x2 (op x0 x0))))) = x1))
  have e348 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 x1) h)) (e311 (d1 x2 (op x0 x0)) x2 x0).symm) : (d1 (op x0 x1) x2) = (d1 (op x0 x1) (op (d1 x2 (op x0 x0)) (d1 x2 (op x0 x0))))).trans ((e322 x0 x1 (d1 x2 (op x0 x0))) : (d1 (op x0 x1) (op (d1 x2 (op x0 x0)) (d1 x2 (op x0 x0)))) = x1))
  have e349 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e322 x2 x1 x0).symm) : (op x0 x1) = (op x0 (d1 (op x2 x1) (op x0 x0)))).trans ((e311 x0 (op x2 x1) x0) : (op x0 (d1 (op x2 x1) (op x0 x0))) = (op x2 x1)))
  have e356 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d3 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e84 x2 x1).symm) : (op x0 (op x1 x2)) = (op x0 (d1 (d3 x2 x1) x1))).trans ((e338 x0 (d3 x2 x1) x1) : (op x0 (d1 (d3 x2 x1) x1)) = (d3 x2 x1)))
  have e366 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 (d2 x1 x0) x2) := fun x0 x1 x2 => (((e348 (op x1 (op x1 x1)) (op x0 x0) x2).symm : (op x0 x0) = (d1 (op (op x1 (op x1 x1)) (op x0 x0)) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e17 x1 x0)) : (d1 (op (op x1 (op x1 x1)) (op x0 x0)) x2) = (d1 (d2 x1 x0) x2)))
  have e368 : ∀ (x0 x1 x2 : M), (d4 (op x0 x1) x2) = x1 := fun x0 x1 x2 => (((e160 (op x0 x1) x2).symm : (d4 (op x0 x1) x2) = (d1 (op x0 x1) (op (op x0 x1) (i1 x2 (op x0 x1))))).trans ((e348 x0 x1 (op (op x0 x1) (i1 x2 (op x0 x1)))) : (d1 (op x0 x1) (op (op x0 x1) (i1 x2 (op x0 x1)))) = x1))
  have e461 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x0 x2) := fun x0 x1 x2 => ((((e356 x0 x1 x0).symm : (d3 x0 x1) = (op x0 (op x1 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e349 x2 x0 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op x2 x0)))).trans ((e356 x0 x2 x0) : (op x0 (op x2 x0)) = (d3 x0 x2)))
  have e468 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e461 x0 x2 x1).symm) : (d2 (d3 x0 x1) x2) = (d2 (d3 x0 x2) x2)).trans ((e57 x0 x2) : (d2 (d3 x0 x2) x2) = x0))
  have e525 : ∀ (x0 x1 x2 : M), (d2 (d2 x0 x1) x2) = x1 := fun x0 x1 x2 => ((((e191 (d2 x0 x1) x2).symm : (d2 (d2 x0 x1) x2) = (d4 (d1 (d2 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d4 h x2)) (e366 x1 x0 x2).symm) : (d4 (d1 (d2 x0 x1) x2) x2) = (d4 (op x1 x1) x2))).trans ((e368 x1 x1 x2) : (d4 (op x1 x1) x2) = x1))
  have e550 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1)) (e468 x0 x0 x2).symm) : (d2 x0 x1) = (d2 (d2 (d3 x0 x0) x2) x1)).trans ((e525 (d3 x0 x0) x2 x1) : (d2 (d2 (d3 x0 x0) x2) x1) = x2))
  intro ua ub
  exact (e550 ua ua ua).symm.trans (e550 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x2) (op x2 (op (op x0 (op x3 x0)) (op x2 x2))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

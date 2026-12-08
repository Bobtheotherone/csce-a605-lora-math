import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op (op x1 x1) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op (op x1 x1) x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c910 c910) c900) = (op (op c910 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) (op (op x0 x0) x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) (op (op x0 x0) x2)) x0) x0) = x2)
    have s2_4 : (op (op c910 c910) c900) = (op (op c910 c910) c901) := (hyp : (op (op c910 c910) c900) = (op (op c910 c910) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 (op c910 c900)) (op (op c910 c910) c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c910 c900)) h) c910) c910)) s2_4) : (op (op (op (op c910 (op c910 c900)) (op (op c910 c910) c900)) c910) c910) = (op (op (op (op c910 (op c910 c900)) (op (op c910 c910) c901)) c910) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 (op c910 c900)) (op (op c910 c910) c901)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op x1 x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x1 x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x1 x1) x0) x1) x0 (e2 x1 (op (op x1 x1) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) (op (op x0 x0) x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) (op (op x0 x0) x2)) x0) x0) = x2)
  have e5 : ∀ (x0 x1 : M), (op (op x0 x0) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 x0) (i1 x1 x0)) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 x0) x1) x0) = x1)
  have e9 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x0 x1)) (op (op x0 x0) (op x3 x0))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op x0 x1)) (op (op x0 x0) h)) x0), (e4 x0 x1 h)⟩) (op (op (op x0 (op x0 x1)) (op (op x0 x0) (op x3 x0))) x0) x3 (e4 x0 x1 (op x3 x0))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x1 x0)) (op (op x1 x1) x0)) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x1 x0)) (op (op x1 x1) x0)) x1), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e10 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 (op x1 x0)) (op (op x1 x1) x0)) x1) x1)).trans ((e4 x1 x0 x0) : (op (op (op (op x1 (op x1 x0)) (op (op x1 x1) x0)) x1) x1) = x0))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e10 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 (op x1 (op x0 x1))) (op (op x1 x1) (op x0 x1))) x1)).trans ((e9 x1 (op x0 x1) x0) : (op (op (op x1 (op x1 (op x0 x1))) (op (op x1 x1) (op x0 x1))) x1) = x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op (op x0 x0) (op x2 x0))) x0) = x2 := fun x0 x1 x2 => ((e9 x0 x1 x2) : (op (op (op x0 (op x0 x1)) (op (op x0 x0) (op x2 x0))) x0) = x2)
  have e15 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (op (op x0 x0) (op (op x3 x0) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (op (op x0 x0) h)), (e4 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (op (op x0 x0) (op (op x3 x0) x0))) x3 (e4 x0 x1 (op (op x3 x0) x0))
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x0)) (op (op x1 x1) x0)) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (op (op x1 x1) x0)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e16 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op x1 (op x1 x0)) (op (op x1 x1) x0)) x1) x1)).trans ((e4 x1 x0 x0) : (op (op (op (op x1 (op x1 x0)) (op (op x1 x1) x0)) x1) x1) = x0))
  have e19 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e16 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op x1 (op x1 (op (op x0 x1) x1))) (op (op x1 x1) (op (op x0 x1) x1)))).trans ((e15 x1 (op (op x0 x1) x1) x0) : (op (op x1 (op x1 (op (op x0 x1) x1))) (op (op x1 x1) (op (op x0 x1) x1))) = x0))
  have e28 : ∀ (x0 x1 : M), (op x0 x0) = (d1 x1 (i1 x1 x0)) := fun x0 x1 => (((e13 (op x0 x0) (i1 x1 x0)).symm : (op x0 x0) = (d1 (op (op x0 x0) (i1 x1 x0)) (i1 x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (i1 x1 x0))) (e5 x0 x1)) : (d1 (op (op x0 x0) (i1 x1 x0)) (i1 x1 x0)) = (d1 x1 (i1 x1 x0))))
  have e34 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e13 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e18 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e39 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e12 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e19 (d1 x0 x1) x1) : (d2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e56 : ∀ (x0 x1 x2 : M), (i1 (op (d1 x0 (i1 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (op h x2) x1)) (e28 x1 x0).symm) : (i1 (op (d1 x0 (i1 x0 x1)) x2) x1) = (i1 (op (op x1 x1) x2) x1)).trans ((e6 x1 x2) : (i1 (op (op x1 x1) x2) x1) = x2))
  obtain ⟨d3, e80⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 (i1 x0 x1)) x0) := ⟨fun x0 x1 => (op (d1 x0 (i1 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e82 : ∀ (x0 x1 : M), (i1 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e80 x0 x1)) : (i1 (d3 x0 x1) x1) = (i1 (op (d1 x0 (i1 x0 x1)) x0) x1)).trans ((e56 x0 x1 x0) : (i1 (op (d1 x0 (i1 x0 x1)) x0) x1) = x0))
  have e87 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e82 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (i1 (d3 x1 x0) x0))).trans ((e5 x0 (d3 x1 x0)) : (op (op x0 x0) (i1 (d3 x1 x0) x0)) = (d3 x1 x0)))
  have e124 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (d3 (op x2 x0) x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (e87 x0 (op x2 x0)).symm) : (op (op (op x0 (op x0 x1)) (d3 (op x2 x0) x0)) x0) = (op (op (op x0 (op x0 x1)) (op (op x0 x0) (op x2 x0))) x0)).trans ((e14 x0 x1 x2) : (op (op (op x0 (op x0 x1)) (op (op x0 x0) (op x2 x0))) x0) = x2))
  have e125 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (d3 (op (op x3 x0) x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (d3 (op h x0) x0)), (e124 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (d3 (op (op x3 x0) x0) x0)) x3 (e124 x0 x1 (op x3 x0))
  have e126 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (d3 (op (op x2 x0) x0) x0)) = x2 := fun x0 x1 x2 => ((e125 x0 x1 x2) : (op (op x0 (op x0 x1)) (d3 (op (op x2 x0) x0) x0)) = x2)
  have e127 : ∀ (x0 x1 x3 : M), (d3 (op (op (op (op x0 (op x0 x1)) x3) x0) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (fun (h : M) => ⟨(d3 (op h x0) x0), (e124 x0 x1 h)⟩) (d3 (op (op (op (op x0 (op x0 x1)) x3) x0) x0) x0) x3 (e124 x0 x1 (op (op (op x0 (op x0 x1)) x3) x0))
  have e128 : ∀ (x0 x1 x2 : M), (d3 (op (op (op (op x0 (op x0 x1)) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e127 x0 x1 x2) : (d3 (op (op (op (op x0 (op x0 x1)) x2) x0) x0) x0) = x2)
  have e150 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (d3 x2 x0)) = (d2 x2 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) (d3 h x0))) (e12 x2 x0).symm) : (op (op x0 (op x0 x1)) (d3 x2 x0)) = (op (op x0 (op x0 x1)) (d3 (op (d1 x2 x0) x0) x0))).trans ((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) (d3 (op h x0) x0))) (e34 x2 x0).symm) : (op (op x0 (op x0 x1)) (d3 (op (d1 x2 x0) x0) x0)) = (op (op x0 (op x0 x1)) (d3 (op (op (d2 x2 x0) x0) x0) x0)))).trans ((e126 x0 x1 (d2 x2 x0)) : (op (op x0 (op x0 x1)) (d3 (op (op (d2 x2 x0) x0) x0) x0)) = (d2 x2 x0)))
  have e245 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d1 (d2 x2 x0) (d3 x2 x0)) := fun x0 x1 x2 => (((e13 (op x0 (op x0 x1)) (d3 x2 x0)).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) (d3 x2 x0)) (d3 x2 x0))).trans ((congrArg (fun (h : M) => (d1 h (d3 x2 x0))) (e150 x0 x1 x2)) : (d1 (op (op x0 (op x0 x1)) (d3 x2 x0)) (d3 x2 x0)) = (d1 (d2 x2 x0) (d3 x2 x0))))
  have e320 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => ((((((e13 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e13 (op (op x0 (op x0 x1)) x0) x0).symm) : (d1 (op (op x0 (op x0 x1)) x0) x0) = (d1 (d1 (op (op (op x0 (op x0 x1)) x0) x0) x0) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e39 (op (op (op x0 (op x0 x1)) x0) x0) x0).symm) : (d1 (d1 (op (op (op x0 (op x0 x1)) x0) x0) x0) x0) = (d1 (d2 (op (op (op (op x0 (op x0 x1)) x0) x0) x0) x0) x0))).trans ((congrArg (fun (h : M) => (d1 (d2 (op (op (op (op x0 (op x0 x1)) x0) x0) x0) x0) h)) (e128 x0 x1 x0).symm) : (d1 (d2 (op (op (op (op x0 (op x0 x1)) x0) x0) x0) x0) x0) = (d1 (d2 (op (op (op (op x0 (op x0 x1)) x0) x0) x0) x0) (d3 (op (op (op (op x0 (op x0 x1)) x0) x0) x0) x0)))).trans ((e245 x0 x2 (op (op (op (op x0 (op x0 x1)) x0) x0) x0)).symm : (d1 (d2 (op (op (op (op x0 (op x0 x1)) x0) x0) x0) x0) (d3 (op (op (op (op x0 (op x0 x1)) x0) x0) x0) x0)) = (op x0 (op x0 x2))))
  have e345 : ∀ (x0 x1 x2 : M), (d3 (d3 x0 x1) x1) = (d3 (d3 x2 x1) x1) := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (d3 h x1)) (e87 x1 x0).symm) : (d3 (d3 x0 x1) x1) = (d3 (op (op x1 x1) x0) x1)).trans ((e87 x1 (op (op x1 x1) x0)).symm : (d3 (op (op x1 x1) x0) x1) = (op (op x1 x1) (op (op x1 x1) x0)))).trans ((e320 (op x1 x1) x0 x2) : (op (op x1 x1) (op (op x1 x1) x0)) = (op (op x1 x1) (op (op x1 x1) x2)))).trans ((congrArg (fun (h : M) => (op (op x1 x1) h)) (e87 x1 x2)) : (op (op x1 x1) (op (op x1 x1) x2)) = (op (op x1 x1) (d3 x2 x1)))).trans ((e87 x1 (d3 x2 x1)) : (op (op x1 x1) (d3 x2 x1)) = (d3 (d3 x2 x1) x1)))
  have e369 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x2 x1) := fun x0 x1 x2 => ((((e82 (d3 x0 x1) x1).symm : (d3 x0 x1) = (i1 (d3 (d3 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e345 x2 x1 x0).symm) : (i1 (d3 (d3 x0 x1) x1) x1) = (i1 (d3 (d3 x2 x1) x1) x1))).trans ((e82 (d3 x2 x1) x1) : (i1 (d3 (d3 x2 x1) x1) x1) = (d3 x2 x1)))
  have e379 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e82 x0 x0).symm : x0 = (i1 (d3 x0 x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e369 x1 x0 x0).symm) : (i1 (d3 x0 x0) x0) = (i1 (d3 x1 x0) x0))).trans ((e82 x1 x0) : (i1 (d3 x1 x0) x0) = x1))
  intro ua ub
  exact (e379 ua ua).symm.trans (e379 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op (op x1 x1) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

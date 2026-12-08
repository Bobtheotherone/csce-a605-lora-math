import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x1) x1) (op (op x0 x2) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x1) x1) (op (op x0 x2) x0)) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x0) x0) (op (op x1 x2) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x0) x0) x0) (op (op x1 x2) x1)) x0) = x1)
    have s2_4 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op (op c900 c900) c900) c900) (op (op c900 c900) c900)) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c900 c900) c900) c900) h) c900)) s2_4) : (op (op (op (op (op c900 c900) c900) c900) (op (op c900 c900) c900)) c900) = (op (op (op (op (op c900 c900) c900) c900) (op (op c901 c901) c901)) c900))).trans ((s2_3 c900 c901 c901) : (op (op (op (op (op c900 c900) c900) c900) (op (op c901 c901) c901)) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => j2 (i1 (op (op x0 x0) x0)) x0 (e2 (op (op x0 x0) x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x0) x0) (op (op x1 x2) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x0) x0) x0) (op (op x1 x2) x1)) x0) = x1)
  have e8 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op (op x0 x0) x0)) = x0)
  have e11 : ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(op (op h h) h), (e8 h)⟩) (op (op (i1 x1) (i1 x1)) (i1 x1)) x1 (e8 (i1 x1))
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e12 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e14 : ∀ (x0 : M), (i1 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e12 x0)) : (i1 (d1 x0)) = (i1 (op (op x0 x0) x0))).trans ((e8 x0) : (i1 (op (op x0 x0) x0)) = x0))
  have e15 : ∀ (x0 : M), (d1 (i1 x0)) = x0 := fun x0 => (((e12 (i1 x0)) : (d1 (i1 x0)) = (op (op (i1 x0) (i1 x0)) (i1 x0))).trans ((e11 x0) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (op (op (op (d1 x0) x0) (op (op x1 x2) x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x0) (op (op x1 x2) x1)) x0)) (e13 x0).symm) : (op (op (op (d1 x0) x0) (op (op x1 x2) x1)) x0) = (op (op (op (op (op x0 x0) x0) x0) (op (op x1 x2) x1)) x0)).trans ((e6 x0 x1 x2) : (op (op (op (op (op x0 x0) x0) x0) (op (op x1 x2) x1)) x0) = x1))
  have e25 : ∀ (x0 x2 x3 : M), (op (op (d1 x0) x0) (op (op (op x3 x0) x2) (op x3 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (d1 x0) x0) (op (op h x2) h)), (e24 x0 h x2)⟩) (op (op (d1 x0) x0) (op (op (op x3 x0) x2) (op x3 x0))) x3 (e24 x0 (op x3 x0) x2)
  obtain ⟨d2, e26⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x1) x1) (op (op x0 x0) x0)) := ⟨fun x0 x1 => (op (op (d1 x1) x1) (op (op x0 x0) x0)), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op (op (d1 x0) x0) (d1 x1)) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (d1 x0) x0) h)) (e13 x1).symm) : (op (op (d1 x0) x0) (d1 x1)) = (op (op (d1 x0) x0) (op (op x1 x1) x1))).trans ((e26 x1 x0).symm : (op (op (d1 x0) x0) (op (op x1 x1) x1)) = (d2 x1 x0)))
  have e28 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e26 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (d1 x1) x1) (op (op x0 x0) x0)) x1)).trans ((e24 x1 x0 x0) : (op (op (op (d1 x1) x1) (op (op x0 x0) x0)) x1) = x0))
  have e29 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e26 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (d1 x1) x1) (op (op (op x0 x1) (op x0 x1)) (op x0 x1)))).trans ((e25 x1 (op x0 x1) x0) : (op (op (d1 x1) x1) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) = x0))
  have e30 : ∀ (x0 x1 x2 : M), (op (op (d1 x0) x0) (op (op (op x1 x0) x2) (op x1 x0))) = x1 := fun x0 x1 x2 => ((e25 x0 x2 x1) : (op (op (d1 x0) x0) (op (op (op x1 x0) x2) (op x1 x0))) = x1)
  have e44 : ∀ (x0 : M), (d2 (d1 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e13 x0).symm) : (d2 (d1 x0) x0) = (d2 (op (op x0 x0) x0) x0)).trans ((e29 (op x0 x0) x0) : (d2 (op (op x0 x0) x0) x0) = (op x0 x0)))
  have e48 : ∀ (x0 x1 : M), (op (op (d1 x0) x0) x1) = (d2 (i1 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (d1 x0) x0) h)) (e15 x1).symm) : (op (op (d1 x0) x0) x1) = (op (op (d1 x0) x0) (d1 (i1 x1)))).trans ((e27 x0 (i1 x1)) : (op (op (d1 x0) x0) (d1 (i1 x1))) = (d2 (i1 x1) x0)))
  have e54 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = (d2 x0 (i1 x0)) := fun x0 => (((e44 (i1 x0)).symm : (op (i1 x0) (i1 x0)) = (d2 (d1 (i1 x0)) (i1 x0))).trans ((congrArg (fun (h : M) => (d2 h (i1 x0))) (e15 x0)) : (d2 (d1 (i1 x0)) (i1 x0)) = (d2 x0 (i1 x0))))
  have e65 : ∀ (x0 x1 : M), (op (d1 x0) x0) = (d2 (d2 (i1 x1) x0) x1) := fun x0 x1 => (((e29 (op (d1 x0) x0) x1).symm : (op (d1 x0) x0) = (d2 (op (op (d1 x0) x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e48 x0 x1)) : (d2 (op (op (d1 x0) x0) x1) x1) = (d2 (d2 (i1 x1) x0) x1)))
  have e80 : ∀ (x0 x1 : M), (d2 (d2 (d2 (i1 x0) x1) x0) x1) = (d1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e65 x1 x0).symm) : (d2 (d2 (d2 (i1 x0) x1) x0) x1) = (d2 (op (d1 x1) x1) x1)).trans ((e29 (d1 x1) x1) : (d2 (op (d1 x1) x1) x1) = (d1 x1)))
  have e114 : ∀ (x0 x1 x2 : M), (d2 (i1 (op (op (op x0 x1) x2) (op x0 x1))) x1) = x0 := fun x0 x1 x2 => (((e48 x1 (op (op (op x0 x1) x2) (op x0 x1))).symm : (d2 (i1 (op (op (op x0 x1) x2) (op x0 x1))) x1) = (op (op (d1 x1) x1) (op (op (op x0 x1) x2) (op x0 x1)))).trans ((e30 x1 x0 x2) : (op (op (d1 x1) x1) (op (op (op x0 x1) x2) (op x0 x1))) = x0))
  have e115 : ∀ (x1 x2 x3 : M), (i1 (op (op (op (d2 x3 x1) x1) x2) (op (d2 x3 x1) x1))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(i1 (op (op (op h x1) x2) (op h x1))), (e114 h x1 x2)⟩) (i1 (op (op (op (d2 x3 x1) x1) x2) (op (d2 x3 x1) x1))) x3 (e114 (d2 x3 x1) x1 x2)
  obtain ⟨d3, e116⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i1 (op (op (op x0 x1) x0) (op x0 x1))) := ⟨fun x0 x1 => (i1 (op (op (op x0 x1) x0) (op x0 x1))), fun x0 x1 => rfl⟩
  have e118 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e116 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (i1 (op (op (op x0 x1) x0) (op x0 x1))) x1)).trans ((e114 x0 x1 x0) : (d2 (i1 (op (op (op x0 x1) x0) (op x0 x1))) x1) = x0))
  have e120 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0)) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 (op (op x0 x1) h))) (e28 x0 x0).symm) : (i1 (op (op x0 x1) x0)) = (i1 (op (op x0 x1) (op (d2 x0 x0) x0)))).trans ((congrArg (fun (h : M) => (i1 (op (op h x1) (op (d2 x0 x0) x0)))) (e28 x0 x0).symm) : (i1 (op (op x0 x1) (op (d2 x0 x0) x0))) = (i1 (op (op (op (d2 x0 x0) x0) x1) (op (d2 x0 x0) x0))))).trans ((e115 x0 x1 x0) : (i1 (op (op (op (d2 x0 x0) x0) x1) (op (d2 x0 x0) x0))) = x0))
  have e148 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e118 x0 x1).symm) : (op x0 x1) = (op (d2 (d3 x0 x1) x1) x1)).trans ((e28 (d3 x0 x1) x1) : (op (d2 (d3 x0 x1) x1) x1) = (d3 x0 x1)))
  have e184 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((((congrArg (fun (h : M) => (op x0 h)) (e120 x0 x1).symm) : (op x0 x0) = (op x0 (i1 (op (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op h (i1 (op (op x0 x1) x0)))) (e120 x0 x1).symm) : (op x0 (i1 (op (op x0 x1) x0))) = (op (i1 (op (op x0 x1) x0)) (i1 (op (op x0 x1) x0))))).trans ((e54 (op (op x0 x1) x0)) : (op (i1 (op (op x0 x1) x0)) (i1 (op (op x0 x1) x0))) = (d2 (op (op x0 x1) x0) (i1 (op (op x0 x1) x0))))).trans ((congrArg (fun (h : M) => (d2 (op (op x0 x1) x0) h)) (e120 x0 x1)) : (d2 (op (op x0 x1) x0) (i1 (op (op x0 x1) x0))) = (d2 (op (op x0 x1) x0) x0))).trans ((e29 (op x0 x1) x0) : (d2 (op (op x0 x1) x0) x0) = (op x0 x1)))
  have e186 : ∀ (x0 : M), (i1 (d2 x0 x0)) = (d1 x0) := fun x0 => ((((congrArg (fun (h : M) => (i1 (d2 h x0))) (e14 x0).symm) : (i1 (d2 x0 x0)) = (i1 (d2 (i1 (d1 x0)) x0))).trans ((congrArg (fun (h : M) => (i1 h)) (e48 x0 (d1 x0)).symm) : (i1 (d2 (i1 (d1 x0)) x0)) = (i1 (op (op (d1 x0) x0) (d1 x0))))).trans ((e120 (d1 x0) x0) : (i1 (op (op (d1 x0) x0) (d1 x0))) = (d1 x0)))
  have e236 : ∀ (x0 x1 : M), (d3 x0 x0) = (d3 x0 x1) := fun x0 x1 => ((((e148 x0 x0).symm : (d3 x0 x0) = (op x0 x0)).trans ((e184 x0 x1) : (op x0 x0) = (op x0 x1))).trans ((e148 x0 x1) : (op x0 x1) = (d3 x0 x1)))
  have e238 : ∀ (x0 x1 : M), (d2 (d3 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e236 x0 x1)) : (d2 (d3 x0 x0) x1) = (d2 (d3 x0 x1) x1)).trans ((e118 x0 x1) : (d2 (d3 x0 x1) x1) = x0))
  have e239 : ∀ (x0 : M), (d1 (d1 x0)) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d1 h)) (e186 x0).symm) : (d1 (d1 x0)) = (d1 (i1 (d2 x0 x0)))).trans ((e15 (d2 x0 x0)) : (d1 (i1 (d2 x0 x0))) = (d2 x0 x0)))
  have e246 : ∀ (x1 x2 : M), (d3 (d2 x2 x1) (d2 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(d3 h h), (e238 h x1)⟩) (d3 (d2 x2 x1) (d2 x2 x1)) x2 (e238 (d2 x2 x1) x1)
  have e247 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) (d2 x0 x1)) = x0 := fun x0 x1 => ((e246 x1 x0) : (d3 (d2 x0 x1) (d2 x0 x1)) = x0)
  have e251 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e236 x0 x1).symm) : (d2 (d3 x0 x1) x2) = (d2 (d3 x0 x0) x2)).trans ((e238 x0 x2) : (d2 (d3 x0 x0) x2) = x0))
  have e257 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1)) (e247 x0 x2).symm) : (d2 x0 x1) = (d2 (d3 (d2 x0 x2) (d2 x0 x2)) x1)).trans ((e238 (d2 x0 x2) x1) : (d2 (d3 (d2 x0 x2) (d2 x0 x2)) x1) = (d2 x0 x2)))
  have e294 : ∀ (x0 x1 : M), (d1 (d1 x0)) = (d2 x0 x1) := fun x0 x1 => (((e239 x0) : (d1 (d1 x0)) = (d2 x0 x0)).trans ((e257 x0 x0 x1) : (d2 x0 x0) = (d2 x0 x1)))
  have e332 : ∀ (x0 x1 : M), (d1 x0) = x1 := fun x0 x1 => (((((((e80 x1 x0).symm : (d1 x0) = (d2 (d2 (d2 (i1 x1) x0) x1) x0)).trans ((congrArg (fun (h : M) => (d2 (d2 h x1) x0)) (e294 (i1 x1) x0).symm) : (d2 (d2 (d2 (i1 x1) x0) x1) x0) = (d2 (d2 (d1 (d1 (i1 x1))) x1) x0))).trans ((congrArg (fun (h : M) => (d2 (d2 (d1 h) x1) x0)) (e15 x1)) : (d2 (d2 (d1 (d1 (i1 x1))) x1) x0) = (d2 (d2 (d1 x1) x1) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e44 x1)) : (d2 (d2 (d1 x1) x1) x0) = (d2 (op x1 x1) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e148 x1 x1)) : (d2 (op x1 x1) x0) = (d2 (d3 x1 x1) x0))).trans ((e251 x1 x1 x0) : (d2 (d3 x1 x1) x0) = x1))
  intro ua ub
  exact (e332 ua ua).symm.trans (e332 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x1) x1) (op (op x0 x2) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

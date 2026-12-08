import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 x0)) x1) (op (op x1 x1) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 x0)) x1) (op (op x1 x1) x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op (op x0 x0) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) (op (op x0 x0) x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c900) (op c910 c900)) c910) (op (op c910 c910) c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c900) h) c910) (op (op c910 c910) c910))) s2_4) : (op (op (op (op c910 c900) (op c910 c900)) c910) (op (op c910 c910) c910)) = (op (op (op (op c910 c900) (op c910 c901)) c910) (op (op c910 c910) c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 c900) (op c910 c901)) c910) (op (op c910 c910) c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op (op x0 x0) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) (op (op x0 x0) x0)) = x2)
  have e5 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (op x0 (op x3 (op (op x0 x0) x0)))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op (op x0 x0) x0))) (fun (h : M) => ⟨(op (op (op x0 x1) (op x0 h)) x0), (e4 x0 x1 h)⟩) (op (op (op x0 x1) (op x0 (op x3 (op (op x0 x0) x0)))) x0) x3 (e4 x0 x1 (op x3 (op (op x0 x0) x0)))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 x0) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op x1 x0) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op (op (op x0 x1) (op x0 x1)) x0) = (d1 x1 x0) := fun x0 x1 => ((e10 x1 x0).symm : (op (op (op x0 x1) (op x0 x1)) x0) = (d1 x1 x0))
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op (op x1 x1) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op (op x1 x1) x1))) (e10 x0 x1)) : (op (d1 x0 x1) (op (op x1 x1) x1)) = (op (op (op (op x1 x0) (op x1 x0)) x1) (op (op x1 x1) x1))).trans ((e4 x1 x0 x0) : (op (op (op (op x1 x0) (op x1 x0)) x1) (op (op x1 x1) x1)) = x0))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 (op (op x1 x1) x1)) x1) = x0 := fun x0 x1 => (((e10 (op x0 (op (op x1 x1) x1)) x1) : (d1 (op x0 (op (op x1 x1) x1)) x1) = (op (op (op x1 (op x0 (op (op x1 x1) x1))) (op x1 (op x0 (op (op x1 x1) x1)))) x1)).trans ((e9 x1 (op x0 (op (op x1 x1) x1)) x0) : (op (op (op x1 (op x0 (op (op x1 x1) x1))) (op x1 (op x0 (op (op x1 x1) x1)))) x1) = x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 (op x2 (op (op x0 x0) x0)))) x0) = x2 := fun x0 x1 x2 => ((e9 x0 x1 x2) : (op (op (op x0 x1) (op x0 (op x2 (op (op x0 x0) x0)))) x0) = x2)
  have e23 : ∀ (x0 x1 : M), (op (op x0 x0) x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e6 (d1 x1 x0) (op (op x0 x0) x0)).symm : (op (op x0 x0) x0) = (i1 (op (d1 x1 x0) (op (op x0 x0) x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e12 x1 x0)) : (i1 (op (d1 x1 x0) (op (op x0 x0) x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e26 : ∀ (x1 x2 : M), (op (d1 x2 x1) (op (op x1 x1) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op h (op (op x1 x1) x1)), (e13 h x1)⟩) (op (d1 x2 x1) (op (op x1 x1) x1)) x2 (e13 (d1 x2 x1) x1)
  obtain ⟨d2, e27⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op x1 x1) x1)) := ⟨fun x0 x1 => (op x0 (op (op x1 x1) x1)), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op x0 (op (op x1 x1) x1)) = (d2 x0 x1) := fun x0 x1 => ((e27 x0 x1).symm : (op x0 (op (op x1 x1) x1)) = (d2 x0 x1))
  have e30 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e27 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (d1 x0 x1) (op (op x1 x1) x1))).trans ((e26 x1 x0) : (op (d1 x0 x1) (op (op x1 x1) x1)) = x0))
  have e36 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 (i1 x0 x1) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 h) x1)) (e5 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 (op x1 (i1 x0 x1))) x1)).trans ((congrArg (fun (h : M) => (op (op h (op x1 (i1 x0 x1))) x1)) (e5 x1 x0).symm) : (op (op x0 (op x1 (i1 x0 x1))) x1) = (op (op (op x1 (i1 x0 x1)) (op x1 (i1 x0 x1))) x1))).trans ((e11 x1 (i1 x0 x1)) : (op (op (op x1 (i1 x0 x1)) (op x1 (i1 x0 x1))) x1) = (d1 (i1 x0 x1) x1)))
  have e54 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) x1) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e36 x0 x1)) : (d2 (op (op x0 x0) x1) x1) = (d2 (d1 (i1 x0 x1) x1) x1)).trans ((e30 (i1 x0 x1) x1) : (d2 (d1 (i1 x0 x1) x1) x1) = (i1 x0 x1)))
  have e57 : ∀ (x0 x1 : M), (op x0 (d1 (i1 x1 x1) x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e36 x1 x1).symm) : (op x0 (d1 (i1 x1 x1) x1)) = (op x0 (op (op x1 x1) x1))).trans ((e28 x0 x1) : (op x0 (op (op x1 x1) x1)) = (d2 x0 x1)))
  have e108 : ∀ (x0 x1 : M), (d2 (i1 x0 (d1 x0 x1)) x1) = (i1 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e23 x1 x0).symm) : (d2 (i1 x0 (d1 x0 x1)) x1) = (d2 (op (op x1 x1) x1) x1)).trans ((e54 x1 x1) : (d2 (op (op x1 x1) x1) x1) = (i1 x1 x1)))
  have e136 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 (d2 x2 x0))) x0) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op x0 x1) (op x0 h)) x0)) (e57 x2 x0).symm) : (op (op (op x0 x1) (op x0 (d2 x2 x0))) x0) = (op (op (op x0 x1) (op x0 (op x2 (d1 (i1 x0 x0) x0)))) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 x1) (op x0 (op x2 h))) x0)) (e36 x0 x0).symm) : (op (op (op x0 x1) (op x0 (op x2 (d1 (i1 x0 x0) x0)))) x0) = (op (op (op x0 x1) (op x0 (op x2 (op (op x0 x0) x0)))) x0))).trans ((e14 x0 x1 x2) : (op (op (op x0 x1) (op x0 (op x2 (op (op x0 x0) x0)))) x0) = x2))
  have e137 : ∀ (x0 x1 x3 : M), (op (op x0 x1) (op x0 (d2 (op x3 x0) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x1) (op x0 (d2 h x0))), (e136 x0 x1 h)⟩) (op (op x0 x1) (op x0 (d2 (op x3 x0) x0))) x3 (e136 x0 x1 (op x3 x0))
  obtain ⟨d3, e138⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x0) (op x1 (d2 x0 x1))) := ⟨fun x0 x1 => (op (op x1 x0) (op x1 (d2 x0 x1))), fun x0 x1 => rfl⟩
  have e141 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = x0 := fun x0 x1 => (((e138 (op x0 x1) x1) : (d3 (op x0 x1) x1) = (op (op x1 (op x0 x1)) (op x1 (d2 (op x0 x1) x1)))).trans ((e137 x1 (op x0 x1) x0) : (op (op x1 (op x0 x1)) (op x1 (d2 (op x0 x1) x1))) = x0))
  have e142 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (d2 (op x2 x0) x0))) = x2 := fun x0 x1 x2 => ((e137 x0 x1 x2) : (op (op x0 x1) (op x0 (d2 (op x2 x0) x0))) = x2)
  have e216 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (op x0 x0) := fun x0 x1 => (((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e5 x0 x0).symm) : (op (op x0 x1) x0) = (op (op x0 x1) (op x0 (i1 x0 x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (op x0 h))) (e108 x0 x0).symm) : (op (op x0 x1) (op x0 (i1 x0 x0))) = (op (op x0 x1) (op x0 (d2 (i1 x0 (d1 x0 x0)) x0))))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (op x0 (d2 h x0)))) (e23 x0 x0).symm) : (op (op x0 x1) (op x0 (d2 (i1 x0 (d1 x0 x0)) x0))) = (op (op x0 x1) (op x0 (d2 (op (op x0 x0) x0) x0))))).trans ((e142 x0 x1 (op x0 x0)) : (op (op x0 x1) (op x0 (d2 (op (op x0 x0) x0) x0))) = (op x0 x0)))
  have e316 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => ((((e141 (op x0 x1) x0).symm : (op x0 x1) = (d3 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e216 x0 x1)) : (d3 (op (op x0 x1) x0) x0) = (d3 (op x0 x0) x0))).trans ((e141 x0 x0) : (d3 (op x0 x0) x0) = x0))
  have e325 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e316 x0 (i1 x1 x0)).symm : x0 = (op x0 (i1 x1 x0))).trans ((e5 x0 x1) : (op x0 (i1 x1 x0)) = x1))
  intro ua ub
  exact (e325 ua ua).symm.trans (e325 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 x0)) x1) (op (op x1 x1) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

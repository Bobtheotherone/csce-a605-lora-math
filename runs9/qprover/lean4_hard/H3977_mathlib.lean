import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 (op x2 x2)))) (op x0 (op x0 x2))) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 (op x2 x2)))) (op x0 (op x0 x2))) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 (op x1 x1)))) (op x2 (op x2 x1))) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 (op x1 x1)))) (op x2 (op x2 x1))) x1) = x2)
    have s2_4 : (op c900 (op c900 c910)) = (op c901 (op c901 c910)) := (hyp : (op c900 (op c900 c910)) = (op c901 (op c901 c910)))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c910 c900).symm : c900 = (op (op (op c900 (op c900 (op c910 (op c910 c910)))) (op c900 (op c900 c910))) c910)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op c900 (op c910 (op c910 c910)))) h) c910)) s2_4) : (op (op (op c900 (op c900 (op c910 (op c910 c910)))) (op c900 (op c900 c910))) c910) = (op (op (op c900 (op c900 (op c910 (op c910 c910)))) (op c901 (op c901 c910))) c910))).trans ((s2_3 c900 c910 c901) : (op (op (op c900 (op c900 (op c910 (op c910 c910)))) (op c901 (op c901 c910))) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x0 x1)) x1) x0 (e2 x1 (op x0 (op x0 x1)))
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 (op x1 x1)))) (op x2 (op x2 x1))) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 (op x1 x1)))) (op x2 (op x2 x1))) x1) = x2)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
  obtain ⟨d1, e34⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op x1 x1))) := ⟨fun x0 x1 => (op x0 (op x1 (op x1 x1))), fun x0 x1 => rfl⟩
  have e35 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 x1))) = (d1 x0 x1) := fun x0 x1 => ((e34 x0 x1).symm : (op x0 (op x1 (op x1 x1))) = (d1 x0 x1))
  have e41 : ∀ (x0 x1 : M), (i1 (op x0 (d1 x0 x1)) (op x1 (op x1 x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op x0 h) (op x1 (op x1 x1)))) (e35 x0 x1).symm) : (i1 (op x0 (d1 x0 x1)) (op x1 (op x1 x1))) = (i1 (op x0 (op x0 (op x1 (op x1 x1)))) (op x1 (op x1 x1)))).trans ((e10 x0 (op x1 (op x1 x1))) : (i1 (op x0 (op x0 (op x1 (op x1 x1)))) (op x1 (op x1 x1))) = x0))
  have e121 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d1 x0 x1)) (op x2 (op x2 x1))) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op x2 (op x2 x1))) x1)) (e35 x0 x1).symm) : (op (op (op x0 (d1 x0 x1)) (op x2 (op x2 x1))) x1) = (op (op (op x0 (op x0 (op x1 (op x1 x1)))) (op x2 (op x2 x1))) x1)).trans ((e8 x0 x1 x2) : (op (op (op x0 (op x0 (op x1 (op x1 x1)))) (op x2 (op x2 x1))) x1) = x2))
  have e122 : ∀ (x0 x1 x3 : M), (op (op x0 (d1 x0 x1)) (op (op x3 x1) (op (op x3 x1) x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op x0 (d1 x0 x1)) (op h (op h x1))), (e121 x0 x1 h)⟩) (op (op x0 (d1 x0 x1)) (op (op x3 x1) (op (op x3 x1) x1))) x3 (e121 x0 x1 (op x3 x1))
  obtain ⟨d2, e123⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (d1 x0 x1)) (op x0 (op x0 x1))) := ⟨fun x0 x1 => (op (op x0 (d1 x0 x1)) (op x0 (op x0 x1))), fun x0 x1 => rfl⟩
  have e125 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e123 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x0 (d1 x0 x1)) (op x0 (op x0 x1))) x1)).trans ((e121 x0 x1 x0) : (op (op (op x0 (d1 x0 x1)) (op x0 (op x0 x1))) x1) = x0))
  have e126 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e123 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (op x0 x1) (d1 (op x0 x1) x1)) (op (op x0 x1) (op (op x0 x1) x1)))).trans ((e122 (op x0 x1) x1 x0) : (op (op (op x0 x1) (d1 (op x0 x1) x1)) (op (op x0 x1) (op (op x0 x1) x1))) = x0))
  have e136 : ∀ (x0 x1 : M), (op (d1 (op x0 (d1 x0 x1)) x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e35 (op x0 (d1 x0 x1)) x1).symm) : (op (d1 (op x0 (d1 x0 x1)) x1) x1) = (op (op (op x0 (d1 x0 x1)) (op x1 (op x1 x1))) x1)).trans ((e121 x0 x1 x1) : (op (op (op x0 (d1 x0 x1)) (op x1 (op x1 x1))) x1) = x1))
  have e145 : ∀ (x0 x1 : M), (d1 (d2 x0 (op x1 (op x1 x1))) x1) = x0 := fun x0 x1 => (((e35 (d2 x0 (op x1 (op x1 x1))) x1).symm : (d1 (d2 x0 (op x1 (op x1 x1))) x1) = (op (d2 x0 (op x1 (op x1 x1))) (op x1 (op x1 x1)))).trans ((e125 x0 (op x1 (op x1 x1))) : (op (d2 x0 (op x1 (op x1 x1))) (op x1 (op x1 x1))) = x0))
  have e180 : ∀ (x0 x1 : M), (d1 (op x0 (d1 x0 x1)) x1) = (d2 x1 x1) := fun x0 x1 => (((e126 (d1 (op x0 (d1 x0 x1)) x1) x1).symm : (d1 (op x0 (d1 x0 x1)) x1) = (d2 (op (d1 (op x0 (d1 x0 x1)) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e136 x0 x1)) : (d2 (op (d1 (op x0 (d1 x0 x1)) x1) x1) x1) = (d2 x1 x1)))
  have e190 : ∀ (x1 x2 : M), (d2 (d1 x2 x1) (op x1 (op x1 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(d2 h (op x1 (op x1 x1))), (e145 h x1)⟩) (d2 (d1 x2 x1) (op x1 (op x1 x1))) x2 (e145 (d1 x2 x1) x1)
  obtain ⟨d3, e191⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 x0 (op x1 (op x1 x1))) := ⟨fun x0 x1 => (d2 x0 (op x1 (op x1 x1))), fun x0 x1 => rfl⟩
  have e194 : ∀ (x0 x1 : M), (d3 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e191 (d1 x0 x1) x1) : (d3 (d1 x0 x1) x1) = (d2 (d1 x0 x1) (op x1 (op x1 x1)))).trans ((e190 x1 x0) : (d2 (d1 x0 x1) (op x1 (op x1 x1))) = x0))
  have e270 : ∀ (x0 x1 : M), (op x0 (d1 x0 x1)) = (d3 (d2 x1 x1) x1) := fun x0 x1 => (((e194 (op x0 (d1 x0 x1)) x1).symm : (op x0 (d1 x0 x1)) = (d3 (d1 (op x0 (d1 x0 x1)) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e180 x0 x1)) : (d3 (d1 (op x0 (d1 x0 x1)) x1) x1) = (d3 (d2 x1 x1) x1)))
  have e315 : ∀ (x0 x1 : M), (i1 (d3 (d2 x0 x0) x0) (op x0 (op x0 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op x0 (op x0 x0)))) (e270 x1 x0).symm) : (i1 (d3 (d2 x0 x0) x0) (op x0 (op x0 x0))) = (i1 (op x1 (d1 x1 x0)) (op x0 (op x0 x0)))).trans ((e41 x1 x0) : (i1 (op x1 (d1 x1 x0)) (op x0 (op x0 x0))) = x1))
  intro ua ub
  exact (e315 ua ua).symm.trans (e315 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 (op x2 x2)))) (op x0 (op x0 x2))) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

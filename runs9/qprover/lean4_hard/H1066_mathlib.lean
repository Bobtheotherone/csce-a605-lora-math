import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x1)) (op (op (op x0 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x1)) (op (op (op x0 x2) x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x0)) (op (op (op x1 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x0)) (op (op (op x1 x2) x0) x0))) = x1)
    have s2_4 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x0)) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x0)) (op (op h x0) x0)))) (s2_3 x1 x2 x0).symm) : (op x0 (op (op x1 (op x0 x0)) (op (op x2 x0) x0))) = (op x0 (op (op x1 (op x0 x0)) (op (op (op x1 (op (op x2 (op x1 x1)) (op (op (op x2 x0) x1) x1))) x0) x0)))).trans ((s2_3 x0 x1 (op (op x2 (op x1 x1)) (op (op (op x2 x0) x1) x1))) : (op x0 (op (op x1 (op x0 x0)) (op (op (op x1 (op (op x2 (op x1 x1)) (op (op (op x2 x0) x1) x1))) x0) x0))) = x1))
    have s2_8 : c900 = c901 := ((((s2_7 c910 c900 c900).symm : c900 = (op c910 (op (op c900 (op c910 c910)) (op (op c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c900 c910) c910)))) s2_4) : (op c910 (op (op c900 (op c910 c910)) (op (op c900 c910) c910))) = (op c910 (op (op c901 (op c910 c910)) (op (op c900 c910) c910))))).trans ((s2_7 c910 c901 c900) : (op c910 (op (op c901 (op c910 c910)) (op (op c900 c910) c910))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x1)) x1) x0 (e2 x1 (op x0 (op x1 x1)))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x0)) (op (op (op x1 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x0)) (op (op (op x1 x2) x0) x0))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 x1)) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x1)) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op x0 x0)) (op (op (op (op x0 x3) x2) x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op x0 x0)) (op (op (op h x2) x0) x0)), (e4 x0 h x2)⟩) (op (op (op x0 x3) (op x0 x0)) (op (op (op (op x0 x3) x2) x0) x0)) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x1)) (op (op (op x0 x0) x1) x1)) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) (op (op (op x0 x0) x1) x1)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e10 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op x0 x0)) (op (op (op x1 x1) x0) x0)))).trans ((e4 x0 x1 x1) : (op x0 (op (op x1 (op x0 x0)) (op (op (op x1 x1) x0) x0))) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e10 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op x0 x0)) (op (op (op (op x0 x1) (op x0 x1)) x0) x0))).trans ((e9 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op x0 x0)) (op (op (op (op x0 x1) (op x0 x1)) x0) x0)) = x1))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 x0)) (op (op (op (op x0 x1) x2) x0) x0)) = x1 := fun x0 x1 x2 => ((e9 x0 x2 x1) : (op (op (op x0 x1) (op x0 x0)) (op (op (op (op x0 x1) x2) x0) x0)) = x1)
  have e21 : ∀ (x0 x1 : M), (op x0 x0) = (d1 x1 (i1 x1 x0)) := fun x0 x1 => (((e13 (i1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (d1 (op (i1 x1 x0) (op x0 x0)) (i1 x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (i1 x1 x0))) (e5 x1 x0)) : (d1 (op (i1 x1 x0) (op x0 x0)) (i1 x1 x0)) = (d1 x1 (i1 x1 x0))))
  have e25 : ∀ (x0 x1 x2 : M), (i1 (op x0 (d1 x1 (i1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (op x0 h) x2)) (e21 x2 x1).symm) : (i1 (op x0 (d1 x1 (i1 x1 x2))) x2) = (i1 (op x0 (op x2 x2)) x2)).trans ((e6 x0 x2) : (i1 (op x0 (op x2 x2)) x2) = x0))
  obtain ⟨d2, e44⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (d1 x0 (i1 x0 x1))) := ⟨fun x0 x1 => (op x0 (d1 x0 (i1 x0 x1))), fun x0 x1 => rfl⟩
  have e46 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e44 x0 x1)) : (i1 (d2 x0 x1) x1) = (i1 (op x0 (d1 x0 (i1 x0 x1))) x1)).trans ((e25 x0 x0 x1) : (i1 (op x0 (d1 x0 (i1 x0 x1))) x1) = x0))
  have e51 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e46 x0 x1).symm) : (op x0 (op x1 x1)) = (op (i1 (d2 x0 x1) x1) (op x1 x1))).trans ((e5 (d2 x0 x1) x1) : (op (i1 (d2 x0 x1) x1) (op x1 x1)) = (d2 x0 x1)))
  have e91 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 x1) x0) (op (op (op (op x0 x1) x2) x0) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (op (op (op x0 x1) x2) x0) x0))) (e51 (op x0 x1) x0).symm) : (op (d2 (op x0 x1) x0) (op (op (op (op x0 x1) x2) x0) x0)) = (op (op (op x0 x1) (op x0 x0)) (op (op (op (op x0 x1) x2) x0) x0))).trans ((e14 x0 x1 x2) : (op (op (op x0 x1) (op x0 x0)) (op (op (op (op x0 x1) x2) x0) x0)) = x1))
  have e93 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 x1) x0) (op (op x2 x0) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 (op x0 x1) x0) (op (op h x0) x0))) (e12 (op x0 x1) x2).symm) : (op (d2 (op x0 x1) x0) (op (op x2 x0) x0)) = (op (d2 (op x0 x1) x0) (op (op (op (op x0 x1) (d1 x2 (op x0 x1))) x0) x0))).trans ((e91 x0 x1 (d1 x2 (op x0 x1))) : (op (d2 (op x0 x1) x0) (op (op (op (op x0 x1) (d1 x2 (op x0 x1))) x0) x0)) = x1))
  have e108 : ∀ (x0 x2 x3 : M), (d2 (op x0 (op x3 (op (op x2 x0) x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op (op x2 x0) x0))) (fun (h : M) => ⟨(d2 (op x0 h) x0), (e93 x0 h x2)⟩) (d2 (op x0 (op x3 (op (op x2 x0) x0))) x0) x3 (e93 x0 (op x3 (op (op x2 x0) x0)) x2)
  have e109 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 (op (op x2 x0) x0))) x0) = x1 := fun x0 x1 x2 => ((e108 x0 x2 x1) : (d2 (op x0 (op x1 (op (op x2 x0) x0))) x0) = x1)
  obtain ⟨d3, e127⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op x0 (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e128 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) x1)) = (d3 x0 x1) := fun x0 x1 => ((e127 x0 x1).symm : (op x0 (op (op x0 x1) x1)) = (d3 x0 x1))
  have e129 : ∀ (x0 x1 : M), (d2 (op x0 (d3 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e127 x1 x0)) : (d2 (op x0 (d3 x1 x0)) x0) = (d2 (op x0 (op x1 (op (op x1 x0) x0))) x0)).trans ((e109 x0 x1 x1) : (d2 (op x0 (op x1 (op (op x1 x0) x0))) x0) = x1))
  have e146 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x2)) = (d3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (op x1 x2) x2))) (e129 x2 x0).symm) : (op x0 (op (op x1 x2) x2)) = (op (d2 (op x2 (d3 x0 x2)) x2) (op (op x1 x2) x2))).trans ((e93 x2 (d3 x0 x2) x1) : (op (d2 (op x2 (d3 x0 x2)) x2) (op (op x1 x2) x2)) = (d3 x0 x2)))
  have e156 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d1 (d3 x0 x1) x0) := fun x0 x1 => (((e13 x0 (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d1 (op x0 (op (op x0 x1) x1)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e128 x0 x1)) : (d1 (op x0 (op (op x0 x1) x1)) x0) = (d1 (d3 x0 x1) x0)))
  have e195 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (d1 (d3 x2 x1) x2) := fun x0 x1 x2 => (((e13 x2 (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d1 (op x2 (op (op x0 x1) x1)) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e146 x2 x0 x1)) : (d1 (op x2 (op (op x0 x1) x1)) x2) = (d1 (d3 x2 x1) x2)))
  have e236 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (op (op x2 x1) x1) := fun x0 x1 x2 => (((e156 x0 x1) : (op (op x0 x1) x1) = (d1 (d3 x0 x1) x0)).trans ((e195 x2 x1 x0).symm : (d1 (d3 x0 x1) x0) = (op (op x2 x1) x1)))
  have e276 : ∀ (x0 x1 x2 : M), (d2 (d2 x0 x1) x1) = (d2 (d2 x2 x1) x1) := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (d2 h x1)) (e51 x0 x1).symm) : (d2 (d2 x0 x1) x1) = (d2 (op x0 (op x1 x1)) x1)).trans ((e51 (op x0 (op x1 x1)) x1).symm : (d2 (op x0 (op x1 x1)) x1) = (op (op x0 (op x1 x1)) (op x1 x1)))).trans ((e236 x0 (op x1 x1) x2) : (op (op x0 (op x1 x1)) (op x1 x1)) = (op (op x2 (op x1 x1)) (op x1 x1)))).trans ((congrArg (fun (h : M) => (op h (op x1 x1))) (e51 x2 x1)) : (op (op x2 (op x1 x1)) (op x1 x1)) = (op (d2 x2 x1) (op x1 x1)))).trans ((e51 (d2 x2 x1) x1) : (op (d2 x2 x1) (op x1 x1)) = (d2 (d2 x2 x1) x1)))
  have e296 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x2 x1) := fun x0 x1 x2 => ((((e46 (d2 x0 x1) x1).symm : (d2 x0 x1) = (i1 (d2 (d2 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e276 x2 x1 x0).symm) : (i1 (d2 (d2 x0 x1) x1) x1) = (i1 (d2 (d2 x2 x1) x1) x1))).trans ((e46 (d2 x2 x1) x1) : (i1 (d2 (d2 x2 x1) x1) x1) = (d2 x2 x1)))
  have e302 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e46 x0 x0).symm : x0 = (i1 (d2 x0 x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e296 x1 x0 x0).symm) : (i1 (d2 x0 x0) x0) = (i1 (d2 x1 x0) x0))).trans ((e46 x1 x0) : (i1 (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e302 ua ua).symm.trans (e302 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x1)) (op (op (op x0 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

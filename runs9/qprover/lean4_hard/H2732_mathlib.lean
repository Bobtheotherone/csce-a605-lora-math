import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x1 x1) (op x1 x2)) (op x0 (op x0 x1)))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x1 x1) (op x1 x2)) (op x0 (op x0 x1)))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x0 x0) (op x0 x1)) (op x2 (op x2 x0)))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op (op x0 x0) (op x0 x1)) (op x2 (op x2 x0)))) x0) = x2)
    have s2_4 : (op c900 (op c900 c910)) = (op c901 (op c901 c910)) := (hyp : (op c900 (op c900 c910)) = (op c901 (op c901 c910)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op (op (op c910 c910) (op c910 c900)) (op c900 (op c900 c910)))) c910)).trans ((congrArg (fun (h : M) => (op (op c910 (op (op (op c910 c910) (op c910 c900)) h)) c910)) s2_4) : (op (op c910 (op (op (op c910 c910) (op c910 c900)) (op c900 (op c900 c910)))) c910) = (op (op c910 (op (op (op c910 c910) (op c910 c900)) (op c901 (op c901 c910)))) c910))).trans ((s2_3 c910 c900 c901) : (op (op c910 (op (op (op c910 c910) (op c910 c900)) (op c901 (op c901 c910)))) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x0 x1)) x1) x0 (e2 x1 (op x0 (op x0 x1)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x0 x0) (op x0 x1)) (op x2 (op x2 x0)))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op (op x0 x0) (op x0 x1)) (op x2 (op x2 x0)))) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x1) (op x1 x2)) (op x0 (op x0 x1))) := ⟨fun x0 x1 x2 => (op (op (op x1 x1) (op x1 x2)) (op x0 (op x0 x1))), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x0 x1)) (op x2 (op x2 x0))) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e14 x2 x0 x1).symm : (op (op (op x0 x0) (op x0 x1)) (op x2 (op x2 x0))) = (d1 x2 x0 x1))
  have e28 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x0 x1)) x2) = (d1 (i1 x2 x0) x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (op x0 x1)) h)) (e7 x2 x0).symm) : (op (op (op x0 x0) (op x0 x1)) x2) = (op (op (op x0 x0) (op x0 x1)) (op (i1 x2 x0) (op (i1 x2 x0) x0)))).trans ((e15 x0 x1 (i1 x2 x0)) : (op (op (op x0 x0) (op x0 x1)) (op (i1 x2 x0) (op (i1 x2 x0) x0))) = (d1 (i1 x2 x0) x0 x1)))
  have e37 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0 x2)) x0) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 (d1 h x0 x2)) x0)) (e8 x1 x0).symm) : (op (op x0 (d1 x1 x0 x2)) x0) = (op (op x0 (d1 (i1 (op x1 (op x1 x0)) x0) x0 x2)) x0)).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (e28 x0 x2 (op x1 (op x1 x0))).symm) : (op (op x0 (d1 (i1 (op x1 (op x1 x0)) x0) x0 x2)) x0) = (op (op x0 (op (op (op x0 x0) (op x0 x2)) (op x1 (op x1 x0)))) x0))).trans ((e6 x0 x2 x1) : (op (op x0 (op (op (op x0 x0) (op x0 x2)) (op x1 (op x1 x0)))) x0) = x1))
  have e38 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x3 x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e37 x0 h x2)⟩) (op x0 (d1 (op x3 x0) x0 x2)) x3 (e37 x0 (op x3 x0) x2)
  obtain ⟨d2, e39⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e39 x1 x0).symm : (op x0 (d1 x1 x0 x1)) = (d2 x1 x0))
  have e41 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e39 x0 x1)) : (op (d2 x0 x1) x1) = (op (op x1 (d1 x0 x1 x0)) x1)).trans ((e37 x1 x0 x0) : (op (op x1 (d1 x0 x1 x0)) x1) = x0))
  have e42 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e39 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op x1 (d1 (op x0 x1) x1 (op x0 x1)))).trans ((e38 x1 (op x0 x1) x0) : (op x1 (d1 (op x0 x1) x1 (op x0 x1))) = x0))
  have e43 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x1 x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e38 x0 x2 x1) : (op x0 (d1 (op x1 x0) x0 x2)) = x1)
  have e44 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x3) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(d1 h x0 x2), (e37 x0 h x2)⟩) (d1 (op (op x0 x3) x0) x0 x2) x3 (e37 x0 (op (op x0 x3) x0) x2)
  have e45 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e44 x0 x2 x1) : (d1 (op (op x0 x1) x0) x0 x2) = x1)
  have e55 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 x1)) = (d2 (d1 (i1 x2 x0) x0 x1) x2) := fun x0 x1 x2 => (((e42 (op (op x0 x0) (op x0 x1)) x2).symm : (op (op x0 x0) (op x0 x1)) = (d2 (op (op (op x0 x0) (op x0 x1)) x2) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e28 x0 x1 x2)) : (d2 (op (op (op x0 x0) (op x0 x1)) x2) x2) = (d2 (d1 (i1 x2 x0) x0 x1) x2)))
  have e60 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d1 x0 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x1 x0))) (e40 x1 x0).symm) : (d2 (d2 x0 x1) (d1 x0 x1 x0)) = (d2 (op x1 (d1 x0 x1 x0)) (d1 x0 x1 x0))).trans ((e42 x1 (d1 x0 x1 x0)) : (d2 (op x1 (d1 x0 x1 x0)) (d1 x0 x1 x0)) = x1))
  have e68 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x0 x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x0 x1) x1 x2))) (e43 x1 x0 x2).symm) : (d2 x0 (d1 (op x0 x1) x1 x2)) = (d2 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2))).trans ((e42 x1 (d1 (op x0 x1) x1 x2)) : (d2 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2)) = x1))
  have e74 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e37 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op x1 (d1 x0 x1 x3)) x1) x1 x2)).trans ((e45 x1 (d1 x0 x1 x3) x2) : (d1 (op (op x1 (d1 x0 x1 x3)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e103 : ∀ (x0 x2 x3 : M), (d1 (op x0 (d2 x0 x3)) (d2 x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op x0 h) h x2), (e68 x0 h x2)⟩) (d1 (op x0 (d2 x0 x3)) (d2 x0 x3) x2) x3 (e68 x0 (d2 x0 x3) x2)
  obtain ⟨d3, e104⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e105 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1 x1) = (d3 x1 x0) := fun x0 x1 => ((e104 x1 x0).symm : (d1 (op x0 x1) x1 x1) = (d3 x1 x0))
  have e106 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e104 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x0 x1) x1 x1))).trans ((e68 x0 x1 x1) : (d2 x0 (d1 (op x0 x1) x1 x1)) = x1))
  have e107 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e104 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op x0 (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1))).trans ((e103 x0 (d2 x0 x1) x1) : (d1 (op x0 (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e113 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e106 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d2 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e41 x1 (d3 x0 x1)) : (op (d2 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e117 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d3 x1 (d2 x0 x1)) := fun x0 x1 => (((e107 (d2 x0 x1) (d1 x0 x1 x0)).symm : (d1 x0 x1 x0) = (d3 (d2 (d2 x0 x1) (d1 x0 x1 x0)) (d2 x0 x1))).trans ((congrArg (fun (h : M) => (d3 h (d2 x0 x1))) (e60 x0 x1)) : (d3 (d2 (d2 x0 x1) (d1 x0 x1 x0)) (d2 x0 x1)) = (d3 x1 (d2 x0 x1))))
  have e121 : ∀ (x0 x1 : M), (d3 x0 (d2 x1 x0)) = (d1 x1 x0 x0) := fun x0 x1 => (((e105 (d2 x1 x0) x0).symm : (d3 x0 (d2 x1 x0)) = (d1 (op (d2 x1 x0) x0) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e41 x1 x0)) : (d1 (op (d2 x1 x0) x0) x0 x0) = (d1 x1 x0 x0)))
  have e154 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d1 x0 x1 x1) := fun x0 x1 => (((e117 x0 x1) : (d1 x0 x1 x0) = (d3 x1 (d2 x0 x1))).trans ((e121 x1 x0) : (d3 x1 (d2 x0 x1)) = (d1 x0 x1 x1)))
  have e155 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((e154 x0 x1).symm : (d1 x0 x1 x1) = (d1 x0 x1 x0)).trans ((e74 x0 x1 x0 x2) : (d1 x0 x1 x0) = (d1 x0 x1 x2)))
  have e869 : ∀ (x0 x1 x2 : M), (op (op x0 x0) x1) = (d2 (d1 (i1 x2 x0) x0 x0) x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 x0) h)) (e113 x0 x1).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (op x0 (d3 x0 x1)))).trans ((e55 x0 (d3 x0 x1) x2) : (op (op x0 x0) (op x0 (d3 x0 x1))) = (d2 (d1 (i1 x2 x0) x0 (d3 x0 x1)) x2))).trans ((congrArg (fun (h : M) => (d2 h x2)) (e155 (i1 x2 x0) x0 (d3 x0 x1)).symm) : (d2 (d1 (i1 x2 x0) x0 (d3 x0 x1)) x2) = (d2 (d1 (i1 x2 x0) x0 x0) x2)))
  have e956 : ∀ (x0 x1 x2 : M), (d2 (d1 (i1 x0 x1) x1 x1) x0) = x2 := fun x0 x1 x2 => (((e869 x1 (d3 (op x1 x1) x2) x0).symm : (d2 (d1 (i1 x0 x1) x1 x1) x0) = (op (op x1 x1) (d3 (op x1 x1) x2))).trans ((e113 (op x1 x1) x2) : (op (op x1 x1) (d3 (op x1 x1) x2)) = x2))
  intro ua ub
  exact (e956 ua ua ua).symm.trans (e956 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x1 x1) (op x1 x2)) (op x0 (op x0 x1)))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

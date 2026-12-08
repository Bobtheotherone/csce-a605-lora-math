import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 x1) (op (op (op x2 x1) x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 x1) (op (op (op x2 x1) x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 x0) (op (op (op x2 x0) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 x0) (op (op (op x2 x0) x0) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 c910) (op (op c900 c910) (op (op (op c900 c910) c910) c910)))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op h (op (op (op c900 c910) c910) c910)))) s2_4) : (op (op c910 c910) (op (op c900 c910) (op (op (op c900 c910) c910) c910))) = (op (op c910 c910) (op (op c901 c910) (op (op (op c900 c910) c910) c910))))).trans ((s2_3 c910 c901 c900) : (op (op c910 c910) (op (op c901 c910) (op (op (op c900 c910) c910) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 x0) (op (op (op x2 x0) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 x0) (op (op (op x2 x0) x0) x0))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x0) x3) x0) (op (op (op x2 x0) x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (op h x0) (op (op (op x2 x0) x0) x0)), (e4 x0 h x2)⟩) (op (op (op (op x0 x0) x3) x0) (op (op (op x2 x0) x0) x0)) x3 (e4 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op (op (op x0 x1) x1) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op (op x0 x1) x1) x1)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e10 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x0) x0) x0)))).trans ((e4 x0 x1 x1) : (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x0) x0) x0))) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op (op (op (op x0 x0) x1) x0) (op (op (op (op (op x0 x0) x1) x0) x0) x0))).trans ((e9 x0 (op (op x0 x0) x1) x1) : (op (op (op (op x0 x0) x1) x0) (op (op (op (op (op x0 x0) x1) x0) x0) x0)) = x1))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) x0) (op (op (op x2 x0) x0) x0)) = x1 := fun x0 x1 x2 => ((e9 x0 x2 x1) : (op (op (op (op x0 x0) x1) x0) (op (op (op x2 x0) x0) x0)) = x1)
  have e21 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e6 (op x0 x0) (d1 x1 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e12 x0 x1)) : (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e38 : ∀ (x0 x1 x2 : M), (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op h x2) x1)) (e21 x1 x0).symm) : (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = (d1 (op (op x1 x1) x2) x1)).trans ((e13 x1 x2) : (d1 (op (op x1 x1) x2) x1) = x2))
  obtain ⟨d2, e47⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i1 x0 (d1 x0 x1)) x0) := ⟨fun x0 x1 => (op (i1 x0 (d1 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e49 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e47 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (i1 x0 (d1 x0 x1)) x0) x1)).trans ((e38 x0 x1 x0) : (d1 (op (i1 x0 (d1 x0 x1)) x0) x1) = x0))
  have e54 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e49 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d1 (d2 x1 x0) x0))).trans ((e12 x0 (d2 x1 x0)) : (op (op x0 x0) (d1 (d2 x1 x0) x0)) = (d2 x1 x0)))
  have e93 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) x1) (op (op (op x2 x1) x1) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (op (op (op x2 x1) x1) x1))) (e54 x1 x0).symm) : (op (op (d2 x0 x1) x1) (op (op (op x2 x1) x1) x1)) = (op (op (op (op x1 x1) x0) x1) (op (op (op x2 x1) x1) x1))).trans ((e14 x1 x0 x2) : (op (op (op (op x1 x1) x0) x1) (op (op (op x2 x1) x1) x1)) = x0))
  have e94 : ∀ (x1 x2 x3 : M), (op (d2 (op x3 (op (op (op x2 x1) x1) x1)) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op (op (op x2 x1) x1) x1))) (fun (h : M) => ⟨(op (d2 h x1) x1), (e93 h x1 x2)⟩) (op (d2 (op x3 (op (op (op x2 x1) x1) x1)) x1) x1) x3 (e93 (op x3 (op (op (op x2 x1) x1) x1)) x1 x2)
  have e95 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 (op (op (op x1 x2) x2) x2)) x2) x2) = x0 := fun x0 x1 x2 => ((e94 x2 x1 x0) : (op (d2 (op x0 (op (op (op x1 x2) x2) x2)) x2) x2) = x0)
  have e98 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) x1) (op (op x2 x1) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d2 x0 x1) x1) (op (op h x1) x1))) (e5 x2 x1).symm) : (op (op (d2 x0 x1) x1) (op (op x2 x1) x1)) = (op (op (d2 x0 x1) x1) (op (op (op (i1 x2 x1) x1) x1) x1))).trans ((e93 x0 x1 (i1 x2 x1)) : (op (op (d2 x0 x1) x1) (op (op (op (i1 x2 x1) x1) x1) x1)) = x0))
  obtain ⟨d3, e108⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (op (op x0 x1) x1) x1)) := ⟨fun x0 x1 => (op x0 (op (op (op x0 x1) x1) x1)), fun x0 x1 => rfl⟩
  have e109 : ∀ (x0 x1 : M), (op x0 (op (op (op x0 x1) x1) x1)) = (d3 x0 x1) := fun x0 x1 => ((e108 x0 x1).symm : (op x0 (op (op (op x0 x1) x1) x1)) = (d3 x0 x1))
  have e110 : ∀ (x0 x1 : M), (op (d2 (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 h x1) x1)) (e108 x0 x1)) : (op (d2 (d3 x0 x1) x1) x1) = (op (d2 (op x0 (op (op (op x0 x1) x1) x1)) x1) x1)).trans ((e95 x0 x0 x1) : (op (d2 (op x0 (op (op (op x0 x1) x1) x1)) x1) x1) = x0))
  have e128 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((e6 (d2 (d3 x0 x1) x1) x1).symm : (d2 (d3 x0 x1) x1) = (i1 (op (d2 (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e110 x0 x1)) : (i1 (op (d2 (d3 x0 x1) x1) x1) x1) = (i1 x0 x1)))
  have e287 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d2 x0 x1) x1) (op h x1))) (e5 x2 x1).symm) : (op (op (d2 x0 x1) x1) (op x2 x1)) = (op (op (d2 x0 x1) x1) (op (op (i1 x2 x1) x1) x1))).trans ((e98 x0 x1 (i1 x2 x1)) : (op (op (d2 x0 x1) x1) (op (op (i1 x2 x1) x1) x1)) = x0))
  have e315 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d2 x0 x1) x1) h)) (e5 x2 x1).symm) : (op (op (d2 x0 x1) x1) x2) = (op (op (d2 x0 x1) x1) (op (i1 x2 x1) x1))).trans ((e287 x0 x1 (i1 x2 x1)) : (op (op (d2 x0 x1) x1) (op (i1 x2 x1) x1)) = x0))
  have e389 : ∀ (x1 x2 x3 : M), (op (d2 (op x3 x2) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (d2 h x1) x1), (e315 h x1 x2)⟩) (op (d2 (op x3 x2) x1) x1) x3 (e315 (op x3 x2) x1 x2)
  obtain ⟨d4, e390⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (d2 x0 x0) x0) := ⟨fun x0 => (op (d2 x0 x0) x0), fun x0 => rfl⟩
  have e392 : ∀ (x0 x1 : M), (op (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e390 x0)) : (op (d4 x0) x1) = (op (op (d2 x0 x0) x0) x1)).trans ((e315 x0 x0 x1) : (op (op (d2 x0 x0) x0) x1) = x0))
  have e393 : ∀ (x0 x1 : M), (d4 (op x0 x1)) = x0 := fun x0 x1 => (((e390 (op x0 x1)) : (d4 (op x0 x1)) = (op (d2 (op x0 x1) (op x0 x1)) (op x0 x1))).trans ((e389 (op x0 x1) x1 x0) : (op (d2 (op x0 x1) (op x0 x1)) (op x0 x1)) = x0))
  have e412 : ∀ (x0 x1 : M), (i1 x0 x1) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e392 x0 x1).symm) : (i1 x0 x1) = (i1 (op (d4 x0) x1) x1)).trans ((e6 (d4 x0) x1) : (i1 (op (d4 x0) x1) x1) = (d4 x0)))
  have e415 : ∀ (x0 x1 : M), (d3 (d4 x0) x1) = x0 := fun x0 x1 => (((e109 (d4 x0) x1).symm : (d3 (d4 x0) x1) = (op (d4 x0) (op (op (op (d4 x0) x1) x1) x1))).trans ((e392 x0 (op (op (op (d4 x0) x1) x1) x1)) : (op (d4 x0) (op (op (op (d4 x0) x1) x1) x1)) = x0))
  have e433 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e393 x0 x2).symm) : (op x0 x1) = (op (d4 (op x0 x2)) x1)).trans ((e392 (op x0 x2) x1) : (op (d4 (op x0 x2)) x1) = (op x0 x2)))
  have e443 : ∀ (x0 x1 : M), (d2 x0 x1) = (d4 (d4 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e415 x0 x1).symm) : (d2 x0 x1) = (d2 (d3 (d4 x0) x1) x1)).trans ((e128 (d4 x0) x1) : (d2 (d3 (d4 x0) x1) x1) = (i1 (d4 x0) x1))).trans ((e412 (d4 x0) x1) : (i1 (d4 x0) x1) = (d4 (d4 x0))))
  have e470 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x2 x1) := fun x0 x1 x2 => ((((e54 x1 x0).symm : (d2 x0 x1) = (op (op x1 x1) x0)).trans ((e433 (op x1 x1) x0 x2) : (op (op x1 x1) x0) = (op (op x1 x1) x2))).trans ((e54 x1 x2) : (op (op x1 x1) x2) = (d2 x2 x1)))
  have e488 : ∀ (x0 x1 : M), (d1 (d4 (d4 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e443 x0 x1).symm) : (d1 (d4 (d4 x0)) x1) = (d1 (d2 x0 x1) x1)).trans ((e49 x0 x1) : (d1 (d2 x0 x1) x1) = x0))
  have e505 : ∀ (x0 x1 : M), (d4 (d4 x0)) = (d4 (d4 x1)) := fun x0 x1 => ((((e443 x0 x0).symm : (d4 (d4 x0)) = (d2 x0 x0)).trans ((e470 x0 x0 x1) : (d2 x0 x0) = (d2 x1 x0))).trans ((e443 x1 x0) : (d2 x1 x0) = (d4 (d4 x1))))
  have e508 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e488 x0 x0).symm : x0 = (d1 (d4 (d4 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e505 x1 x0).symm) : (d1 (d4 (d4 x0)) x0) = (d1 (d4 (d4 x1)) x0))).trans ((e488 x1 x0) : (d1 (d4 (d4 x1)) x0) = x1))
  intro ua ub
  exact (e508 ua ua).symm.trans (e508 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 x1) (op (op (op x2 x1) x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

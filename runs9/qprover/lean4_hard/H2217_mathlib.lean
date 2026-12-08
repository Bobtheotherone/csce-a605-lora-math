import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x1 (op x2 x3))) (op x1 x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x1 (op x2 x3))) (op x1 x0)) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x0 (op x1 x2))) (op x0 x3)) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x0 (op x1 x2))) (op x0 x3)) (op x0 x0)) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op c910 (op c910 (op c900 c900))) (op c910 c900)) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c910 (op c900 c900))) h) (op c910 c910))) s2_4) : (op (op (op c910 (op c910 (op c900 c900))) (op c910 c900)) (op c910 c910)) = (op (op (op c910 (op c910 (op c900 c900))) (op c910 c901)) (op c910 c910)))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op c910 (op c910 (op c900 c900))) (op c910 c901)) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x0 (op x1 x2))) (op x0 x3)) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x0 (op x1 x2))) (op x0 x3)) (op x0 x0)) = x3)
  have e5 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x2 x4 : M), (op (op x0 (op x0 (op x1 x2))) (op x0 (op x4 (op x0 x0)))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op x0 (op x0 (op x1 x2))) (op x0 h)), (e4 x0 x1 x2 h)⟩) (op (op x0 (op x0 (op x1 x2))) (op x0 (op x4 (op x0 x0)))) x4 (e4 x0 x1 x2 (op x4 (op x0 x0)))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x1 (op x0 x0))) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x1 (op x0 x0))) (op x1 x0)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e10 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op x1 (op x1 (op x0 x0))) (op x1 x0)) (op x1 x1))).trans ((e4 x1 x0 x0 x0) : (op (op (op x1 (op x1 (op x0 x0))) (op x1 x0)) (op x1 x1)) = x0))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e10 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op x1 (op x1 (op (op x0 (op x1 x1)) (op x0 (op x1 x1))))) (op x1 (op x0 (op x1 x1))))).trans ((e9 x1 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x0) : (op (op x1 (op x1 (op (op x0 (op x1 x1)) (op x0 (op x1 x1))))) (op x1 (op x0 (op x1 x1)))) = x0))
  have e14 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x0 (op x1 x2))) (op x0 (op x3 (op x0 x0)))) = x3 := fun x0 x1 x2 x3 => ((e9 x0 x1 x2 x3) : (op (op x0 (op x0 (op x1 x2))) (op x0 (op x3 (op x0 x0)))) = x3)
  have e21 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e6 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e12 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e44 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e21 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e13 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  obtain ⟨d2, e54⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e56 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e54 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e44 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e61 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e56 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d2 x0 x1) x1) (op x1 x1))).trans ((e12 (d2 x0 x1) x1) : (op (d1 (d2 x0 x1) x1) (op x1 x1)) = (d2 x0 x1)))
  have e89 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x0 (op x1 x2))) (op x0 (d2 x3 x0))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x0 (op x1 x2))) (op x0 h))) (e61 x3 x0).symm) : (op (op x0 (op x0 (op x1 x2))) (op x0 (d2 x3 x0))) = (op (op x0 (op x0 (op x1 x2))) (op x0 (op x3 (op x0 x0))))).trans ((e14 x0 x1 x2 x3) : (op (op x0 (op x0 (op x1 x2))) (op x0 (op x3 (op x0 x0)))) = x3))
  have e90 : ∀ (x0 x1 x2 x4 : M), (op x0 (d2 (op (op x0 (op x0 (op x1 x2))) x4) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op x0 (op x0 (op x1 x2))) h)) (fun (h : M) => ⟨(op x0 (d2 h x0)), (e89 x0 x1 x2 h)⟩) (op x0 (d2 (op (op x0 (op x0 (op x1 x2))) x4) x0)) x4 (e89 x0 x1 x2 (op (op x0 (op x0 (op x1 x2))) x4))
  have e91 : ∀ (x0 x1 x2 x3 : M), (op x0 (d2 (op (op x0 (op x0 (op x1 x2))) x3) x0)) = x3 := fun x0 x1 x2 x3 => ((e90 x0 x1 x2 x3) : (op x0 (d2 (op (op x0 (op x0 (op x1 x2))) x3) x0)) = x3)
  have e94 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (op x0 (d2 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x0 h)) (op x0 (d2 x2 x0)))) (e5 x0 x1).symm) : (op (op x0 (op x0 x1)) (op x0 (d2 x2 x0))) = (op (op x0 (op x0 (op x0 (i1 x1 x0)))) (op x0 (d2 x2 x0)))).trans ((e89 x0 x0 (i1 x1 x0) x2) : (op (op x0 (op x0 (op x0 (i1 x1 x0)))) (op x0 (d2 x2 x0))) = x2))
  obtain ⟨d3, e101⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (op x1 (op x0 x0))) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 (op x0 x0))) x0), fun x0 x1 => rfl⟩
  have e102 : ∀ (x0 x1 : M), (op (op x0 (d2 x0 x1)) x1) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x1)) (e61 x0 x1).symm) : (op (op x0 (d2 x0 x1)) x1) = (op (op x0 (op x0 (op x1 x1))) x1)).trans ((e101 x1 x0).symm : (op (op x0 (op x0 (op x1 x1))) x1) = (d3 x1 x0)))
  have e103 : ∀ (x0 x1 : M), (op x0 (d2 (d3 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d2 h x0))) (e101 x1 x0)) : (op x0 (d2 (d3 x1 x0) x0)) = (op x0 (d2 (op (op x0 (op x0 (op x1 x1))) x1) x0))).trans ((e91 x0 x1 x1 x1) : (op x0 (d2 (op (op x0 (op x0 (op x1 x1))) x1) x0)) = x1))
  have e119 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((e6 x1 (d2 (d3 x0 x1) x1)).symm : (d2 (d3 x0 x1) x1) = (i1 (op x1 (d2 (d3 x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e103 x1 x0)) : (i1 (op x1 (d2 (d3 x0 x1) x1)) x1) = (i1 x0 x1)))
  have e243 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (d2 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x0 (d2 x2 x0)))) (e5 x0 x1).symm) : (op (op x0 x1) (op x0 (d2 x2 x0))) = (op (op x0 (op x0 (i1 x1 x0))) (op x0 (d2 x2 x0)))).trans ((e94 x0 (i1 x1 x0) x2) : (op (op x0 (op x0 (i1 x1 x0))) (op x0 (d2 x2 x0))) = x2))
  have e265 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d2 x2 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (d2 x2 x1)))) (e5 x1 x0).symm) : (op x0 (op x1 (d2 x2 x1))) = (op (op x1 (i1 x0 x1)) (op x1 (d2 x2 x1)))).trans ((e243 x1 (i1 x0 x1) x2) : (op (op x1 (i1 x0 x1)) (op x1 (d2 x2 x1))) = x2))
  have e330 : ∀ (x0 x1 x3 : M), (op x1 (d2 (op x0 x3) x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x1 (d2 h x1)), (e265 x0 x1 h)⟩) (op x1 (d2 (op x0 x3) x1)) x3 (e265 x0 x1 (op x0 x3))
  obtain ⟨d4, e331⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op x0 (d2 x0 x0)) := ⟨fun x0 => (op x0 (d2 x0 x0)), fun x0 => rfl⟩
  have e333 : ∀ (x0 x1 : M), (op x0 (d4 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e331 x1)) : (op x0 (d4 x1)) = (op x0 (op x1 (d2 x1 x1)))).trans ((e265 x0 x1 x1) : (op x0 (op x1 (d2 x1 x1))) = x1))
  have e334 : ∀ (x0 x1 : M), (d4 (op x0 x1)) = x1 := fun x0 x1 => (((e331 (op x0 x1)) : (d4 (op x0 x1)) = (op (op x0 x1) (d2 (op x0 x1) (op x0 x1)))).trans ((e330 x0 (op x0 x1) x1) : (op (op x0 x1) (d2 (op x0 x1) (op x0 x1))) = x1))
  have e349 : ∀ (x0 x1 : M), (i1 x0 x1) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e333 x1 x0).symm) : (i1 x0 x1) = (i1 (op x1 (d4 x0)) x1)).trans ((e6 x1 (d4 x0)) : (i1 (op x1 (d4 x0)) x1) = (d4 x0)))
  have e352 : ∀ (x0 x1 : M), (d3 (d4 x0) x1) = x0 := fun x0 x1 => (((e102 x1 (d4 x0)).symm : (d3 (d4 x0) x1) = (op (op x1 (d2 x1 (d4 x0))) (d4 x0))).trans ((e333 (op x1 (d2 x1 (d4 x0))) x0) : (op (op x1 (d2 x1 (d4 x0))) (d4 x0)) = x0))
  have e369 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e334 x2 x1).symm) : (op x0 x1) = (op x0 (d4 (op x2 x1)))).trans ((e333 x0 (op x2 x1)) : (op x0 (d4 (op x2 x1))) = (op x2 x1)))
  have e379 : ∀ (x0 x1 : M), (d2 x0 x1) = (d4 (d4 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e352 x0 x1).symm) : (d2 x0 x1) = (d2 (d3 (d4 x0) x1) x1)).trans ((e119 (d4 x0) x1) : (d2 (d3 (d4 x0) x1) x1) = (i1 (d4 x0) x1))).trans ((e349 (d4 x0) x1) : (i1 (d4 x0) x1) = (d4 (d4 x0))))
  have e401 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x2 x1) := fun x0 x1 x2 => ((((e61 x0 x1).symm : (d2 x0 x1) = (op x0 (op x1 x1))).trans ((e369 x0 (op x1 x1) x2) : (op x0 (op x1 x1)) = (op x2 (op x1 x1)))).trans ((e61 x2 x1) : (op x2 (op x1 x1)) = (d2 x2 x1)))
  have e414 : ∀ (x0 x1 : M), (d1 (d4 (d4 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e379 x0 x1).symm) : (d1 (d4 (d4 x0)) x1) = (d1 (d2 x0 x1) x1)).trans ((e56 x0 x1) : (d1 (d2 x0 x1) x1) = x0))
  have e431 : ∀ (x0 x1 : M), (d4 (d4 x0)) = (d4 (d4 x1)) := fun x0 x1 => ((((e379 x0 x0).symm : (d4 (d4 x0)) = (d2 x0 x0)).trans ((e401 x0 x0 x1) : (d2 x0 x0) = (d2 x1 x0))).trans ((e379 x1 x0) : (d2 x1 x0) = (d4 (d4 x1))))
  have e434 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e414 x0 x0).symm : x0 = (d1 (d4 (d4 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e431 x1 x0).symm) : (d1 (d4 (d4 x0)) x0) = (d1 (d4 (d4 x1)) x0))).trans ((e414 x1 x0) : (d1 (d4 (d4 x1)) x0) = x1))
  intro ua ub
  exact (e434 ua ua).symm.trans (e434 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x1 (op x2 x3))) (op x1 x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

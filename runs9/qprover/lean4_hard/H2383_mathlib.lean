import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x0 (op x1 x0))) (op (op x1 (op x2 (op x3 x1))) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x0 (op x1 x0))) (op (op x1 (op x2 (op x3 x1))) x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 (op x0 x1))) (op (op x0 (op x2 (op x3 x0))) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 (op x1 (op x0 x1))) (op (op x0 (op x2 (op x3 x0))) x0)) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op c910 (op c900 (op c910 c900))) (op (op c910 (op c900 (op c900 c910))) c910))).trans ((congrArg (fun (h : M) => (op (op c910 h) (op (op c910 (op c900 (op c900 c910))) c910))) s2_4) : (op (op c910 (op c900 (op c910 c900))) (op (op c910 (op c900 (op c900 c910))) c910)) = (op (op c910 (op c901 (op c910 c901))) (op (op c910 (op c900 (op c900 c910))) c910)))).trans ((s2_3 c910 c901 c900 c900) : (op (op c910 (op c901 (op c910 c901))) (op (op c910 (op c900 (op c900 c910))) c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 (op x0 x1))) (op (op x0 (op x2 (op x3 x0))) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 (op x1 (op x0 x1))) (op (op x0 (op x2 (op x3 x0))) x0)) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e16 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  obtain ⟨d2, e28⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op x0 (op x1 x0))) := ⟨fun x0 x1 => (op x1 (op x0 (op x1 x0))), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op x0 (op x1 (op x0 x1))) = (d2 x1 x0) := fun x0 x1 => ((e28 x1 x0).symm : (op x0 (op x1 (op x0 x1))) = (d2 x1 x0))
  have e43 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e29 x1 (i1 x0 x1)).symm : (d2 (i1 x0 x1) x1) = (op x1 (op (i1 x0 x1) (op x1 (i1 x0 x1))))).trans ((congrArg (fun (h : M) => (op x1 h)) (e9 x0 x1)) : (op x1 (op (i1 x0 x1) (op x1 (i1 x0 x1)))) = (op x1 x0)))
  have e75 : ∀ (x0 x1 x2 x3 : M), (op (d2 x0 x1) (op (op x1 (op x2 (op x3 x1))) x1)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op (op x1 (op x2 (op x3 x1))) x1))) (e29 x1 x0).symm) : (op (d2 x0 x1) (op (op x1 (op x2 (op x3 x1))) x1)) = (op (op x1 (op x0 (op x1 x0))) (op (op x1 (op x2 (op x3 x1))) x1))).trans ((e8 x1 x0 x2 x3) : (op (op x1 (op x0 (op x1 x0))) (op (op x1 (op x2 (op x3 x1))) x1)) = x0))
  have e76 : ∀ (x1 x2 x3 x4 : M), (d2 (op x4 (op (op x1 (op x2 (op x3 x1))) x1)) x1) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op (op x1 (op x2 (op x3 x1))) x1))) (fun (h : M) => ⟨(d2 h x1), (e75 h x1 x2 x3)⟩) (d2 (op x4 (op (op x1 (op x2 (op x3 x1))) x1)) x1) x4 (e75 (op x4 (op (op x1 (op x2 (op x3 x1))) x1)) x1 x2 x3)
  have e77 : ∀ (x0 x1 x2 x3 : M), (d2 (op x0 (op (op x1 (op x2 (op x3 x1))) x1)) x1) = x0 := fun x0 x1 x2 x3 => ((e76 x1 x2 x3 x0) : (d2 (op x0 (op (op x1 (op x2 (op x3 x1))) x1)) x1) = x0)
  have e100 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (op (op x1 x2) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 x0 x1) (op (op x1 h) x1))) (e75 x2 x1 x0 x0).symm) : (op (d2 x0 x1) (op (op x1 x2) x1)) = (op (d2 x0 x1) (op (op x1 (op (d2 x2 x1) (op (op x1 (op x0 (op x0 x1))) x1))) x1))).trans ((e75 x0 x1 (d2 x2 x1) (op x1 (op x0 (op x0 x1)))) : (op (d2 x0 x1) (op (op x1 (op (d2 x2 x1) (op (op x1 (op x0 (op x0 x1))) x1))) x1)) = x0))
  obtain ⟨d3, e103⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (op x1 (op x0 (op x0 x1))) x1)) := ⟨fun x0 x1 => (op x0 (op (op x1 (op x0 (op x0 x1))) x1)), fun x0 x1 => rfl⟩
  have e105 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e103 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op x0 (op (op x1 (op x0 (op x0 x1))) x1)) x1)).trans ((e77 x0 x1 x0 x0) : (d2 (op x0 (op (op x1 (op x0 (op x0 x1))) x1)) x1) = x0))
  have e176 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (op (d2 x2 x1) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 x0 x1) (op h x1))) (e29 x1 x2).symm) : (op (d2 x0 x1) (op (d2 x2 x1) x1)) = (op (d2 x0 x1) (op (op x1 (op x2 (op x1 x2))) x1))).trans ((e100 x0 x1 (op x2 (op x1 x2))) : (op (d2 x0 x1) (op (op x1 (op x2 (op x1 x2))) x1)) = x0))
  have e282 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 x0 x1) (op h x1))) (e105 x2 x1).symm) : (op (d2 x0 x1) (op x2 x1)) = (op (d2 x0 x1) (op (d2 (d3 x2 x1) x1) x1))).trans ((e176 x0 x1 (d3 x2 x1)) : (op (d2 x0 x1) (op (d2 (d3 x2 x1) x1) x1)) = x0))
  have e288 : ∀ (x1 x2 x3 : M), (d2 (op x3 (op x2 x1)) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op x2 x1))) (fun (h : M) => ⟨(d2 h x1), (e282 h x1 x2)⟩) (d2 (op x3 (op x2 x1)) x1) x3 (e282 (op x3 (op x2 x1)) x1 x2)
  have e289 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 x2)) x2) = x0 := fun x0 x1 x2 => ((e288 x2 x1 x0) : (d2 (op x0 (op x1 x2)) x2) = x0)
  have e308 : ∀ (x0 x1 x2 x3 : M), (op (d2 x0 (op x1 x2)) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (d2 x0 (op x1 x2)) h)) (e282 x3 x2 x1).symm) : (op (d2 x0 (op x1 x2)) x3) = (op (d2 x0 (op x1 x2)) (op (d2 x3 x2) (op x1 x2)))).trans ((e282 x0 (op x1 x2) (d2 x3 x2)) : (op (d2 x0 (op x1 x2)) (op (d2 x3 x2) (op x1 x2))) = x0))
  have e310 : ∀ (x0 : M), (d2 (d1 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e17 x0).symm) : (d2 (d1 x0) x0) = (d2 (op x0 (op x0 x0)) x0)).trans ((e289 x0 x0 x0) : (d2 (op x0 (op x0 x0)) x0) = x0))
  have e330 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x0))) (e310 x0).symm) : (op x0 (op x1 x0)) = (op (d2 (d1 x0) x0) (op x1 x0))).trans ((e282 (d1 x0) x0 x1) : (op (d2 (d1 x0) x0) (op x1 x0)) = (d1 x0)))
  have e355 : ∀ (x0 x1 : M), (i1 (d1 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e330 x0 x1).symm) : (i1 (d1 x0) x1) = (i1 (op x0 (op x1 x0)) x1)).trans ((e10 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0))
  have e359 : ∀ (x0 x1 : M), (op x0 (d1 x1)) = (d2 x1 x0) := fun x0 x1 => (((e43 (d1 x1) x0).symm : (op x0 (d1 x1)) = (d2 (i1 (d1 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e355 x1 x0)) : (d2 (i1 (d1 x1) x0) x0) = (d2 x1 x0)))
  obtain ⟨d4, e387⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d2 x0 (op x0 x0)) := ⟨fun x0 => (d2 x0 (op x0 x0)), fun x0 => rfl⟩
  have e389 : ∀ (x0 x1 : M), (op (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e387 x0)) : (op (d4 x0) x1) = (op (d2 x0 (op x0 x0)) x1)).trans ((e308 x0 x0 x0 x1) : (op (d2 x0 (op x0 x0)) x1) = x0))
  have e402 : ∀ (x0 x1 : M), (d2 x0 (d4 x1)) = x1 := fun x0 x1 => (((e359 (d4 x1) x0).symm : (d2 x0 (d4 x1)) = (op (d4 x1) (d1 x0))).trans ((e389 x1 (d1 x0)) : (op (d4 x1) (d1 x0)) = x1))
  have e416 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e105 x0 (d4 x1)).symm : x0 = (d2 (d3 x0 (d4 x1)) (d4 x1))).trans ((e402 (d3 x0 (d4 x1)) x1) : (d2 (d3 x0 (d4 x1)) (d4 x1)) = x1))
  intro ua ub
  exact (e416 ua ua).symm.trans (e416 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x0 (op x1 x0))) (op (op x1 (op x2 (op x3 x1))) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

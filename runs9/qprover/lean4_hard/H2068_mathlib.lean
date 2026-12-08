import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op (op x0 x2) x3)) (op x0 (op x1 x0))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op (op x0 x2) x3)) (op x0 (op x1 x0))) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op (op x1 x2) x3)) (op x1 (op x0 x1))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op x0 (op (op x1 x2) x3)) (op x1 (op x0 x1))) x0) x0) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_6 : ∀ (x0 x1 : M), (op (op (op (op c910 (op (op c900 x0) x1)) (op c901 (op c910 c901))) c910) c910) = c900 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op (op c910 (op (op c900 x0) x1)) h) c910) c910)) s2_4.symm) : (op (op (op (op c910 (op (op c900 x0) x1)) (op c901 (op c910 c901))) c910) c910) = (op (op (op (op c910 (op (op c900 x0) x1)) (op c900 (op c910 c900))) c910) c910)).trans ((s2_3 c910 c900 x0 x1) : (op (op (op (op c910 (op (op c900 x0) x1)) (op c900 (op c910 c900))) c910) c910) = c900))
    have s2_8 : c900 = c901 := ((((s2_6 (op c910 c900) c900).symm : c900 = (op (op (op (op c910 (op (op c900 (op c910 c900)) c900)) (op c901 (op c910 c901))) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op h c900)) (op c901 (op c910 c901))) c910) c910)) s2_4) : (op (op (op (op c910 (op (op c900 (op c910 c900)) c900)) (op c901 (op c910 c901))) c910) c910) = (op (op (op (op c910 (op (op c901 (op c910 c901)) c900)) (op c901 (op c910 c901))) c910) c910))).trans ((s2_3 c910 c901 (op c910 c901) c900) : (op (op (op (op c910 (op (op c901 (op c910 c901)) c900)) (op c901 (op c910 c901))) c910) c910) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op (op x1 x2) x3)) (op x1 (op x0 x1))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op x0 (op (op x1 x2) x3)) (op x1 (op x0 x1))) x0) x0) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e9 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (op (op (op x4 x0) x2) x3)) (op (op x4 x0) (op x0 (op x4 x0)))) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op (op h x2) x3)) (op h (op x0 h))) x0), (e4 x0 h x2 x3)⟩) (op (op (op x0 (op (op (op x4 x0) x2) x3)) (op (op x4 x0) (op x0 (op x4 x0)))) x0) x4 (e4 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op (op x0 x0) x0)) (op x0 (op x1 x0))) x1) := ⟨fun x0 x1 => (op (op (op x1 (op (op x0 x0) x0)) (op x0 (op x1 x0))) x1), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e10 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 (op (op x0 x0) x0)) (op x0 (op x1 x0))) x1) x1)).trans ((e4 x1 x0 x0 x0) : (op (op (op (op x1 (op (op x0 x0) x0)) (op x0 (op x1 x0))) x1) x1) = x0))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e10 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) (op (op x0 x1) (op x1 (op x0 x1)))) x1)).trans ((e9 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) (op (op x0 x1) (op x1 (op x0 x1)))) x1) = x0))
  have e15 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op (op (op x4 x0) x0) x2) x3)) (op (op (op x4 x0) x0) (op x0 (op (op x4 x0) x0)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op x0 (op (op h x2) x3)) (op h (op x0 h))), (e4 x0 h x2 x3)⟩) (op (op x0 (op (op (op (op x4 x0) x0) x2) x3)) (op (op (op x4 x0) x0) (op x0 (op (op x4 x0) x0)))) x4 (e4 x0 (op (op x4 x0) x0) x2 x3)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op (op x0 x0) x0)) (op x0 (op x1 x0))) := ⟨fun x0 x1 => (op (op x1 (op (op x0 x0) x0)) (op x0 (op x1 x0))), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e16 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op x1 (op (op x0 x0) x0)) (op x0 (op x1 x0))) x1) x1)).trans ((e4 x1 x0 x0 x0) : (op (op (op (op x1 (op (op x0 x0) x0)) (op x0 (op x1 x0))) x1) x1) = x0))
  have e19 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e16 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op x1 (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op x0 x1) x1))) (op (op (op x0 x1) x1) (op x1 (op (op x0 x1) x1))))).trans ((e15 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op (op x1 (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op x0 x1) x1))) (op (op (op x0 x1) x1) (op x1 (op (op x0 x1) x1)))) = x0))
  have e41 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e13 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e18 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e44 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x1 x2) x3)) (op x1 (op x0 x1))) = (d2 x1 x0) := fun x0 x1 x2 x3 => (((e19 (op (op x0 (op (op x1 x2) x3)) (op x1 (op x0 x1))) x0).symm : (op (op x0 (op (op x1 x2) x3)) (op x1 (op x0 x1))) = (d2 (op (op (op (op x0 (op (op x1 x2) x3)) (op x1 (op x0 x1))) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e4 x0 x1 x2 x3)) : (d2 (op (op (op (op x0 (op (op x1 x2) x3)) (op x1 (op x0 x1))) x0) x0) x0) = (d2 x1 x0)))
  have e46 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e12 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e19 (d1 x0 x1) x1) : (d2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e103 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x2)) (op x2 (op x0 x2))) = (d2 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x2 (op x0 x2)))) (e44 x2 x1 x0 x0).symm) : (op (op x0 (d2 x1 x2)) (op x2 (op x0 x2))) = (op (op x0 (op (op x2 (op (op x1 x0) x0)) (op x1 (op x2 x1)))) (op x2 (op x0 x2)))).trans ((e44 x0 x2 (op (op x1 x0) x0) (op x1 (op x2 x1))) : (op (op x0 (op (op x2 (op (op x1 x0) x0)) (op x1 (op x2 x1)))) (op x2 (op x0 x2))) = (d2 x2 x0)))
  have e115 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x2)) (op x2 (op x0 x2))) = (d2 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x2 (op x0 x2)))) (e46 x1 x2).symm) : (op (op x0 (d1 x1 x2)) (op x2 (op x0 x2))) = (op (op x0 (d2 (op x1 x2) x2)) (op x2 (op x0 x2)))).trans ((e103 x0 (op x1 x2) x2) : (op (op x0 (d2 (op x1 x2) x2)) (op x2 (op x0 x2))) = (d2 x2 x0)))
  have e164 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 (op x0 x2))) = (d2 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x2 (op x0 x2)))) (e13 x1 x2).symm) : (op (op x0 x1) (op x2 (op x0 x2))) = (op (op x0 (d1 (op x1 x2) x2)) (op x2 (op x0 x2)))).trans ((e115 x0 (op x1 x2) x2) : (op (op x0 (d1 (op x1 x2) x2)) (op x2 (op x0 x2))) = (d2 x2 x0)))
  have e185 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d2 (i1 x2 x0) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e5 x2 x0).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (op (i1 x2 x0) (op x0 (i1 x2 x0))))).trans ((e164 x0 x1 (i1 x2 x0)) : (op (op x0 x1) (op (i1 x2 x0) (op x0 (i1 x2 x0)))) = (d2 (i1 x2 x0) x0)))
  have e213 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (d2 (i1 x2 x0) x0) x2) := fun x0 x1 x2 => (((e13 (op x0 x1) x2).symm : (op x0 x1) = (d1 (op (op x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e185 x0 x1 x2)) : (d1 (op (op x0 x1) x2) x2) = (d1 (d2 (i1 x2 x0) x0) x2)))
  have e296 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e13 (op x0 x1) x0).symm : (op x0 x1) = (d1 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e185 x0 x1 x0)) : (d1 (op (op x0 x1) x0) x0) = (d1 (d2 (i1 x0 x0) x0) x0))).trans ((e213 x0 x2 x0).symm : (d1 (d2 (i1 x0 x0) x0) x0) = (op x0 x2)))
  have e304 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e296 (d1 x0 x1) x1 x2).symm : (op (d1 x0 x1) x2) = (op (d1 x0 x1) x1)).trans ((e12 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e307 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = (d1 x0 x1) := fun x0 x1 x2 => (((e296 (d2 x0 x1) x1 x2).symm : (op (d2 x0 x1) x2) = (op (d2 x0 x1) x1)).trans ((e41 x0 x1) : (op (d2 x0 x1) x1) = (d1 x0 x1)))
  have e386 : ∀ (x0 x1 x2 : M), (d2 x0 (d2 x1 x2)) = x1 := fun x0 x1 x2 => (((((e164 (d2 x1 x2) x0 x0).symm : (d2 x0 (d2 x1 x2)) = (op (op (d2 x1 x2) x0) (op x0 (op (d2 x1 x2) x0)))).trans ((congrArg (fun (h : M) => (op h (op x0 (op (d2 x1 x2) x0)))) (e307 x1 x2 x0)) : (op (op (d2 x1 x2) x0) (op x0 (op (d2 x1 x2) x0))) = (op (d1 x1 x2) (op x0 (op (d2 x1 x2) x0))))).trans ((congrArg (fun (h : M) => (op (d1 x1 x2) (op x0 h))) (e307 x1 x2 x0)) : (op (d1 x1 x2) (op x0 (op (d2 x1 x2) x0))) = (op (d1 x1 x2) (op x0 (d1 x1 x2))))).trans ((e304 x1 x2 (op x0 (d1 x1 x2))) : (op (d1 x1 x2) (op x0 (d1 x1 x2))) = x1))
  have e401 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 x0 h)) (e386 x2 x1 x0).symm) : (d2 x0 x1) = (d2 x0 (d2 x2 (d2 x1 x0)))).trans ((e386 x0 x2 (d2 x1 x0)) : (d2 x0 (d2 x2 (d2 x1 x0))) = x2))
  intro ua ub
  exact (e401 ua ua ua).symm.trans (e401 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op (op x0 x2) x3)) (op x0 (op x1 x0))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

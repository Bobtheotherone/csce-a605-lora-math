import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op x0 (op x0 (op x2 x2)))) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op x0 (op x0 (op x2 x2)))) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c900 (op c910 c910))) = (op c901 (op c901 (op c910 c910))) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x1)))) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x1)))) x1) = x2)
    have s2_4 : (op c900 (op c900 (op c910 c910))) = (op c901 (op c901 (op c910 c910))) := (hyp : (op c900 (op c900 (op c910 c910))) = (op c901 (op c901 (op c910 c910))))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c910 c900).symm : c900 = (op (op (op c900 (op c900 c910)) (op c900 (op c900 (op c910 c910)))) c910)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op c900 c910)) h) c910)) s2_4) : (op (op (op c900 (op c900 c910)) (op c900 (op c900 (op c910 c910)))) c910) = (op (op (op c900 (op c900 c910)) (op c901 (op c901 (op c910 c910)))) c910))).trans ((s2_3 c900 c910 c901) : (op (op (op c900 (op c900 c910)) (op c901 (op c901 (op c910 c910)))) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) (op x1 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 (op x1 x1)))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 (op x1 x1)))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 (op x1 x1))) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x0 (op x1 x1))) x1) x0 (e2 x1 (op x0 (op x0 (op x1 x1))))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x1)))) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x1)))) x1) = x2)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 (op x1 x1))) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 (op x1 x1))) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) (op x1 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op h (op h (op x1 x1))), (e6 h x1)⟩) (op (i1 x2 x1) (op (i1 x2 x1) (op x1 x1))) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x0 (op x1 x1))) := ⟨fun x0 x1 => (op x0 (op x0 (op x1 x1))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x1))) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op x0 (op x1 x1))) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e8 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op x0 (op x0 (op x1 x1))) x1)).trans ((e6 x0 x1) : (i1 (op x0 (op x0 (op x1 x1))) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (i1 x0 x1) (op (i1 x0 x1) (op x1 x1)))).trans ((e7 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) (op x1 x1))) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (d1 x2 x1)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x1)) (e9 x2 x1).symm) : (op (op (op x0 (op x0 x1)) (d1 x2 x1)) x1) = (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x1)))) x1)).trans ((e4 x0 x1 x2) : (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x1)))) x1) = x2))
  have e16 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (d1 (op x3 x1) x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (d1 h x1)), (e15 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (d1 (op x3 x1) x1)) x3 (e15 x0 x1 (op x3 x1))
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x0 x1)) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op x0 (op x0 x1)) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x0 (op x0 x1)) (d1 x0 x1)) x1)).trans ((e15 x0 x1 x0) : (op (op (op x0 (op x0 x1)) (d1 x0 x1)) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (op x0 x1) (op (op x0 x1) x1)) (d1 (op x0 x1) x1))).trans ((e16 (op x0 x1) x1 x0) : (op (op (op x0 x1) (op (op x0 x1) x1)) (d1 (op x0 x1) x1)) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x2) x1) = (i1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x1)) (e11 x2 x1).symm) : (op (op (op x0 (op x0 x1)) x2) x1) = (op (op (op x0 (op x0 x1)) (d1 (i1 x2 x1) x1)) x1)).trans ((e15 x0 x1 (i1 x2 x1)) : (op (op (op x0 (op x0 x1)) (d1 (i1 x2 x1) x1)) x1) = (i1 x2 x1)))
  have e31 : ∀ (x0 x1 x2 : M), (op (op (op (d2 x0 x1) x0) (d1 x2 x1)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (d2 x0 x1) h) (d1 x2 x1)) x1)) (e19 x0 x1).symm) : (op (op (op (d2 x0 x1) x0) (d1 x2 x1)) x1) = (op (op (op (d2 x0 x1) (op (d2 x0 x1) x1)) (d1 x2 x1)) x1)).trans ((e15 (d2 x0 x1) x1 x2) : (op (op (op (d2 x0 x1) (op (d2 x0 x1) x1)) (d1 x2 x1)) x1) = x2))
  have e33 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) (op x0 (op x1 x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x0 (op x1 x1)))) (e9 x0 x1).symm) : (d2 (d1 x0 x1) (op x0 (op x1 x1))) = (d2 (op x0 (op x0 (op x1 x1))) (op x0 (op x1 x1)))).trans ((e20 x0 (op x0 (op x1 x1))) : (d2 (op x0 (op x0 (op x1 x1))) (op x0 (op x1 x1))) = x0))
  have e90 : ∀ (x0 x1 : M), (op (op x0 (d1 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (d1 x1 x0)) x0)) (e19 x0 x0).symm) : (op (op x0 (d1 x1 x0)) x0) = (op (op (op (d2 x0 x0) x0) (d1 x1 x0)) x0)).trans ((e31 x0 x0 x1) : (op (op (op (d2 x0 x0) x0) (d1 x1 x0)) x0) = x1))
  have e97 : ∀ (x0 x2 : M), (op x0 (d1 (op x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d1 h x0)), (e90 x0 h)⟩) (op x0 (d1 (op x2 x0) x0)) x2 (e90 x0 (op x2 x0))
  have e98 : ∀ (x0 x1 : M), (op x0 (d1 (op x1 x0) x0)) = x1 := fun x0 x1 => ((e97 x0 x1) : (op x0 (d1 (op x1 x0) x0)) = x1)
  have e101 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e11 x1 x0).symm) : (op (op x0 x1) x0) = (op (op x0 (d1 (i1 x1 x0) x0)) x0)).trans ((e90 x0 (i1 x1 x0)) : (op (op x0 (d1 (i1 x1 x0) x0)) x0) = (i1 x1 x0)))
  have e103 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((e20 (op x0 (d1 x1 x0)) x0).symm : (op x0 (d1 x1 x0)) = (d2 (op (op x0 (d1 x1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e90 x0 x1)) : (d2 (op (op x0 (d1 x1 x0)) x0) x0) = (d2 x1 x0)))
  have e111 : ∀ (x0 x1 : M), (d2 x0 (d1 (op x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 (op x0 x1) x1))) (e98 x1 x0).symm) : (d2 x0 (d1 (op x0 x1) x1)) = (d2 (op x1 (d1 (op x0 x1) x1)) (d1 (op x0 x1) x1))).trans ((e20 x1 (d1 (op x0 x1) x1)) : (d2 (op x1 (d1 (op x0 x1) x1)) (d1 (op x0 x1) x1)) = x1))
  have e158 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = x1 := fun x0 x1 => (((((e20 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 (op (op x0 (op x0 x1)) x0) h)) (e11 x0 x1).symm) : (d2 (op (op x0 (op x0 x1)) x0) x0) = (d2 (op (op x0 (op x0 x1)) x0) (d1 (i1 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d2 (op (op x0 (op x0 x1)) x0) (d1 h x1))) (e24 x0 x1 x0).symm) : (d2 (op (op x0 (op x0 x1)) x0) (d1 (i1 x0 x1) x1)) = (d2 (op (op x0 (op x0 x1)) x0) (d1 (op (op (op x0 (op x0 x1)) x0) x1) x1)))).trans ((e111 (op (op x0 (op x0 x1)) x0) x1) : (d2 (op (op x0 (op x0 x1)) x0) (d1 (op (op (op x0 (op x0 x1)) x0) x1) x1)) = x1))
  have e159 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = x1 := fun x0 x1 => ((((e20 (op (d2 x0 x1) x0) (d1 x0 x1)).symm : (op (d2 x0 x1) x0) = (d2 (op (op (d2 x0 x1) x0) (d1 x0 x1)) (d1 x0 x1))).trans ((congrArg (fun (h : M) => (d2 (op (op (d2 x0 x1) x0) (d1 x0 x1)) (d1 h x1))) (e31 x0 x1 x0).symm) : (d2 (op (op (d2 x0 x1) x0) (d1 x0 x1)) (d1 x0 x1)) = (d2 (op (op (d2 x0 x1) x0) (d1 x0 x1)) (d1 (op (op (op (d2 x0 x1) x0) (d1 x0 x1)) x1) x1)))).trans ((e111 (op (op (d2 x0 x1) x0) (d1 x0 x1)) x1) : (d2 (op (op (d2 x0 x1) x0) (d1 x0 x1)) (d1 (op (op (op (d2 x0 x1) x0) (d1 x0 x1)) x1) x1)) = x1))
  have e164 : ∀ (x0 : M), (d2 (d1 x0 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 (d1 x0 x0) h)) (e158 x0 x0).symm) : (d2 (d1 x0 x0) x0) = (d2 (d1 x0 x0) (op x0 (op x0 x0)))).trans ((e33 x0 x0) : (d2 (d1 x0 x0) (op x0 (op x0 x0))) = x0))
  have e181 : ∀ (x0 : M), (d2 x0 x0) = x0 := fun x0 => ((((e103 x0 x0).symm : (d2 x0 x0) = (op x0 (d1 x0 x0))).trans ((congrArg (fun (h : M) => (op h (d1 x0 x0))) (e164 x0).symm) : (op x0 (d1 x0 x0)) = (op (d2 (d1 x0 x0) x0) (d1 x0 x0)))).trans ((e159 (d1 x0 x0) x0) : (op (d2 (d1 x0 x0) x0) (d1 x0 x0)) = x0))
  have e182 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e181 x0).symm) : (op x0 x0) = (op (d2 x0 x0) x0)).trans ((e19 x0 x0) : (op (d2 x0 x0) x0) = x0))
  have e183 : ∀ (x0 : M), (i1 x0 x0) = x0 := fun x0 => ((((e101 x0 x0).symm : (i1 x0 x0) = (op (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e182 x0)) : (op (op x0 x0) x0) = (op x0 x0))).trans ((e182 x0) : (op x0 x0) = x0))
  have e225 : ∀ (x0 x1 : M), (d1 x0 x1) = x1 := fun x0 x1 => ((((e9 x0 x1).symm : (d1 x0 x1) = (op x0 (op x0 (op x1 x1)))).trans ((congrArg (fun (h : M) => (op x0 (op x0 h))) (e182 x1)) : (op x0 (op x0 (op x1 x1))) = (op x0 (op x0 x1)))).trans ((e158 x0 x1) : (op x0 (op x0 x1)) = x1))
  have e226 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e183 x0).symm : x0 = (i1 x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e225 x1 x0).symm) : (i1 x0 x0) = (i1 (d1 x1 x0) x0))).trans ((e10 x1 x0) : (i1 (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e226 ua ua).symm.trans (e226 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op x0 (op x0 (op x2 x2)))) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

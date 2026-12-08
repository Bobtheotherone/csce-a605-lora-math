import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op (op x0 x0) (op x1 x0)) (op (op (op x1 x2) x3) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op (op x0 x0) (op x1 x0)) (op (op (op x1 x2) x3) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c900) (op c910 c900)) = (op (op c901 c901) (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op (op x1 x1) (op x0 x1)) (op (op (op x0 x2) x3) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op (op x1 x1) (op x0 x1)) (op (op (op x0 x2) x3) x0))) = x1)
    have s2_4 : (op (op c900 c900) (op c910 c900)) = (op (op c901 c901) (op c910 c901)) := (hyp : (op (op c900 c900) (op c910 c900)) = (op (op c901 c901) (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op c910 (op (op (op c900 c900) (op c910 c900)) (op (op (op c910 c900) c900) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op (op c910 c900) c900) c910)))) s2_4) : (op c910 (op (op (op c900 c900) (op c910 c900)) (op (op (op c910 c900) c900) c910))) = (op c910 (op (op (op c901 c901) (op c910 c901)) (op (op (op c910 c900) c900) c910))))).trans ((s2_3 c910 c901 c900 c900) : (op c910 (op (op (op c901 c901) (op c910 c901)) (op (op (op c910 c900) c900) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (i1 x2 x1)) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x0) (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x0) (op x1 x0)) x1) x0 (e2 x1 (op (op x0 x0) (op x1 x0)))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op (op x1 x1) (op x0 x1)) (op (op (op x0 x2) x3) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op (op x1 x1) (op x0 x1)) (op (op (op x0 x2) x3) x0))) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op x0 x0) (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x0) (op x1 x0)) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (op (i1 x2 x1) (i1 x2 x1)) (op x1 (i1 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op h h) (op x1 h)), (e6 h x1)⟩) (op (op (i1 x2 x1) (i1 x2 x1)) (op x1 (i1 x2 x1))) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (op x0 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 x0) (op x1 x0)) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op x0 x0) (op x1 x0)) = (d1 x0 x1))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (i1 x0 x1) (i1 x0 x1)) (op x1 (i1 x0 x1)))).trans ((e7 x1 x0) : (op (op (i1 x0 x1) (i1 x0 x1)) (op x1 (i1 x0 x1))) = x0))
  have e21 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (d1 x1 x0) (op (op (op x0 x2) x3) x0))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op h (op (op (op x0 x2) x3) x0)))) (e9 x1 x0).symm) : (op x0 (op (d1 x1 x0) (op (op (op x0 x2) x3) x0))) = (op x0 (op (op (op x1 x1) (op x0 x1)) (op (op (op x0 x2) x3) x0)))).trans ((e4 x0 x1 x2 x3) : (op x0 (op (op (op x1 x1) (op x0 x1)) (op (op (op x0 x2) x3) x0))) = x1))
  have e22 : ∀ (x0 x2 x3 x4 : M), (op (d1 (op x0 x4) x0) (op (op (op x0 x2) x3) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x0) (op (op (op x0 x2) x3) x0)), (e21 x0 h x2 x3)⟩) (op (d1 (op x0 x4) x0) (op (op (op x0 x2) x3) x0)) x4 (e21 x0 (op x0 x4) x2 x3)
  obtain ⟨d2, e23⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1) (op (op (op x1 x0) x0) x1)) := ⟨fun x0 x1 => (op (d1 x0 x1) (op (op (op x1 x0) x0) x1)), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e23 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x0) (op (op (op x0 x1) x1) x0)))).trans ((e21 x0 x1 x1 x1) : (op x0 (op (d1 x1 x0) (op (op (op x0 x1) x1) x0))) = x1))
  have e26 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e23 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) x0) (op (op (op x0 (op x0 x1)) (op x0 x1)) x0))).trans ((e22 x0 (op x0 x1) (op x0 x1) x1) : (op (d1 (op x0 x1) x0) (op (op (op x0 (op x0 x1)) (op x0 x1)) x0)) = x1))
  have e27 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 x1) x0) (op (op (op x0 x2) x3) x0)) = x1 := fun x0 x1 x2 x3 => ((e22 x0 x2 x3 x1) : (op (d1 (op x0 x1) x0) (op (op (op x0 x2) x3) x0)) = x1)
  have e36 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (d1 x1 x0) (op h x0)))) (e21 (op x0 x0) x2 x0 x0).symm) : (op x0 (op (d1 x1 x0) (op x2 x0))) = (op x0 (op (d1 x1 x0) (op (op (op x0 x0) (op (d1 x2 (op x0 x0)) (op (op (op (op x0 x0) x0) x0) (op x0 x0)))) x0)))).trans ((e21 x0 x1 x0 (op (d1 x2 (op x0 x0)) (op (op (op (op x0 x0) x0) x0) (op x0 x0)))) : (op x0 (op (d1 x1 x0) (op (op (op x0 x0) (op (d1 x2 (op x0 x0)) (op (op (op (op x0 x0) x0) x0) (op x0 x0)))) x0))) = x1))
  have e65 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 (op x0 x1) x0) (op h x0))) (e21 (op x0 x0) x2 x0 x0).symm) : (op (d1 (op x0 x1) x0) (op x2 x0)) = (op (d1 (op x0 x1) x0) (op (op (op x0 x0) (op (d1 x2 (op x0 x0)) (op (op (op (op x0 x0) x0) x0) (op x0 x0)))) x0))).trans ((e27 x0 x1 x0 (op (d1 x2 (op x0 x0)) (op (op (op (op x0 x0) x0) x0) (op x0 x0)))) : (op (d1 (op x0 x1) x0) (op (op (op x0 x0) (op (d1 x2 (op x0 x0)) (op (op (op (op x0 x0) x0) x0) (op x0 x0)))) x0)) = x1))
  have e89 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (e11 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (d1 (i1 x1 x0) x0) (op x2 x0)))).trans ((e36 x0 (i1 x1 x0) x2) : (op x0 (op (d1 (i1 x1 x0) x0) (op x2 x0))) = (i1 x1 x0)))
  have e115 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 x2 (d1 (op x1 x2) x1)) := fun x0 x1 x2 => (((e26 (d1 (op x1 x2) x1) (op x0 x1)).symm : (op x0 x1) = (d2 (op (d1 (op x1 x2) x1) (op x0 x1)) (d1 (op x1 x2) x1))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x1 x2) x1))) (e65 x1 x2 x0)) : (d2 (op (d1 (op x1 x2) x1) (op x0 x1)) (d1 (op x1 x2) x1)) = (d2 x2 (d1 (op x1 x2) x1))))
  have e171 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((((e26 x0 (op x0 x1)).symm : (op x0 x1) = (d2 (op x0 (op x0 x1)) x0)).trans ((congrArg (fun (h : M) => (d2 (op x0 (op x0 x1)) h)) (e11 x0 x1).symm) : (d2 (op x0 (op x0 x1)) x0) = (d2 (op x0 (op x0 x1)) (d1 (i1 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d2 (op x0 (op x0 x1)) (d1 h x1))) (e89 x1 x0 x0).symm) : (d2 (op x0 (op x0 x1)) (d1 (i1 x0 x1) x1)) = (d2 (op x0 (op x0 x1)) (d1 (op x1 (op x0 (op x0 x1))) x1)))).trans ((e115 x2 x1 (op x0 (op x0 x1))).symm : (d2 (op x0 (op x0 x1)) (d1 (op x1 (op x0 (op x0 x1))) x1)) = (op x2 x1)))
  have e185 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2)) = x1 := fun x0 x1 x2 => (((e171 x2 (d2 x1 x2) x0).symm : (op x0 (d2 x1 x2)) = (op x2 (d2 x1 x2))).trans ((e25 x2 x1) : (op x2 (d2 x1 x2)) = x1))
  have e205 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 h)) (e115 x1 x2 x3)) : (op x0 (op x1 x2)) = (op x0 (d2 x3 (d1 (op x2 x3) x2)))).trans ((e185 x0 x3 (d1 (op x2 x3) x2)) : (op x0 (d2 x3 (d1 (op x2 x3) x2))) = x3))
  intro ua ub
  exact (e205 ua ua ua ua).symm.trans (e205 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op (op x0 x0) (op x1 x0)) (op (op (op x1 x2) x3) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

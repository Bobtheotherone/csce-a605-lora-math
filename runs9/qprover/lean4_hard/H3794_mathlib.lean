import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op x2 (op x3 (op x3 x1)))))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op x2 (op x3 (op x3 x1))))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x3 x0))))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x3 x0))))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op c910 (op c910 (op c910 (op (op c900 c910) (op c900 (op c900 (op c900 c910)))))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op c910 (op h (op c900 (op c900 (op c900 c910)))))))) s2_4) : (op c910 (op c910 (op c910 (op (op c900 c910) (op c900 (op c900 (op c900 c910))))))) = (op c910 (op c910 (op c910 (op (op c901 c910) (op c900 (op c900 (op c900 c910))))))))).trans ((s2_3 c910 c901 c900 c900) : (op c910 (op c910 (op c910 (op (op c901 c910) (op c900 (op c900 (op c900 c910))))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x3 x0))))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x3 x0))))))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  obtain ⟨d1, e41⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op x1 (op (op x0 x1) (op x0 (op x0 (op x0 x1)))))) := ⟨fun x0 x1 => (op x1 (op x1 (op (op x0 x1) (op x0 (op x0 (op x0 x1)))))), fun x0 x1 => rfl⟩
  have e43 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e41 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op x0 (op (op x1 x0) (op x1 (op x1 (op x1 x0)))))))).trans ((e8 x0 x1 x1 x1) : (op x0 (op x0 (op x0 (op (op x1 x0) (op x1 (op x1 (op x1 x0))))))) = x1))
  have e61 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 x0) x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op x1 x0) h))))) (e9 x2 (op x0 (op x0 x0))).symm) : (op x0 (op x0 (op x0 (op (op x1 x0) x2)))) = (op x0 (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op x0 (op x0 x0))) (op x0 (op x0 x0)))))))).trans ((e8 x0 x1 (i1 x2 (op x0 (op x0 x0))) x0) : (op x0 (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op x0 (op x0 x0))) (op x0 (op x0 x0))))))) = x1))
  obtain ⟨d4, e128⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x1 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e129 : ∀ (x0 x1 : M), (op x0 (op x0 (op x0 x1))) = (d4 x1 x0) := fun x0 x1 => ((e128 x1 x0).symm : (op x0 (op x0 (op x0 x1))) = (d4 x1 x0))
  have e168 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d4 (d1 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e43 x0 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op x0 (d1 x1 x0))))).trans ((e129 x0 (d1 x1 x0)) : (op x0 (op x0 (op x0 (d1 x1 x0)))) = (d4 (d1 x1 x0) x0)))
  have e176 : ∀ (x0 x1 : M), (op x0 (d4 x1 x0)) = (d4 (op x0 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e129 x0 x1).symm) : (op x0 (d4 x1 x0)) = (op x0 (op x0 (op x0 (op x0 x1))))).trans ((e129 x0 (op x0 x1)) : (op x0 (op x0 (op x0 (op x0 x1)))) = (d4 (op x0 x1) x0)))
  have e495 : ∀ (x0 x1 x2 : M), (d4 (op (op x0 x1) x2) x1) = x0 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d4 h x1)) (e43 x1 (op (op x0 x1) x2)).symm) : (d4 (op (op x0 x1) x2) x1) = (d4 (op x1 (d1 (op (op x0 x1) x2) x1)) x1)).trans ((e176 x1 (d1 (op (op x0 x1) x2) x1)).symm : (d4 (op x1 (d1 (op (op x0 x1) x2) x1)) x1) = (op x1 (d4 (d1 (op (op x0 x1) x2) x1) x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e168 x1 (op (op x0 x1) x2)).symm) : (op x1 (d4 (d1 (op (op x0 x1) x2) x1) x1)) = (op x1 (op x1 (op x1 (op (op x0 x1) x2)))))).trans ((e61 x1 x0 x2) : (op x1 (op x1 (op x1 (op (op x0 x1) x2)))) = x0))
  have e502 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h x1)) (e43 (op x2 x1) x0).symm) : (d4 x0 x1) = (d4 (op (op x2 x1) (d1 x0 (op x2 x1))) x1)).trans ((e495 x2 x1 (d1 x0 (op x2 x1))) : (d4 (op (op x2 x1) (d1 x0 (op x2 x1))) x1) = x2))
  intro ua ub
  exact (e502 ua ua ua).symm.trans (e502 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op x2 (op x3 (op x3 x1)))))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

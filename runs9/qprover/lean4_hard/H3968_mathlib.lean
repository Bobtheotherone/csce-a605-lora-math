import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op x2 (op x3 (op x1 x3)))))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op x2 (op x3 (op x1 x3))))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x0 x3))))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x0 x3))))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op c910 (op c910 (op c910 (op (op c900 c910) (op c900 (op c900 (op c910 c900)))))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op c910 (op h (op c900 (op c900 (op c910 c900)))))))) s2_4) : (op c910 (op c910 (op c910 (op (op c900 c910) (op c900 (op c900 (op c910 c900))))))) = (op c910 (op c910 (op c910 (op (op c901 c910) (op c900 (op c900 (op c910 c900))))))))).trans ((s2_3 c910 c901 c900 c900) : (op c910 (op c910 (op c910 (op (op c901 c910) (op c900 (op c900 (op c910 c900))))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x0 x3))))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x0 x3))))))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  obtain ⟨d1, e37⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op x1 (op (op x0 x1) (op x0 (op x0 (op x1 x0)))))) := ⟨fun x0 x1 => (op x1 (op x1 (op (op x0 x1) (op x0 (op x0 (op x1 x0)))))), fun x0 x1 => rfl⟩
  have e39 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e37 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op x0 (op (op x1 x0) (op x1 (op x1 (op x0 x1)))))))).trans ((e8 x0 x1 x1 x1) : (op x0 (op x0 (op x0 (op (op x1 x0) (op x1 (op x1 (op x0 x1))))))) = x1))
  have e57 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 x0) x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op x1 x0) h))))) (e9 x2 (op x0 (op x0 x0))).symm) : (op x0 (op x0 (op x0 (op (op x1 x0) x2)))) = (op x0 (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op x0 (op x0 x0))) (op x0 (op x0 x0)))))))).trans ((e8 x0 x1 (i1 x2 (op x0 (op x0 x0))) x0) : (op x0 (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op x0 (op x0 x0))) (op x0 (op x0 x0))))))) = x1))
  obtain ⟨d4, e116⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x1 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e117 : ∀ (x0 x1 : M), (op x0 (op x0 (op x0 x1))) = (d4 x1 x0) := fun x0 x1 => ((e116 x1 x0).symm : (op x0 (op x0 (op x0 x1))) = (d4 x1 x0))
  have e153 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d4 (d1 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e39 x0 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op x0 (d1 x1 x0))))).trans ((e117 x0 (d1 x1 x0)) : (op x0 (op x0 (op x0 (d1 x1 x0)))) = (d4 (d1 x1 x0) x0)))
  have e161 : ∀ (x0 x1 : M), (op x0 (d4 x1 x0)) = (d4 (op x0 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e117 x0 x1).symm) : (op x0 (d4 x1 x0)) = (op x0 (op x0 (op x0 (op x0 x1))))).trans ((e117 x0 (op x0 x1)) : (op x0 (op x0 (op x0 (op x0 x1)))) = (d4 (op x0 x1) x0)))
  have e378 : ∀ (x0 x1 x2 : M), (d4 (op (op x0 x1) x2) x1) = x0 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d4 h x1)) (e39 x1 (op (op x0 x1) x2)).symm) : (d4 (op (op x0 x1) x2) x1) = (d4 (op x1 (d1 (op (op x0 x1) x2) x1)) x1)).trans ((e161 x1 (d1 (op (op x0 x1) x2) x1)).symm : (d4 (op x1 (d1 (op (op x0 x1) x2) x1)) x1) = (op x1 (d4 (d1 (op (op x0 x1) x2) x1) x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e153 x1 (op (op x0 x1) x2)).symm) : (op x1 (d4 (d1 (op (op x0 x1) x2) x1) x1)) = (op x1 (op x1 (op x1 (op (op x0 x1) x2)))))).trans ((e57 x1 x0 x2) : (op x1 (op x1 (op x1 (op (op x0 x1) x2)))) = x0))
  have e385 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h x1)) (e39 (op x2 x1) x0).symm) : (d4 x0 x1) = (d4 (op (op x2 x1) (d1 x0 (op x2 x1))) x1)).trans ((e378 x2 x1 (d1 x0 (op x2 x1))) : (d4 (op (op x2 x1) (d1 x0 (op x2 x1))) x1) = x2))
  intro ua ub
  exact (e385 ua ua ua).symm.trans (e385 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op x2 (op x3 (op x1 x3)))))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

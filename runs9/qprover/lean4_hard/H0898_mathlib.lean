import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x1) x2) x0) (op (op x1 x3) x1)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x1) x2) x0) (op (op x1 x3) x1)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c910) c911) c900) = (op (op (op c910 c910) c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x0) x1) x2) (op (op x0 x3) x0)) x0) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op (op x0 x0) x1) x2) (op (op x0 x3) x0)) x0) x0) = x2)
    have s2_4 : (op (op (op c910 c910) c911) c900) = (op (op (op c910 c910) c911) c901) := (hyp : (op (op (op c910 c910) c911) c900) = (op (op (op c910 c910) c911) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900 c900).symm : c900 = (op (op (op (op (op (op c910 c910) c911) c900) (op (op c910 c900) c910)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op h (op (op c910 c900) c910)) c910) c910)) s2_4) : (op (op (op (op (op (op c910 c910) c911) c900) (op (op c910 c900) c910)) c910) c910) = (op (op (op (op (op (op c910 c910) c911) c901) (op (op c910 c900) c910)) c910) c910))).trans ((s2_3 c910 c911 c901 c900) : (op (op (op (op (op (op c910 c910) c911) c901) (op (op c910 c900) c910)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x1) x2) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x1) x2) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x1) x2) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x0) x1) x2) (op (op x0 x3) x0)) x0) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op (op x0 x0) x1) x2) (op (op x0 x3) x0)) x0) x0) = x2)
  have e5 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x1) (i1 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e2 x0 x1 x2) : (op (op (op x0 x0) x1) (i1 x2 x0 x1)) = x2)
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 (op x2 x2) (i1 x0 x2 (op x2 x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x1 (op x2 x2) (i1 x0 x2 (op x2 x2))))) (e5 x2 (op x2 x2) x0).symm) : (op x0 (i1 x1 (op x2 x2) (i1 x0 x2 (op x2 x2)))) = (op (op (op (op x2 x2) (op x2 x2)) (i1 x0 x2 (op x2 x2))) (i1 x1 (op x2 x2) (i1 x0 x2 (op x2 x2))))).trans ((e5 (op x2 x2) (i1 x0 x2 (op x2 x2)) x1) : (op (op (op (op x2 x2) (op x2 x2)) (i1 x0 x2 (op x2 x2))) (i1 x1 (op x2 x2) (i1 x0 x2 (op x2 x2)))) = x1))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x1) x2) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x1) x2) x0), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x1) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e10 x2 x0 x1).symm : (op (op (op x0 x0) x1) x2) = (d1 x2 x0 x1))
  obtain ⟨d2, e20⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i1 x0 (op x0 x0) (i1 x1 x0 (op x0 x0))) := ⟨fun x0 x1 => (i1 x0 (op x0 x0) (i1 x1 x0 (op x0 x0))), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e20 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (i1 x1 (op x1 x1) (i1 x0 x1 (op x1 x1))))).trans ((e8 x0 x1 x1) : (op x0 (i1 x1 (op x1 x1) (i1 x0 x1 (op x1 x1)))) = x1))
  have e31 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d2 x2 (op x1 x1))) = (op x2 x0) := fun x0 x1 x2 => (((e11 x1 (d2 x2 (op x1 x1)) x0).symm : (d1 x0 x1 (d2 x2 (op x1 x1))) = (op (op (op x1 x1) (d2 x2 (op x1 x1))) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e22 (op x1 x1) x2)) : (op (op (op x1 x1) (d2 x2 (op x1 x1))) x0) = (op x2 x0)))
  have e136 : ∀ (x0 x1 x2 x3 : M), (op (op (op (d1 x0 x1 x2) (op (op x1 x3) x1)) x1) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op h (op (op x1 x3) x1)) x1) x1)) (e11 x1 x2 x0).symm) : (op (op (op (d1 x0 x1 x2) (op (op x1 x3) x1)) x1) x1) = (op (op (op (op (op (op x1 x1) x2) x0) (op (op x1 x3) x1)) x1) x1)).trans ((e4 x1 x2 x0 x3) : (op (op (op (op (op (op x1 x1) x2) x0) (op (op x1 x3) x1)) x1) x1) = x0))
  have e145 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op (op x4 (op (op x1 x3) x1)) x1) x1) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op h (op (op x1 x3) x1)) x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e136 h x1 x2 x3)⟩) (d1 (op (op (op x4 (op (op x1 x3) x1)) x1) x1) x1 x2) x4 (e136 (op (op (op x4 (op (op x1 x3) x1)) x1) x1) x1 x2 x3)
  have e146 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 (op (op x1 x2) x1)) x1) x1) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e145 x1 x3 x2 x0) : (d1 (op (op (op x0 (op (op x1 x2) x1)) x1) x1) x1 x3) = x0)
  have e309 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e136 x0 x1 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op (op (op (d1 x0 x1 x3) (op (op x1 x0) x1)) x1) x1) x1 x2)).trans ((e146 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (op (op (d1 x0 x1 x3) (op (op x1 x0) x1)) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e327 : ∀ (x0 x1 x2 x3 : M), (op x0 x1) = (d1 x1 x2 x3) := fun x0 x1 x2 x3 => (((e31 x1 x2 x0).symm : (op x0 x1) = (d1 x1 x2 (d2 x0 (op x2 x2)))).trans ((e309 x1 x2 (d2 x0 (op x2 x2)) x3) : (d1 x1 x2 (d2 x0 (op x2 x2))) = (d1 x1 x2 x3)))
  have e361 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = x3 := fun x0 x1 x2 x3 => (((e327 (op (op (d1 x3 x0 x0) (op (op x0 x0) x0)) x0) x0 x1 x2).symm : (d1 x0 x1 x2) = (op (op (op (d1 x3 x0 x0) (op (op x0 x0) x0)) x0) x0)).trans ((e136 x3 x0 x0 x0) : (op (op (op (d1 x3 x0 x0) (op (op x0 x0) x0)) x0) x0) = x3))
  intro ua ub
  exact (e361 ua ua ua ua).symm.trans (e361 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x1) x2) x0) (op (op x1 x3) x1)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

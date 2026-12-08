import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x2 x1) x1)) (op x1 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x2 x1) x1)) (op x1 x1))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op (op c911 c910) c910)) = (op c901 (op (op c911 c910) c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 x0) x0)) (op x0 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x2 x0) x0)) (op x0 x0))) = x1)
    have s2_4 : (op c900 (op (op c911 c910) c910)) = (op c901 (op (op c911 c910) c910)) := (hyp : (op c900 (op (op c911 c910) c910)) = (op c901 (op (op c911 c910) c910)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op c910 (op (op c900 (op (op c911 c910) c910)) (op c910 c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c910 c910)))) s2_4) : (op c910 (op (op c900 (op (op c911 c910) c910)) (op c910 c910))) = (op c910 (op (op c901 (op (op c911 c910) c910)) (op c910 c910))))).trans ((s2_3 c910 c901 c911) : (op c910 (op (op c901 (op (op c911 c910) c910)) (op c910 c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op (op x2 x1) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x2 x1) x1))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x2 x1) x1))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x2 x1) x1)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op (op x2 x1) x1)) x1 x2) x0 (e2 x1 x2 (op x0 (op (op x2 x1) x1)))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 x0) x0)) (op x0 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x2 x0) x0)) (op x0 x0))) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x1 x2) x2)) x2 x1) = x0 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (i1 (op x0 (op (op x1 x2) x2)) x2 x1) = x0)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op x1 x2) x2)) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x2) x2)), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e10 x0 x1 x2).symm : (op x0 (op (op x1 x2) x2)) = (d1 x0 x1 x2))
  have e12 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2 x1)) (e10 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x2 x1) = (i1 (op x0 (op (op x1 x2) x2)) x2 x1)).trans ((e6 x0 x1 x2) : (i1 (op x0 (op (op x1 x2) x2)) x2 x1) = x0))
  have e18 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x2 x0) (op x0 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 x0)))) (e11 x1 x2 x0).symm) : (op x0 (op (d1 x1 x2 x0) (op x0 x0))) = (op x0 (op (op x1 (op (op x2 x0) x0)) (op x0 x0)))).trans ((e4 x0 x1 x2) : (op x0 (op (op x1 (op (op x2 x0) x0)) (op x0 x0))) = x1))
  have e19 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x2 x0) (op x0 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x2 x0) (op x0 x0)), (e18 x0 h x2)⟩) (op (d1 (op x0 x3) x2 x0) (op x0 x0)) x3 (e18 x0 (op x0 x3) x2)
  obtain ⟨d2, e20⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e20 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x1 x0) (op x0 x0)))).trans ((e18 x0 x1 x1) : (op x0 (op (d1 x1 x1 x0) (op x0 x0))) = x1))
  have e23 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e20 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) (op x0 x1) x0) (op x0 x0))).trans ((e19 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) (op x0 x1) x0) (op x0 x0)) = x1))
  have e25 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 (op x0 x0))) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op x0 x0)))) (fun (h : M) => ⟨(d1 h x2 x0), (e18 x0 h x2)⟩) (d1 (op x0 (op x3 (op x0 x0))) x2 x0) x3 (e18 x0 (op x0 (op x3 (op x0 x0))) x2)
  have e26 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (op x0 x0))) x2 x0) = x1 := fun x0 x1 x2 => ((e25 x0 x2 x1) : (d1 (op x0 (op x1 (op x0 x0))) x2 x0) = x1)
  have e31 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d2 x2 x1)) = (op x0 (op x2 (d2 x2 x1))) := fun x0 x1 x2 => (((e11 x0 x1 (d2 x2 x1)).symm : (d1 x0 x1 (d2 x2 x1)) = (op x0 (op (op x1 (d2 x2 x1)) (d2 x2 x1)))).trans ((congrArg (fun (h : M) => (op x0 (op h (d2 x2 x1)))) (e22 x1 x2)) : (op x0 (op (op x1 (d2 x2 x1)) (d2 x2 x1))) = (op x0 (op x2 (d2 x2 x1)))))
  have e33 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (d2 (d1 x2 x0 x1) x2) := fun x0 x1 x2 => (((e23 x2 (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d2 (op x2 (op (op x0 x1) x1)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e11 x2 x0 x1)) : (d2 (op x2 (op (op x0 x1) x1)) x2) = (d2 (d1 x2 x0 x1) x2)))
  have e48 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e18 x2 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x2 (op (d1 x0 x3 x2) (op x2 x2))) x1 x2)).trans ((e26 x2 (d1 x0 x3 x2) x1) : (d1 (op x2 (op (d1 x0 x3 x2) (op x2 x2))) x1 x2) = (d1 x0 x3 x2)))
  have e51 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x2 x3)) (e48 x0 x3 x2 x1).symm) : (i1 (d1 x0 x1 x2) x2 x3) = (i1 (d1 x0 x3 x2) x2 x3)).trans ((e12 x0 x3 x2) : (i1 (d1 x0 x3 x2) x2 x3) = x0))
  have e75 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x1) = (d2 (d1 x2 x3 x1) x2) := fun x0 x1 x2 x3 => (((e33 x0 x1 x2) : (op (op x0 x1) x1) = (d2 (d1 x2 x0 x1) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e48 x2 x0 x1 x3)) : (d2 (d1 x2 x0 x1) x2) = (d2 (d1 x2 x3 x1) x2)))
  have e114 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (op (op x2 x1) x1) := fun x0 x1 x2 => (((e33 x0 x1 x0) : (op (op x0 x1) x1) = (d2 (d1 x0 x0 x1) x0)).trans ((e75 x2 x1 x0 x0).symm : (d2 (d1 x0 x0 x1) x0) = (op (op x2 x1) x1)))
  have e1220 : ∀ (x0 x1 : M), (d1 x0 x1 (d2 x1 x1)) = (op x0 x1) := fun x0 x1 => (((e31 x0 x1 x1) : (d1 x0 x1 (d2 x1 x1)) = (op x0 (op x1 (d2 x1 x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e22 x1 x1)) : (op x0 (op x1 (d2 x1 x1))) = (op x0 x1)))
  have e1318 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) (d2 x1 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d2 x1 x1) x2)) (e1220 x0 x1).symm) : (i1 (op x0 x1) (d2 x1 x1) x2) = (i1 (d1 x0 x1 (d2 x1 x1)) (d2 x1 x1) x2)).trans ((e51 x0 x1 (d2 x1 x1) x2) : (i1 (d1 x0 x1 (d2 x1 x1)) (d2 x1 x1) x2) = x0))
  have e1341 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e1318 (op x0 x1) x1 x0).symm : (op x0 x1) = (i1 (op (op x0 x1) x1) (d2 x1 x1) x0)).trans ((congrArg (fun (h : M) => (i1 h (d2 x1 x1) x0)) (e114 x2 x1 x0).symm) : (i1 (op (op x0 x1) x1) (d2 x1 x1) x0) = (i1 (op (op x2 x1) x1) (d2 x1 x1) x0))).trans ((e1318 (op x2 x1) x1 x0) : (i1 (op (op x2 x1) x1) (d2 x1 x1) x0) = (op x2 x1)))
  have e1359 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e26 x0 x0 x0).symm : x0 = (d1 (op x0 (op x0 (op x0 x0))) x0 x0)).trans ((congrArg (fun (h : M) => (d1 (op x0 h) x0 x0)) (e1341 x1 (op x0 x0) x0).symm) : (d1 (op x0 (op x0 (op x0 x0))) x0 x0) = (d1 (op x0 (op x1 (op x0 x0))) x0 x0))).trans ((e26 x0 x1 x0) : (d1 (op x0 (op x1 (op x0 x0))) x0 x0) = x1))
  intro ua ub
  exact (e1359 ua ua).symm.trans (e1359 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x2 x1) x1)) (op x1 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

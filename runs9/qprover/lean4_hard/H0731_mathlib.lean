import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op (op x1 x2) x1)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op (op x1 x2) x1)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) c900) = (op (op c910 c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op (op x0 x1) x0)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) (op (op x0 x1) x0)) x0) x0) = x2)
    have s2_4 : (op (op c910 c911) c900) = (op (op c910 c911) c901) := (hyp : (op (op c910 c911) c900) = (op (op c910 c911) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900).symm : c900 = (op (op (op (op (op c910 c911) c900) (op (op c910 c911) c910)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op h (op (op c910 c911) c910)) c910) c910)) s2_4) : (op (op (op (op (op c910 c911) c900) (op (op c910 c911) c910)) c910) c910) = (op (op (op (op (op c910 c911) c901) (op (op c910 c911) c910)) c910) c910))).trans ((s2_3 c910 c911 c901) : (op (op (op (op (op c910 c911) c901) (op (op c910 c911) c910)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 x2) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 x2) x0) x1 x2) x0 (e2 x1 x2 (op (op x1 x2) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op (op x0 x1) x0)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) (op (op x0 x1) x0)) x0) x0) = x2)
  have e5 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i1 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e2 x0 x1 x2) : (op (op x0 x1) (i1 x2 x0 x1)) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op x0 x1) x2) x0 x1) = x2)
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (i1 x1 (op x2 x3) (i1 x0 x2 x3)))) (e5 x2 x3 x0).symm) : (op x0 (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = (op (op (op x2 x3) (i1 x0 x2 x3)) (i1 x1 (op x2 x3) (i1 x0 x2 x3)))).trans ((e5 (op x2 x3) (i1 x0 x2 x3) x1) : (op (op (op x2 x3) (i1 x0 x2 x3)) (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = x1))
  have e11 : ∀ (x0 x2 x3 x4 : M), (i1 (op x0 x4) (op x2 x3) (i1 x0 x2 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(i1 h (op x2 x3) (i1 x0 x2 x3)), (e8 x0 h x2 x3)⟩) (i1 (op x0 x4) (op x2 x3) (i1 x0 x2 x3)) x4 (e8 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i1 x0 (op x0 x0) (i1 x1 x0 x0)) := ⟨fun x0 x1 => (i1 x0 (op x0 x0) (i1 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e14 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e12 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (i1 x1 (op x1 x1) (i1 x0 x1 x1)))).trans ((e8 x0 x1 x1 x1) : (op x0 (i1 x1 (op x1 x1) (i1 x0 x1 x1))) = x1))
  have e15 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e12 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (i1 (op x0 x1) (op (op x0 x1) (op x0 x1)) (i1 x0 (op x0 x1) (op x0 x1)))).trans ((e11 x0 (op x0 x1) (op x0 x1) x1) : (i1 (op x0 x1) (op (op x0 x1) (op x0 x1)) (i1 x0 (op x0 x1) (op x0 x1))) = x1))
  have e43 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (op (op x3 x0) x0)) (op (op x0 x1) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op x0 x1) h) (op (op x0 x1) x0)), (e4 x0 x1 h)⟩) (op (op (op x0 x1) (op (op x3 x0) x0)) (op (op x0 x1) x0)) x3 (e4 x0 x1 (op (op x3 x0) x0))
  obtain ⟨d2, e44⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) x0) (op (op x1 x0) x1)) := ⟨fun x0 x1 => (op (op (op x1 x0) x0) (op (op x1 x0) x1)), fun x0 x1 => rfl⟩
  have e46 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e44 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op (op x1 x0) x0) (op (op x1 x0) x1)) x1) x1)).trans ((e4 x1 x0 x0) : (op (op (op (op (op x1 x0) x0) (op (op x1 x0) x1)) x1) x1) = x0))
  have e47 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e44 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op x1 (op (op x0 x1) x1)) (op (op x0 x1) x1)) (op (op x1 (op (op x0 x1) x1)) x1))).trans ((e43 x1 (op (op x0 x1) x1) x0) : (op (op (op x1 (op (op x0 x1) x1)) (op (op x0 x1) x1)) (op (op x1 (op (op x0 x1) x1)) x1)) = x0))
  have e56 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x2) x2) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op (op x0 x1) (op h x2)) x2) x2)) (e14 x2 x0).symm) : (op (op (op (op x0 x1) (op x0 x2)) x2) x2) = (op (op (op (op x0 x1) (op (op x2 (d1 x0 x2)) x2)) x2) x2)).trans ((congrArg (fun (h : M) => (op (op (op (op h x1) (op (op x2 (d1 x0 x2)) x2)) x2) x2)) (e14 x2 x0).symm) : (op (op (op (op x0 x1) (op (op x2 (d1 x0 x2)) x2)) x2) x2) = (op (op (op (op (op x2 (d1 x0 x2)) x1) (op (op x2 (d1 x0 x2)) x2)) x2) x2))).trans ((e4 x2 (d1 x0 x2) x1) : (op (op (op (op (op x2 (d1 x0 x2)) x1) (op (op x2 (d1 x0 x2)) x2)) x2) x2) = x1))
  have e63 : ∀ (x0 x1 : M), (i1 x0 (d2 x0 x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 x0 x1) x1)) (e46 x0 x1).symm) : (i1 x0 (d2 x0 x1) x1) = (i1 (op (op (d2 x0 x1) x1) x1) (d2 x0 x1) x1)).trans ((e6 (d2 x0 x1) x1 x1) : (i1 (op (op (d2 x0 x1) x1) x1) (d2 x0 x1) x1) = x1))
  have e71 : ∀ (x0 x1 : M), (d2 (op x0 (d1 x0 x1)) (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h (d1 x0 x1)) (d1 x0 x1))) (e14 x1 x0).symm) : (d2 (op x0 (d1 x0 x1)) (d1 x0 x1)) = (d2 (op (op x1 (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1))).trans ((e47 x1 (d1 x0 x1)) : (d2 (op (op x1 (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1)) = x1))
  have e107 : ∀ (x0 : M), (d2 x0 (d1 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x0))) (e14 x0 x0).symm) : (d2 x0 (d1 x0 x0)) = (d2 (op x0 (d1 x0 x0)) (d1 x0 x0))).trans ((e71 x0 x0) : (d2 (op x0 (d1 x0 x0)) (d1 x0 x0)) = x0))
  have e234 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 x2)) = (d2 x1 x2) := fun x0 x1 x2 => (((e47 (op (op x0 x1) (op x0 x2)) x2).symm : (op (op x0 x1) (op x0 x2)) = (d2 (op (op (op (op x0 x1) (op x0 x2)) x2) x2) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e56 x0 x1 x2)) : (d2 (op (op (op (op x0 x1) (op x0 x2)) x2) x2) x2) = (d2 x1 x2)))
  have e263 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1) x2 x0) = (op x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2 x0)) (e234 x2 x0 x1).symm) : (i1 (d2 x0 x1) x2 x0) = (i1 (op (op x2 x0) (op x2 x1)) x2 x0)).trans ((e6 x2 x0 (op x2 x1)) : (i1 (op (op x2 x0) (op x2 x1)) x2 x0) = (op x2 x1)))
  have e286 : ∀ (x0 x1 : M), (op (d2 (d2 x0 x1) x0) x1) = x0 := fun x0 x1 => (((e263 x0 x1 (d2 (d2 x0 x1) x0)).symm : (op (d2 (d2 x0 x1) x0) x1) = (i1 (d2 x0 x1) (d2 (d2 x0 x1) x0) x0)).trans ((e63 (d2 x0 x1) x0) : (i1 (d2 x0 x1) (d2 (d2 x0 x1) x0) x0) = x0))
  have e294 : ∀ (x0 x1 : M), (d1 x0 (d2 (d2 x0 x1) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d2 (d2 x0 x1) x0))) (e286 x0 x1).symm) : (d1 x0 (d2 (d2 x0 x1) x0)) = (d1 (op (d2 (d2 x0 x1) x0) x1) (d2 (d2 x0 x1) x0))).trans ((e15 (d2 (d2 x0 x1) x0) x1) : (d1 (op (d2 (d2 x0 x1) x0) x1) (d2 (d2 x0 x1) x0)) = x1))
  have e310 : ∀ (x0 x2 : M), (d2 (d2 x0 (d1 x0 x2)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d2 (d2 x0 h) x0), (e294 x0 h)⟩) (d2 (d2 x0 (d1 x0 x2)) x0) x2 (e294 x0 (d1 x0 x2))
  have e311 : ∀ (x0 x1 : M), (d2 (d2 x0 (d1 x0 x1)) x0) = x1 := fun x0 x1 => ((e310 x0 x1) : (d2 (d2 x0 (d1 x0 x1)) x0) = x1)
  have e320 : ∀ (x0 : M), (d2 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e107 x0).symm) : (d2 x0 x0) = (d2 (d2 x0 (d1 x0 x0)) x0)).trans ((e311 x0 x0) : (d2 (d2 x0 (d1 x0 x0)) x0) = x0))
  have e341 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (op h x0)) (e320 x0).symm) : (op x0 x0) = (op (d2 x0 x0) x0)).trans ((congrArg (fun (h : M) => (op (d2 h x0) x0)) (e320 x0).symm) : (op (d2 x0 x0) x0) = (op (d2 (d2 x0 x0) x0) x0))).trans ((e286 x0 x0) : (op (d2 (d2 x0 x0) x0) x0) = x0))
  have e343 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (i1 x1 x0 x0))) (e341 x0).symm) : (op x0 (i1 x1 x0 x0)) = (op (op x0 x0) (i1 x1 x0 x0))).trans ((e5 x0 x0 x1) : (op (op x0 x0) (i1 x1 x0 x0)) = x1))
  have e350 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => ((((e341 (op x0 x1)).symm : (op x0 x1) = (op (op x0 x1) (op x0 x1))).trans ((e234 x0 x1 x1) : (op (op x0 x1) (op x0 x1)) = (d2 x1 x1))).trans ((e320 x1) : (d2 x1 x1) = x1))
  have e355 : ∀ (x0 x1 : M), (i1 x0 x1 x1) = x0 := fun x0 x1 => (((e350 x1 (i1 x0 x1 x1)).symm : (i1 x0 x1 x1) = (op x1 (i1 x0 x1 x1))).trans ((e343 x1 x0) : (op x1 (i1 x0 x1 x1)) = x0))
  have e356 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => ((((e355 (d2 x0 x1) x0).symm : (d2 x0 x1) = (i1 (d2 x0 x1) x0 x0)).trans ((e263 x0 x1 x0) : (i1 (d2 x0 x1) x0 x0) = (op x0 x1))).trans ((e350 x0 x1) : (op x0 x1) = x1))
  have e357 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e355 x0 x1).symm : x0 = (i1 x0 x1 x1)).trans ((congrArg (fun (h : M) => (i1 x0 h x1)) (e356 x0 x1).symm) : (i1 x0 x1 x1) = (i1 x0 (d2 x0 x1) x1))).trans ((e63 x0 x1) : (i1 x0 (d2 x0 x1) x1) = x1))
  intro ua ub
  exact (e357 ua ua).symm.trans (e357 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op (op x1 x2) x1)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

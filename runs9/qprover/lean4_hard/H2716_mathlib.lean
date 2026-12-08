import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x0 (op x2 x0)) (op x0 x3))) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x0 (op x2 x0)) (op x0 x3))) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) (op (op x2 (op x1 x2)) (op x2 x3))) x1) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 x1) x0) (op (op x2 (op x1 x2)) (op x2 x3))) x1) = x2)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_6 : ∀ (x0 x1 : M), (op (op (op (op x0 c910) x0) (op (op c901 (op c910 c901)) (op c900 x1))) c910) = c900 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op (op x0 c910) x0) (op h (op c900 x1))) c910)) s2_4.symm) : (op (op (op (op x0 c910) x0) (op (op c901 (op c910 c901)) (op c900 x1))) c910) = (op (op (op (op x0 c910) x0) (op (op c900 (op c910 c900)) (op c900 x1))) c910)).trans ((s2_3 x0 c910 c900 x1) : (op (op (op (op x0 c910) x0) (op (op c900 (op c910 c900)) (op c900 x1))) c910) = c900))
    have s2_10 : c900 = c901 := ((((s2_6 c900 (op c910 c900)).symm : c900 = (op (op (op (op c900 c910) c900) (op (op c901 (op c910 c901)) (op c900 (op c910 c900)))) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c900 c910) c900) (op (op c901 (op c910 c901)) h)) c910)) s2_4) : (op (op (op (op c900 c910) c900) (op (op c901 (op c910 c901)) (op c900 (op c910 c900)))) c910) = (op (op (op (op c900 c910) c900) (op (op c901 (op c910 c901)) (op c901 (op c910 c901)))) c910))).trans ((s2_3 c900 c910 c901 (op c910 c901)) : (op (op (op (op c900 c910) c900) (op (op c901 (op c910 c901)) (op c901 (op c910 c901)))) c910) = c901))
    exact (s2_10 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) (op (op x2 (op x1 x2)) (op x2 x3))) x1) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 x1) x0) (op (op x2 (op x1 x2)) (op x2 x3))) x1) = x2)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 (op x1 x0)) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (op x0 (op x1 x0)) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op x0 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e14 x0 x1 x2).symm : (op (op x0 (op x1 x0)) (op x0 x2)) = (d1 x0 x1 x2))
  have e25 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1) x1 x2) = (op x0 (op (i1 x0 x1) x2)) := fun x0 x1 x2 => (((e15 (i1 x0 x1) x1 x2).symm : (d1 (i1 x0 x1) x1 x2) = (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (op (i1 x0 x1) x2))).trans ((congrArg (fun (h : M) => (op h (op (i1 x0 x1) x2))) (e7 x0 x1)) : (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (op (i1 x0 x1) x2)) = (op x0 (op (i1 x0 x1) x2))))
  have e32 : ∀ (x0 x1 : M), (i1 (d1 (i1 x0 x1) x1 x0) (i1 x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (i1 x0 x1))) (e25 x0 x1 x0)) : (i1 (d1 (i1 x0 x1) x1 x0) (i1 x0 x1)) = (i1 (op x0 (op (i1 x0 x1) x0)) (i1 x0 x1))).trans ((e8 x0 (i1 x0 x1)) : (i1 (op x0 (op (i1 x0 x1) x0)) (i1 x0 x1)) = x0))
  have e34 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1 (op x1 (i1 x0 x1))) = (op x0 x0) := fun x0 x1 => (((e25 x0 x1 (op x1 (i1 x0 x1))) : (d1 (i1 x0 x1) x1 (op x1 (i1 x0 x1))) = (op x0 (op (i1 x0 x1) (op x1 (i1 x0 x1))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e7 x0 x1)) : (op x0 (op (i1 x0 x1) (op x1 (i1 x0 x1)))) = (op x0 x0)))
  have e97 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) (d1 x2 x1 x3)) x1) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x0) h) x1)) (e15 x2 x1 x3).symm) : (op (op (op (op x0 x1) x0) (d1 x2 x1 x3)) x1) = (op (op (op (op x0 x1) x0) (op (op x2 (op x1 x2)) (op x2 x3))) x1)).trans ((e6 x0 x1 x2 x3) : (op (op (op (op x0 x1) x0) (op (op x2 (op x1 x2)) (op x2 x3))) x1) = x2))
  have e98 : ∀ (x0 x1 x3 x4 : M), (op (op (op x0 x1) x0) (d1 (op x4 x1) x1 x3)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (op x0 x1) x0) (d1 h x1 x3)), (e97 x0 x1 h x3)⟩) (op (op (op x0 x1) x0) (d1 (op x4 x1) x1 x3)) x4 (e97 x0 x1 (op x4 x1) x3)
  obtain ⟨d2, e99⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 x1) x0) (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op (op (op x0 x1) x0) (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e101 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e99 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (op x0 x1) x0) (d1 x0 x1 x0)) x1)).trans ((e97 x0 x1 x0 x0) : (op (op (op (op x0 x1) x0) (d1 x0 x1 x0)) x1) = x0))
  have e103 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) x0) (d1 (op x2 x1) x1 x3)) = x2 := fun x0 x1 x2 x3 => ((e98 x0 x1 x3 x2) : (op (op (op x0 x1) x0) (d1 (op x2 x1) x1 x3)) = x2)
  have e104 : ∀ (x0 x1 x3 x4 : M), (d1 (op (op (op (op x0 x1) x0) x4) x1) x1 x3) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op (op (op x0 x1) x0) h) x1)) (fun (h : M) => ⟨(d1 h x1 x3), (e97 x0 x1 h x3)⟩) (d1 (op (op (op (op x0 x1) x0) x4) x1) x1 x3) x4 (e97 x0 x1 (op (op (op (op x0 x1) x0) x4) x1) x3)
  have e105 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op (op x0 x1) x0) x2) x1) x1 x3) = x2 := fun x0 x1 x2 x3 => ((e104 x0 x1 x3 x2) : (d1 (op (op (op (op x0 x1) x0) x2) x1) x1 x3) = x2)
  have e123 : ∀ (x0 x1 : M), (i1 (op x0 x1) (d2 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op x0 h) (d2 x1 x0))) (e101 x1 x0).symm) : (i1 (op x0 x1) (d2 x1 x0)) = (i1 (op x0 (op (d2 x1 x0) x0)) (d2 x1 x0))).trans ((e8 x0 (d2 x1 x0)) : (i1 (op x0 (op (d2 x1 x0) x0)) (d2 x1 x0)) = x0))
  have e204 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e97 x0 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (op (op x0 x1) x0) (d1 x0 x1 x3)) x1) x1 x2)).trans ((e105 x0 x1 (d1 x0 x1 x3) x2) : (d1 (op (op (op (op x0 x1) x0) (d1 x0 x1 x3)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e219 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 (i1 x0 x1) x1 x2) := fun x0 x1 x2 => (((e34 x0 x1).symm : (op x0 x0) = (d1 (i1 x0 x1) x1 (op x1 (i1 x0 x1)))).trans ((e204 (i1 x0 x1) x1 (op x1 (i1 x0 x1)) x2) : (d1 (i1 x0 x1) x1 (op x1 (i1 x0 x1))) = (d1 (i1 x0 x1) x1 x2)))
  have e250 : ∀ (x0 x1 : M), (i1 (op x0 x0) (i1 x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (i1 x0 x1))) (e219 x0 x1 x0)) : (i1 (op x0 x0) (i1 x0 x1)) = (i1 (d1 (i1 x0 x1) x1 x0) (i1 x0 x1))).trans ((e32 x0 x1) : (i1 (d1 (i1 x0 x1) x1 x0) (i1 x0 x1)) = x0))
  have e284 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) (op x0 x1)) x0) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op (op x0 x1) (op x0 x1)) h)) (e123 x0 x1).symm) : (i1 (op (op x0 x1) (op x0 x1)) x0) = (i1 (op (op x0 x1) (op x0 x1)) (i1 (op x0 x1) (d2 x1 x0)))).trans ((e250 (op x0 x1) (d2 x1 x0)) : (i1 (op (op x0 x1) (op x0 x1)) (i1 (op x0 x1) (d2 x1 x0))) = (op x0 x1)))
  have e522 : ∀ (x0 x1 x2 : M), (i1 (op x0 x0) (op (op x1 x2) x1)) = x0 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (i1 (op x0 h) (op (op x1 x2) x1))) (e103 x1 x2 x0 x0).symm) : (i1 (op x0 x0) (op (op x1 x2) x1)) = (i1 (op x0 (op (op (op x1 x2) x1) (d1 (op x0 x2) x2 x0))) (op (op x1 x2) x1))).trans ((congrArg (fun (h : M) => (i1 (op h (op (op (op x1 x2) x1) (d1 (op x0 x2) x2 x0))) (op (op x1 x2) x1))) (e103 x1 x2 x0 x0).symm) : (i1 (op x0 (op (op (op x1 x2) x1) (d1 (op x0 x2) x2 x0))) (op (op x1 x2) x1)) = (i1 (op (op (op (op x1 x2) x1) (d1 (op x0 x2) x2 x0)) (op (op (op x1 x2) x1) (d1 (op x0 x2) x2 x0))) (op (op x1 x2) x1)))).trans ((e284 (op (op x1 x2) x1) (d1 (op x0 x2) x2 x0)) : (i1 (op (op (op (op x1 x2) x1) (d1 (op x0 x2) x2 x0)) (op (op (op x1 x2) x1) (d1 (op x0 x2) x2 x0))) (op (op x1 x2) x1)) = (op (op (op x1 x2) x1) (d1 (op x0 x2) x2 x0)))).trans ((e103 x1 x2 x0 x0) : (op (op (op x1 x2) x1) (d1 (op x0 x2) x2 x0)) = x0))
  have e544 : ∀ (x0 x1 x2 x3 : M), (i1 (op x0 x0) (op x1 (op (op x2 x3) x2))) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 (op x0 x0) (op h (op (op x2 x3) x2)))) (e103 x2 x3 x1 x0).symm) : (i1 (op x0 x0) (op x1 (op (op x2 x3) x2))) = (i1 (op x0 x0) (op (op (op (op x2 x3) x2) (d1 (op x1 x3) x3 x0)) (op (op x2 x3) x2)))).trans ((e522 x0 (op (op x2 x3) x2) (d1 (op x1 x3) x3 x0)) : (i1 (op x0 x0) (op (op (op (op x2 x3) x2) (d1 (op x1 x3) x3 x0)) (op (op x2 x3) x2))) = x0))
  have e695 : ∀ (x0 x1 : M), (i1 (op x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op x0 x0) h)) (e97 x0 (op (op x0 x0) x0) x1 x0).symm) : (i1 (op x0 x0) x1) = (i1 (op x0 x0) (op (op (op (op x0 (op (op x0 x0) x0)) x0) (d1 x1 (op (op x0 x0) x0) x0)) (op (op x0 x0) x0)))).trans ((e544 x0 (op (op (op x0 (op (op x0 x0) x0)) x0) (d1 x1 (op (op x0 x0) x0) x0)) x0 x0) : (i1 (op x0 x0) (op (op (op (op x0 (op (op x0 x0) x0)) x0) (d1 x1 (op (op x0 x0) x0) x0)) (op (op x0 x0) x0))) = x0))
  have e713 : ∀ (x1 x2 : M), (op (i1 x2 x1) (i1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op h h), (e695 h x1)⟩) (op (i1 x2 x1) (i1 x2 x1)) x2 (e695 (i1 x2 x1) x1)
  have e714 : ∀ (x0 x1 : M), (op (i1 x0 x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e713 x1 x0) : (op (i1 x0 x1) (i1 x0 x1)) = x0)
  have e740 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e123 x0 x1).symm) : (op x0 x0) = (op x0 (i1 (op x0 x1) (d2 x1 x0)))).trans ((congrArg (fun (h : M) => (op h (i1 (op x0 x1) (d2 x1 x0)))) (e123 x0 x1).symm) : (op x0 (i1 (op x0 x1) (d2 x1 x0))) = (op (i1 (op x0 x1) (d2 x1 x0)) (i1 (op x0 x1) (d2 x1 x0))))).trans ((e714 (op x0 x1) (d2 x1 x0)) : (op (i1 (op x0 x1) (d2 x1 x0)) (i1 (op x0 x1) (d2 x1 x0))) = (op x0 x1)))
  have e771 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op (op x0 x1) x0)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e740 (op (op x0 x1) x0) (d1 x2 x1 x0))) : (op (op (op (op x0 x1) x0) (op (op x0 x1) x0)) x1) = (op (op (op (op x0 x1) x0) (d1 x2 x1 x0)) x1)).trans ((e97 x0 x1 x2 x0) : (op (op (op (op x0 x1) x0) (d1 x2 x1 x0)) x1) = x2))
  intro ua ub
  exact (e771 ua ua ua).symm.trans (e771 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x0 (op x2 x0)) (op x0 x3))) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

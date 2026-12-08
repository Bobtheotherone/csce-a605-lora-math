import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 (op x2 x0))) (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 (op x2 x0))) (op x1 x0))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x0 (op x0 (op x1 x2))) (op x0 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x0) (op (op x0 (op x0 (op x1 x2))) (op x0 x2))) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_7 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 x2))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (op (op x0 (op x0 h)) (op x0 x2))) x0)) (s2_3 x2 x0 x1).symm) : (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 x2))) x0) = (op (op (op x0 x0) (op (op x0 (op x0 (op (op (op x2 x2) (op (op x2 (op x2 (op x0 x1))) (op x2 x1))) x2))) (op x0 x2))) x0)).trans ((s2_3 x0 (op (op x2 x2) (op (op x2 (op x2 (op x0 x1))) (op x2 x1))) x2) : (op (op (op x0 x0) (op (op x0 (op x0 (op (op (op x2 x2) (op (op x2 (op x2 (op x0 x1))) (op x2 x1))) x2))) (op x0 x2))) x0) = x2))
    have s2_8 : c900 = c901 := ((((s2_7 c910 c900 c900).symm : c900 = (op (op (op c910 c910) (op (op c910 (op c910 c900)) (op c910 c900))) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 c910) (op (op c910 (op c910 c900)) h)) c910)) s2_4) : (op (op (op c910 c910) (op (op c910 (op c910 c900)) (op c910 c900))) c910) = (op (op (op c910 c910) (op (op c910 (op c910 c900)) (op c910 c901))) c910))).trans ((s2_7 c910 c900 c901) : (op (op (op c910 c910) (op (op c910 (op c910 c900)) (op c910 c901))) c910) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x0 (op x0 (op x1 x2))) (op x0 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x0) (op (op x0 (op x0 (op x1 x2))) (op x0 x2))) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e69 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 (op x1 (op (op (op x0 x0) x3) x0)))) (op x0 (op (op (op x0 x0) x3) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) h) x0)) (fun (h : M) => ⟨(op (op x0 (op x0 (op x1 h))) (op x0 h)), (e6 x0 x1 h)⟩) (op (op x0 (op x0 (op x1 (op (op (op x0 x0) x3) x0)))) (op x0 (op (op (op x0 x0) x3) x0))) x3 (e6 x0 x1 (op (op (op x0 x0) x3) x0))
  obtain ⟨d2, e70⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 (op x0 x0))) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x1 (op x0 x0))) (op x1 x0)), fun x0 x1 => rfl⟩
  have e72 : ∀ (x0 x1 : M), (op (op (op x0 x0) (d2 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e70 x1 x0)) : (op (op (op x0 x0) (d2 x1 x0)) x0) = (op (op (op x0 x0) (op (op x0 (op x0 (op x1 x1))) (op x0 x1))) x0)).trans ((e6 x0 x1 x1) : (op (op (op x0 x0) (op (op x0 (op x0 (op x1 x1))) (op x0 x1))) x0) = x1))
  have e73 : ∀ (x0 x1 : M), (d2 (op (op (op x0 x0) x1) x0) x0) = x1 := fun x0 x1 => (((e70 (op (op (op x0 x0) x1) x0) x0) : (d2 (op (op (op x0 x0) x1) x0) x0) = (op (op x0 (op x0 (op (op (op (op x0 x0) x1) x0) (op (op (op x0 x0) x1) x0)))) (op x0 (op (op (op x0 x0) x1) x0)))).trans ((e69 x0 (op (op (op x0 x0) x1) x0) x1) : (op (op x0 (op x0 (op (op (op (op x0 x0) x1) x0) (op (op (op x0 x0) x1) x0)))) (op x0 (op (op (op x0 x0) x1) x0))) = x1))
  have e92 : ∀ (x0 x1 : M), (i1 x0 (op (op x1 x1) (d2 x0 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op (op x1 x1) (d2 x0 x1)))) (e72 x1 x0).symm) : (i1 x0 (op (op x1 x1) (d2 x0 x1))) = (i1 (op (op (op x1 x1) (d2 x0 x1)) x1) (op (op x1 x1) (d2 x0 x1)))).trans ((e8 (op (op x1 x1) (d2 x0 x1)) x1) : (i1 (op (op (op x1 x1) (d2 x0 x1)) x1) (op (op x1 x1) (d2 x0 x1))) = x1))
  have e105 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) = (d2 x2 x0) := fun x0 x1 x2 => (((e73 x0 (op (op x0 (op x0 (op x1 x2))) (op x0 x2))).symm : (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) = (d2 (op (op (op x0 x0) (op (op x0 (op x0 (op x1 x2))) (op x0 x2))) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e6 x0 x1 x2)) : (d2 (op (op (op x0 x0) (op (op x0 (op x0 (op x1 x2))) (op x0 x2))) x0) x0) = (d2 x2 x0)))
  obtain ⟨d4, e141⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 x0) (d2 x1 x0)) := ⟨fun x0 x1 => (op (op x0 x0) (d2 x1 x0)), fun x0 x1 => rfl⟩
  have e143 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e141 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (op (op x1 x1) (d2 x0 x1)))).trans ((e92 x0 x1) : (i1 x0 (op (op x1 x1) (d2 x0 x1))) = x1))
  have e146 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e143 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (i1 x1 (d4 x0 x1)))).trans ((e7 (d4 x0 x1) x1) : (op (d4 x0 x1) (i1 x1 (d4 x0 x1))) = x1))
  have e451 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (op x0 x2)) = (d2 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x0 h)) (op x0 x2))) (e146 x2 x1).symm) : (op (op x0 (op x0 x1)) (op x0 x2)) = (op (op x0 (op x0 (op (d4 x2 x1) x2))) (op x0 x2))).trans ((e105 x0 (d4 x2 x1) x2) : (op (op x0 (op x0 (op (d4 x2 x1) x2))) (op x0 x2)) = (d2 x2 x0)))
  have e475 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 x2)) = (d2 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x0 x2))) (e7 x0 x1).symm) : (op (op x0 x1) (op x0 x2)) = (op (op x0 (op x0 (i1 x1 x0))) (op x0 x2))).trans ((e451 x0 (i1 x1 x0) x2) : (op (op x0 (op x0 (i1 x1 x0))) (op x0 x2)) = (d2 x2 x0)))
  have e511 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e7 x1 x0).symm) : (op x0 (op x1 x2)) = (op (op x1 (i1 x0 x1)) (op x1 x2))).trans ((e475 x1 (i1 x0 x1) x2) : (op (op x1 (i1 x0 x1)) (op x1 x2)) = (d2 x2 x1)))
  have e549 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = x2 := fun x0 x1 x2 => (((e511 (d4 (op x1 x0) x2) x1 x0).symm : (d2 x0 x1) = (op (d4 (op x1 x0) x2) (op x1 x0))).trans ((e146 (op x1 x0) x2) : (op (d4 (op x1 x0) x2) (op x1 x0)) = x2))
  intro ua ub
  exact (e549 ua ua ua).symm.trans (e549 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 (op x2 x0))) (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

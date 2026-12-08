import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op (op x2 x3) x1)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op (op x2 x3) x1)) (op x1 x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x0 x1)) (op (op x1 x2) x0)) (op x0 x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x0 x1)) (op (op x1 x2) x0)) (op x0 x3)) x0) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op c910 (op c910 c900)) (op (op c900 c900) c910)) (op c910 c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c910 c900)) (op (op c900 c900) c910)) h) c910)) s2_4) : (op (op (op (op c910 (op c910 c900)) (op (op c900 c900) c910)) (op c910 c900)) c910) = (op (op (op (op c910 (op c910 c900)) (op (op c900 c900) c910)) (op c910 c901)) c910))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op (op c910 (op c910 c900)) (op (op c900 c900) c910)) (op c910 c901)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x0 x1)) (op (op x1 x2) x0)) (op x0 x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x0 x1)) (op (op x1 x2) x0)) (op x0 x3)) x0) = x3)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e138 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x0 x1)) (op x2 x0)) (op x0 x3)) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x0 x1)) (op h x0)) (op x0 x3)) x0)) (e7 x1 x2).symm) : (op (op (op (op x0 (op x0 x1)) (op x2 x0)) (op x0 x3)) x0) = (op (op (op (op x0 (op x0 x1)) (op (op x1 (i1 x2 x1)) x0)) (op x0 x3)) x0)).trans ((e6 x0 x1 (i1 x2 x1) x3) : (op (op (op (op x0 (op x0 x1)) (op (op x1 (i1 x2 x1)) x0)) (op x0 x3)) x0) = x3))
  have e192 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) (op x2 x0)) (op x0 x3)) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x2 x0)) (op x0 x3)) x0)) (e7 x0 x1).symm) : (op (op (op (op x0 x1) (op x2 x0)) (op x0 x3)) x0) = (op (op (op (op x0 (op x0 (i1 x1 x0))) (op x2 x0)) (op x0 x3)) x0)).trans ((e138 x0 (i1 x1 x0) x2 x3) : (op (op (op (op x0 (op x0 (i1 x1 x0))) (op x2 x0)) (op x0 x3)) x0) = x3))
  have e211 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 x1) (op x2 x0)) (op x0 (op x4 x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 x1) (op x2 x0)) (op x0 h)), (e192 x0 x1 x2 h)⟩) (op (op (op x0 x1) (op x2 x0)) (op x0 (op x4 x0))) x4 (e192 x0 x1 x2 (op x4 x0))
  have e212 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x2 x0)) (op x0 (op x3 x0))) = x3 := fun x0 x1 x2 x3 => ((e211 x0 x1 x2 x3) : (op (op (op x0 x1) (op x2 x0)) (op x0 (op x3 x0))) = x3)
  have e215 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op x2 x3)) x2) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) (op x2 x3)) x2)) (e7 x2 x0).symm) : (op (op (op x0 (op x1 x2)) (op x2 x3)) x2) = (op (op (op (op x2 (i1 x0 x2)) (op x1 x2)) (op x2 x3)) x2)).trans ((e192 x2 (i1 x0 x2) x1 x3) : (op (op (op (op x2 (i1 x0 x2)) (op x1 x2)) (op x2 x3)) x2) = x3))
  have e293 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e212 x1 (op x0 (op x1 (op x0 x1))) (op x1 (op x0 x1)) x0).symm : x0 = (op (op (op x1 (op x0 (op x1 (op x0 x1)))) (op (op x1 (op x0 x1)) x1)) (op x1 (op x0 x1)))).trans ((e215 x1 x0 (op x1 (op x0 x1)) x1) : (op (op (op x1 (op x0 (op x1 (op x0 x1)))) (op (op x1 (op x0 x1)) x1)) (op x1 (op x0 x1))) = x1))
  intro ua ub
  exact (e293 ua ua).symm.trans (e293 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op (op x2 x3) x1)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

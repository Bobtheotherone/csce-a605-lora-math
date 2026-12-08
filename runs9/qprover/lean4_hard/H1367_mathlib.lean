import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x0 (op (op x1 x3) x2)) x0)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x0 (op (op x1 x3) x2)) x0)) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) (op (op x2 (op (op x0 x3) x1)) x2)) x1) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 x1) x0) (op (op x2 (op (op x0 x3) x1)) x2)) x1) = x2)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_9 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x0) x1) (op (op x0 x1) x0)) (op (op x2 x3) x2)) x1) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op (op (op x0 x1) x0) x1) (op (op x0 x1) x0)) (op (op x2 h) x2)) x1)) (s2_3 x0 x1 x3 x0).symm) : (op (op (op (op (op (op x0 x1) x0) x1) (op (op x0 x1) x0)) (op (op x2 x3) x2)) x1) = (op (op (op (op (op (op x0 x1) x0) x1) (op (op x0 x1) x0)) (op (op x2 (op (op (op (op x0 x1) x0) (op (op x3 (op (op x0 x0) x1)) x3)) x1)) x2)) x1)).trans ((s2_3 (op (op x0 x1) x0) x1 x2 (op (op x3 (op (op x0 x0) x1)) x3)) : (op (op (op (op (op (op x0 x1) x0) x1) (op (op x0 x1) x0)) (op (op x2 (op (op (op (op x0 x1) x0) (op (op x3 (op (op x0 x0) x1)) x3)) x1)) x2)) x1) = x2))
    have s2_13 : c900 = c901 := ((((s2_9 c900 c900 c900 c910).symm : c900 = (op (op (op (op (op (op c900 c900) c900) c900) (op (op c900 c900) c900)) (op (op c900 c910) c900)) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op (op (op c900 c900) c900) c900) (op (op c900 c900) c900)) h) c900)) s2_4) : (op (op (op (op (op (op c900 c900) c900) c900) (op (op c900 c900) c900)) (op (op c900 c910) c900)) c900) = (op (op (op (op (op (op c900 c900) c900) c900) (op (op c900 c900) c900)) (op (op c901 c910) c901)) c900))).trans ((s2_9 c900 c900 c901 c910) : (op (op (op (op (op (op c900 c900) c900) c900) (op (op c900 c900) c900)) (op (op c901 c910) c901)) c900) = c901))
    exact (s2_13 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) (op (op x2 (op (op x0 x3) x1)) x2)) x1) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 x1) x0) (op (op x2 (op (op x0 x3) x1)) x2)) x1) = x2)
  have e7 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
  have e102 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x1 (op (op (i1 x0 x2) x3) x2)) x1)) x2) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op (op x1 (op (op (i1 x0 x2) x3) x2)) x1)) x2)) (e7 x0 x2).symm) : (op (op x0 (op (op x1 (op (op (i1 x0 x2) x3) x2)) x1)) x2) = (op (op (op (op (i1 x0 x2) x2) (i1 x0 x2)) (op (op x1 (op (op (i1 x0 x2) x3) x2)) x1)) x2)).trans ((e6 (i1 x0 x2) x2 x1 x3) : (op (op (op (op (i1 x0 x2) x2) (i1 x0 x2)) (op (op x1 (op (op (i1 x0 x2) x3) x2)) x1)) x2) = x1))
  have e158 : ∀ (x0 x1 : M), (op (op (op (op x0 x0) x0) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) x0) h) x0)) (e102 x1 x0 x1 x0).symm) : (op (op (op (op x0 x0) x0) x0) x0) = (op (op (op (op x0 x0) x0) (op (op x1 (op (op x0 (op (op (i1 x1 x1) x0) x1)) x0)) x1)) x0)).trans ((e6 x0 x0 x1 (op (op (i1 x1 x1) x0) x1)) : (op (op (op (op x0 x0) x0) (op (op x1 (op (op x0 (op (op (i1 x1 x1) x0) x1)) x0)) x1)) x0) = x1))
  intro ua ub
  exact (e158 ua ua).symm.trans (e158 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x0 (op (op x1 x3) x2)) x0)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

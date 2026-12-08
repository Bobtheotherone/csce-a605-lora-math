import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x1)) x1) (op (op x0 (op x2 x0)) x0)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x1)) x1) (op (op x0 (op x2 x0)) x0)) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 (op c910 c900)) c900) = (op (op c901 (op c910 c901)) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x0)) x0) (op (op x2 (op x1 x2)) x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x0)) x0) (op (op x2 (op x1 x2)) x2)) x1) = x2)
    have s2_4 : (op (op c900 (op c910 c900)) c900) = (op (op c901 (op c910 c901)) c901) := (hyp : (op (op c900 (op c910 c900)) c900) = (op (op c901 (op c910 c901)) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c910 c900).symm : c900 = (op (op (op (op c900 (op c910 c900)) c900) (op (op c900 (op c910 c900)) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c900 (op c910 c900)) c900) h) c910)) s2_4) : (op (op (op (op c900 (op c910 c900)) c900) (op (op c900 (op c910 c900)) c900)) c910) = (op (op (op (op c900 (op c910 c900)) c900) (op (op c901 (op c910 c901)) c901)) c910))).trans ((s2_3 c900 c910 c901) : (op (op (op (op c900 (op c910 c900)) c900) (op (op c901 (op c910 c901)) c901)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op x1 (i1 x2 x1))) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x1 x0)) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x1 x0)) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x1 x0)) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 (op x1 x0)) x0) x1) x0 (e2 x1 (op (op x0 (op x1 x0)) x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c910 (op c900 c910)) c910) = (op (op c910 (op c901 c910)) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x0)) x0) (op (op x2 (op x1 x2)) x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x0)) x0) (op (op x2 (op x1 x2)) x2)) x1) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (i1 x0 x1)) = x0)
    have s4_13 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 (op x2 x1)) x1)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op (op x1 (op x2 x1)) x1)) x2)) (s4_6 x0 x2).symm) : (op (op x0 (op (op x1 (op x2 x1)) x1)) x2) = (op (op (op (op (i1 x0 x2) (op x2 (i1 x0 x2))) (i1 x0 x2)) (op (op x1 (op x2 x1)) x1)) x2)).trans ((s4_5 (i1 x0 x2) x2 x1) : (op (op (op (op (i1 x0 x2) (op x2 (i1 x0 x2))) (i1 x0 x2)) (op (op x1 (op x2 x1)) x1)) x2) = x1))
    have s4_27 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s4_13 x0 x0 (op (op x2 (op x1 x2)) x2)).symm) : (op x0 x1) = (op (op (op x0 (op (op x0 (op (op (op x2 (op x1 x2)) x2) x0)) x0)) (op (op x2 (op x1 x2)) x2)) x1)).trans ((s4_13 (op x0 (op (op x0 (op (op (op x2 (op x1 x2)) x2) x0)) x0)) x2 x1) : (op (op (op x0 (op (op x0 (op (op (op x2 (op x1 x2)) x2) x0)) x0)) (op (op x2 (op x1 x2)) x2)) x1) = x2))
    exact (((s4_27 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_27 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (op (i2 x2 x1) x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x0 x1)) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x0 x1)) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x0)) x0) (op (op x2 (op x1 x2)) x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x0)) x0) (op (op x2 (op x1 x2)) x2)) x1) = x2)
  have e16 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x1 x0)) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 (op x1 x0)) x0) x1) = x0)
  have e17 : ∀ (x0 x1 : M), (op (op x0 (op (i2 x1 x0) x0)) x0) = x1 := fun x0 x1 => ((e4 x0 x1) : (op (op x0 (op (i2 x1 x0) x0)) x0) = x1)
  have e34 : ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op x1 (i1 x2 x1))) (i1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op h (op x1 h)) h), (e16 h x1)⟩) (op (op (i1 x2 x1) (op x1 (i1 x2 x1))) (i1 x2 x1)) x2 (e16 (i1 x2 x1) x1)
  obtain ⟨d2, e35⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x1 x0)) x0) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) x0), fun x0 x1 => rfl⟩
  have e36 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) x0) = (d2 x0 x1) := fun x0 x1 => ((e35 x0 x1).symm : (op (op x0 (op x1 x0)) x0) = (d2 x0 x1))
  have e38 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e35 (i1 x0 x1) x1) : (d2 (i1 x0 x1) x1) = (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (i1 x0 x1))).trans ((e34 x1 x0) : (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (i1 x0 x1)) = x0))
  have e43 : ∀ (x0 x1 : M), (op (op x0 (d2 x0 x1)) x0) = (d2 x0 (op x0 (op x1 x0))) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e36 x0 x1).symm) : (op (op x0 (d2 x0 x1)) x0) = (op (op x0 (op (op x0 (op x1 x0)) x0)) x0)).trans ((e36 x0 (op x0 (op x1 x0))) : (op (op x0 (op (op x0 (op x1 x0)) x0)) x0) = (d2 x0 (op x0 (op x1 x0)))))
  have e44 : ∀ (x0 x1 : M), (d2 x0 (i2 x1 x0)) = x1 := fun x0 x1 => (((e36 x0 (i2 x1 x0)).symm : (d2 x0 (i2 x1 x0)) = (op (op x0 (op (i2 x1 x0) x0)) x0)).trans ((e17 x0 x1) : (op (op x0 (op (i2 x1 x0) x0)) x0) = x1))
  have e45 : ∀ (x0 x2 : M), (i2 (d2 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(i2 h x0), (e44 x0 h)⟩) (i2 (d2 x0 x2) x0) x2 (e44 x0 (d2 x0 x2))
  have e46 : ∀ (x0 x1 : M), (i2 (d2 x0 x1) x0) = x1 := fun x0 x1 => ((e45 x0 x1) : (i2 (d2 x0 x1) x0) = x1)
  have e57 : ∀ (x0 x1 : M), (d2 x0 (op x0 (op (i2 x1 x0) x0))) = (op (op x0 x1) x0) := fun x0 x1 => (((e43 x0 (i2 x1 x0)).symm : (d2 x0 (op x0 (op (i2 x1 x0) x0))) = (op (op x0 (d2 x0 (i2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (e44 x0 x1)) : (op (op x0 (d2 x0 (i2 x1 x0))) x0) = (op (op x0 x1) x0)))
  have e59 : ∀ (x0 x1 : M), (op x0 (op (i2 x1 x0) x0)) = (i2 (op (op x0 x1) x0) x0) := fun x0 x1 => (((e46 x0 (op x0 (op (i2 x1 x0) x0))).symm : (op x0 (op (i2 x1 x0) x0)) = (i2 (d2 x0 (op x0 (op (i2 x1 x0) x0))) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e57 x0 x1)) : (i2 (d2 x0 (op x0 (op (i2 x1 x0) x0))) x0) = (i2 (op (op x0 x1) x0) x0)))
  have e76 : ∀ (x0 x1 : M), (op (i2 (op (op x0 x1) x0) x0) x0) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op h x0)) (e59 x0 x1).symm) : (op (i2 (op (op x0 x1) x0) x0) x0) = (op (op x0 (op (i2 x1 x0) x0)) x0)).trans ((e36 x0 (i2 x1 x0)) : (op (op x0 (op (i2 x1 x0) x0)) x0) = (d2 x0 (i2 x1 x0)))).trans ((e44 x0 x1) : (d2 x0 (i2 x1 x0)) = x1))
  have e80 : ∀ (x0 x2 : M), (i2 (op (op x0 (op x2 x0)) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(i2 (op (op x0 h) x0) x0), (e76 x0 h)⟩) (i2 (op (op x0 (op x2 x0)) x0) x0) x2 (e76 x0 (op x2 x0))
  obtain ⟨d3, e81⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i2 (op (op x1 x0) x1) x1) := ⟨fun x0 x1 => (i2 (op (op x1 x0) x1) x1), fun x0 x1 => rfl⟩
  have e83 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e81 x0 x1)) : (op (d3 x0 x1) x1) = (op (i2 (op (op x1 x0) x1) x1) x1)).trans ((e76 x1 x0) : (op (i2 (op (op x1 x0) x1) x1) x1) = x0))
  have e84 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = x0 := fun x0 x1 => (((e81 (op x0 x1) x1) : (d3 (op x0 x1) x1) = (i2 (op (op x1 (op x0 x1)) x1) x1)).trans ((e80 x1 x0) : (i2 (op (op x1 (op x0 x1)) x1) x1) = x0))
  have e99 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d3 (d2 x0 x1) x0) := fun x0 x1 => (((e84 (op x0 (op x1 x0)) x0).symm : (op x0 (op x1 x0)) = (d3 (op (op x0 (op x1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e36 x0 x1)) : (d3 (op (op x0 (op x1 x0)) x0) x0) = (d3 (d2 x0 x1) x0)))
  have e279 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) (d2 x2 x1)) x1) = x2 := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (op (op (d2 x0 x1) h) x1)) (e83 (d2 x2 x1) x2).symm) : (op (op (d2 x0 x1) (d2 x2 x1)) x1) = (op (op (d2 x0 x1) (op (d3 (d2 x2 x1) x2) x2)) x1)).trans ((congrArg (fun (h : M) => (op (op (d2 x0 x1) (op h x2)) x1)) (e99 x2 x1).symm) : (op (op (d2 x0 x1) (op (d3 (d2 x2 x1) x2) x2)) x1) = (op (op (d2 x0 x1) (op (op x2 (op x1 x2)) x2)) x1))).trans ((congrArg (fun (h : M) => (op (op h (op (op x2 (op x1 x2)) x2)) x1)) (e83 (d2 x0 x1) x0).symm) : (op (op (d2 x0 x1) (op (op x2 (op x1 x2)) x2)) x1) = (op (op (op (d3 (d2 x0 x1) x0) x0) (op (op x2 (op x1 x2)) x2)) x1))).trans ((congrArg (fun (h : M) => (op (op (op h x0) (op (op x2 (op x1 x2)) x2)) x1)) (e99 x0 x1).symm) : (op (op (op (d3 (d2 x0 x1) x0) x0) (op (op x2 (op x1 x2)) x2)) x1) = (op (op (op (op x0 (op x1 x0)) x0) (op (op x2 (op x1 x2)) x2)) x1))).trans ((e14 x0 x1 x2) : (op (op (op (op x0 (op x1 x0)) x0) (op (op x2 (op x1 x2)) x2)) x1) = x2))
  have e284 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (d2 x1 x2)) x2)) (e38 x0 x2).symm) : (op (op x0 (d2 x1 x2)) x2) = (op (op (d2 (i1 x0 x2) x2) (d2 x1 x2)) x2)).trans ((e279 (i1 x0 x2) x2 x1) : (op (op (d2 (i1 x0 x2) x2) (d2 x1 x2)) x2) = x1))
  have e352 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e83 x0 (d2 x2 x1)).symm) : (op x0 x1) = (op (op (d3 x0 (d2 x2 x1)) (d2 x2 x1)) x1)).trans ((e284 (d3 x0 (d2 x2 x1)) x2 x1) : (op (op (d3 x0 (d2 x2 x1)) (d2 x2 x1)) x1) = x2))
  intro ua ub
  exact (e352 ua ua ua).symm.trans (e352 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x1)) x1) (op (op x0 (op x2 x0)) x0)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

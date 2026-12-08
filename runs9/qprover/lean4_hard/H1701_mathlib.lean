import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) x1) x0) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) x1) x0) (op x1 x3)) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 (op c910 c911)) c910) c900) = (op (op (op c910 (op c910 c911)) c910) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x0 x1)) x0) x2) (op x0 x3)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 (op x0 x1)) x0) x2) (op x0 x3)) x0) = x2)
    have s2_4 : (op (op (op c910 (op c910 c911)) c910) c900) = (op (op (op c910 (op c910 c911)) c910) c901) := (hyp : (op (op (op c910 (op c910 c911)) c910) c900) = (op (op (op c910 (op c910 c911)) c910) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900 c900).symm : c900 = (op (op (op (op (op c910 (op c910 c911)) c910) c900) (op c910 c900)) c910)).trans ((congrArg (fun (h : M) => (op (op h (op c910 c900)) c910)) s2_4) : (op (op (op (op (op c910 (op c910 c911)) c910) c900) (op c910 c900)) c910) = (op (op (op (op (op c910 (op c910 c911)) c910) c901) (op c910 c900)) c910))).trans ((s2_3 c910 c911 c901 c900) : (op (op (op (op (op c910 (op c910 c911)) c910) c901) (op c910 c900)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 (op x1 x2)) x1) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 (op x1 x2)) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 (op x1 x2)) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 (op x1 x2)) x1) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 (op x1 x2)) x1) x0) x1 x2) x0 (e2 x1 x2 (op (op (op x1 (op x1 x2)) x1) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x0 x1)) x0) x2) (op x0 x3)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 (op x0 x1)) x0) x2) (op x0 x3)) x0) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 (op x0 x1)) x0) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op (op x0 (op x0 x1)) x0) x2) x0 x1) = x2)
  have e9 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x0 x1)) x0) (i1 x3 x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 (op x0 x1)) x0) h), (e6 x0 x1 h)⟩) (op (op (op x0 (op x0 x1)) x0) (i1 x3 x0 x1)) x3 (e6 x0 x1 (i1 x3 x0 x1))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 (op x1 x2)) x1) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 (op x1 x2)) x1) x0), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x0) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e10 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) x0) x2) = (d1 x2 x0 x1))
  have e12 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e10 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op x1 (op x1 x2)) x1) x0) x1 x2)).trans ((e6 x1 x2 x0) : (i1 (op (op (op x1 (op x1 x2)) x1) x0) x1 x2) = x0))
  have e13 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e10 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op x1 (op x1 x2)) x1) (i1 x0 x1 x2))).trans ((e9 x1 x2 x0) : (op (op (op x1 (op x1 x2)) x1) (i1 x0 x1 x2)) = x0))
  have e18 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 x1 x2) (op x1 x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 x3)) x1)) (e11 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) (op x1 x3)) x1) = (op (op (op (op (op x1 (op x1 x2)) x1) x0) (op x1 x3)) x1)).trans ((e4 x1 x2 x0 x3) : (op (op (op (op (op x1 (op x1 x2)) x1) x0) (op x1 x3)) x1) = x0))
  have e19 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op x4 x1) x1 x2) (op x1 x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) (op x1 x3)), (e18 h x1 x2 x3)⟩) (op (d1 (op x4 x1) x1 x2) (op x1 x3)) x4 (e18 (op x4 x1) x1 x2 x3)
  have e24 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 x1) x1 x2) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => ((e19 x1 x2 x3 x0) : (op (d1 (op x0 x1) x1 x2) (op x1 x3)) = x0)
  have e25 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op x4 (op x1 x3)) x1) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x1 x3)) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e18 h x1 x2 x3)⟩) (d1 (op (op x4 (op x1 x3)) x1) x1 x2) x4 (e18 (op (op x4 (op x1 x3)) x1) x1 x2 x3)
  have e26 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 (op x1 x2)) x1) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e25 x1 x3 x2 x0) : (d1 (op (op x0 (op x1 x2)) x1) x1 x3) = x0)
  have e27 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2) = (op (op x0 (op x1 x3)) x1) := fun x0 x1 x2 x3 => (((e18 (i1 x0 x1 x2) x1 x2 x3).symm : (i1 x0 x1 x2) = (op (op (d1 (i1 x0 x1 x2) x1 x2) (op x1 x3)) x1)).trans ((congrArg (fun (h : M) => (op (op h (op x1 x3)) x1)) (e13 x0 x1 x2)) : (op (op (d1 (i1 x0 x1 x2) x1 x2) (op x1 x3)) x1) = (op (op x0 (op x1 x3)) x1)))
  have e61 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e18 x0 x1 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) (op x1 x0)) x1) x1 x2)).trans ((e26 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (op (d1 x0 x1 x3) (op x1 x0)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e70 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e26 x0 x1 x3 x0).symm) : (op x0 (op x1 x2)) = (op (d1 (op (op x0 (op x1 x3)) x1) x1 x0) (op x1 x2))).trans ((e24 (op x0 (op x1 x3)) x1 x0 x2) : (op (d1 (op (op x0 (op x1 x3)) x1) x1 x0) (op x1 x2)) = (op x0 (op x1 x3))))
  have e71 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e61 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e12 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e166 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (op (i1 x1 x1 x3) x0) := fun x0 x1 x2 x3 => (((e11 x1 x2 x0).symm : (d1 x0 x1 x2) = (op (op (op x1 (op x1 x2)) x1) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e27 x1 x1 x3 x2).symm) : (op (op (op x1 (op x1 x2)) x1) x0) = (op (i1 x1 x1 x3) x0)))
  have e207 : ∀ (x0 x1 x2 x3 : M), (i1 (op (i1 x0 x0 x1) x2) x0 x3) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x0 x3)) (e166 x2 x0 x0 x1).symm) : (i1 (op (i1 x0 x0 x1) x2) x0 x3) = (i1 (d1 x2 x0 x0) x0 x3)).trans ((e71 x2 x0 x0 x3) : (i1 (d1 x2 x0 x0) x0 x3) = x2))
  have e250 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e207 x0 x0 (op x0 x1) x0).symm : (op x0 x1) = (i1 (op (i1 x0 x0 x0) (op x0 x1)) x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e70 (i1 x0 x0 x0) x0 x2 x1).symm) : (i1 (op (i1 x0 x0 x0) (op x0 x1)) x0 x0) = (i1 (op (i1 x0 x0 x0) (op x0 x2)) x0 x0))).trans ((e207 x0 x0 (op x0 x2) x0) : (i1 (op (i1 x0 x0 x0) (op x0 x2)) x0 x0) = (op x0 x2)))
  have e271 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e207 x0 x0 x0 x0).symm : x0 = (i1 (op (i1 x0 x0 x0) x0) x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e250 (i1 x0 x0 x0) x1 x0).symm) : (i1 (op (i1 x0 x0 x0) x0) x0 x0) = (i1 (op (i1 x0 x0 x0) x1) x0 x0))).trans ((e207 x0 x0 x1 x0) : (i1 (op (i1 x0 x0 x0) x1) x0 x0) = x1))
  intro ua ub
  exact (e271 ua ua).symm.trans (e271 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) x1) x0) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

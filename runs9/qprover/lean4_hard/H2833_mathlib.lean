import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x0) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x0) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c910 c911)) c900) = (op (op c910 (op c910 c911)) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x2) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) x2) x0) (op x0 x0)) = x2)
    have s2_4 : (op (op c910 (op c910 c911)) c900) = (op (op c910 (op c910 c911)) c901) := (hyp : (op (op c910 (op c910 c911)) c900) = (op (op c910 (op c910 c911)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900).symm : c900 = (op (op (op (op c910 (op c910 c911)) c900) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op h c910) (op c910 c910))) s2_4) : (op (op (op (op c910 (op c910 c911)) c900) c910) (op c910 c910)) = (op (op (op (op c910 (op c910 c911)) c901) c910) (op c910 c910)))).trans ((s2_3 c910 c911 c901) : (op (op (op (op c910 (op c910 c911)) c901) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op x1 x2)) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x1 x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x1 x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 (op x1 x2)) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 (op x1 x2)) x0) x1 x2) x0 (e2 x1 x2 (op (op x1 (op x1 x2)) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x2) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) x2) x0) (op x0 x0)) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op x0 x1)) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op x0 (op x0 x1)) x2) x0 x1) = x2)
  have e9 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (i1 x3 x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x0 x1)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) h), (e6 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (i1 x3 x0 x1)) x3 (e6 x0 x1 (i1 x3 x0 x1))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x1 x2)) x0) := ⟨fun x0 x1 x2 => (op (op x1 (op x1 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e10 x2 x0 x1).symm : (op (op x0 (op x0 x1)) x2) = (d1 x2 x0 x1))
  have e12 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e10 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op x1 (op x1 x2)) x0) x1 x2)).trans ((e6 x1 x2 x0) : (i1 (op (op x1 (op x1 x2)) x0) x1 x2) = x0))
  have e13 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e10 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op x1 (op x1 x2)) (i1 x0 x1 x2))).trans ((e9 x1 x2 x0) : (op (op x1 (op x1 x2)) (i1 x0 x1 x2)) = x0))
  have e18 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) (op x1 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (e11 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) x1) (op x1 x1)) = (op (op (op (op x1 (op x1 x2)) x0) x1) (op x1 x1))).trans ((e4 x1 x2 x0) : (op (op (op (op x1 (op x1 x2)) x0) x1) (op x1 x1)) = x0))
  have e19 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 (op x1 x1)) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e18 h x1 x2)⟩) (op (d1 (op x3 (op x1 x1)) x1 x2) x1) x3 (e18 (op x3 (op x1 x1)) x1 x2)
  obtain ⟨d2, e20⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e20 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (d1 x0 x1 x0) x1) (op x1 x1))).trans ((e18 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) (op x1 x1)) = x0))
  have e23 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e20 (op x0 (op x1 x1)) x1) : (d2 (op x0 (op x1 x1)) x1) = (op (d1 (op x0 (op x1 x1)) x1 (op x0 (op x1 x1))) x1)).trans ((e19 x1 (op x0 (op x1 x1)) x0) : (op (d1 (op x0 (op x1 x1)) x1 (op x0 (op x1 x1))) x1) = x0))
  have e25 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) (op x1 x1)) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) (op x1 x1))) (fun (h : M) => ⟨(d1 h x1 x2), (e18 h x1 x2)⟩) (d1 (op (op x3 x1) (op x1 x1)) x1 x2) x3 (e18 (op (op x3 x1) (op x1 x1)) x1 x2)
  have e26 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) (op x1 x1)) x1 x2) = x0 := fun x0 x1 x2 => ((e25 x1 x2 x0) : (d1 (op (op x0 x1) (op x1 x1)) x1 x2) = x0)
  have e27 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op (op x0 x1) (op x1 x1)) := fun x0 x1 x2 => (((e18 (i1 x0 x1 x2) x1 x2).symm : (i1 x0 x1 x2) = (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) (op x1 x1))).trans ((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (e13 x0 x1 x2)) : (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) (op x1 x1)) = (op (op x0 x1) (op x1 x1))))
  have e34 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d2 (d1 (op x2 x2) x0 x1) x2) := fun x0 x1 x2 => (((e23 (op x0 (op x0 x1)) x2).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) (op x2 x2)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e11 x0 x1 (op x2 x2))) : (d2 (op (op x0 (op x0 x1)) (op x2 x2)) x2) = (d2 (d1 (op x2 x2) x0 x1) x2)))
  have e50 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e18 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) (op x1 x1)) x1 x2)).trans ((e26 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) (op x1 x1)) x1 x2) = (d1 x0 x1 x3)))
  have e53 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e50 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e12 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e68 : ∀ (x0 x1 x2 : M), (op (d2 x0 (op x1 x1)) (i1 x1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 x0 (op x1 x1)) h)) (e27 x1 x1 x2)) : (op (d2 x0 (op x1 x1)) (i1 x1 x1 x2)) = (op (d2 x0 (op x1 x1)) (op (op x1 x1) (op x1 x1)))).trans ((e22 x0 (op x1 x1)) : (op (d2 x0 (op x1 x1)) (op (op x1 x1) (op x1 x1))) = x0))
  have e69 : ∀ (x0 x1 x2 : M), (d2 (op x0 (i1 x1 x1 x2)) (op x1 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op x0 h) (op x1 x1))) (e27 x1 x1 x2)) : (d2 (op x0 (i1 x1 x1 x2)) (op x1 x1)) = (d2 (op x0 (op (op x1 x1) (op x1 x1))) (op x1 x1))).trans ((e23 x0 (op x1 x1)) : (d2 (op x0 (op (op x1 x1) (op x1 x1))) (op x1 x1)) = x0))
  have e81 : ∀ (x1 x2 x3 : M), (op (d2 x3 (op x1 x1)) (i1 x1 x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h (op x1 x1))) (fun (h : M) => ⟨(op h (i1 x1 x1 x2)), (e69 h x1 x2)⟩) (op (d2 x3 (op x1 x1)) (i1 x1 x1 x2)) x3 (e69 (d2 x3 (op x1 x1)) x1 x2)
  obtain ⟨d3, e82⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (i1 x1 x1 x0)) := ⟨fun x0 x1 => (op x0 (i1 x1 x1 x0)), fun x0 x1 => rfl⟩
  have e84 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x1))) (e82 x0 x1)) : (d2 (d3 x0 x1) (op x1 x1)) = (d2 (op x0 (i1 x1 x1 x0)) (op x1 x1))).trans ((e69 x0 x1 x0) : (d2 (op x0 (i1 x1 x1 x0)) (op x1 x1)) = x0))
  have e85 : ∀ (x0 x1 : M), (d3 (d2 x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e82 (d2 x0 (op x1 x1)) x1) : (d3 (d2 x0 (op x1 x1)) x1) = (op (d2 x0 (op x1 x1)) (i1 x1 x1 (d2 x0 (op x1 x1))))).trans ((e81 x1 (d2 x0 (op x1 x1)) x0) : (op (d2 x0 (op x1 x1)) (i1 x1 x1 (d2 x0 (op x1 x1)))) = x0))
  have e95 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 x1 x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x1 x1 x2))) (e84 x0 x1).symm) : (op x0 (i1 x1 x1 x2)) = (op (d2 (d3 x0 x1) (op x1 x1)) (i1 x1 x1 x2))).trans ((e68 (d3 x0 x1) x1 x2) : (op (d2 (d3 x0 x1) (op x1 x1)) (i1 x1 x1 x2)) = (d3 x0 x1)))
  have e441 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d2 x0 (op x0 x0)) := fun x0 x1 => (((e34 x0 x1 (op x0 x0)) : (op x0 (op x0 x1)) = (d2 (d1 (op (op x0 x0) (op x0 x0)) x0 x1) (op x0 x0))).trans ((congrArg (fun (h : M) => (d2 h (op x0 x0))) (e26 x0 x0 x1)) : (d2 (d1 (op (op x0 x0) (op x0 x0)) x0 x1) (op x0 x0)) = (d2 x0 (op x0 x0))))
  have e465 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x0)) (e441 x0 x1)) : (d3 (op x0 (op x0 x1)) x0) = (d3 (d2 x0 (op x0 x0)) x0)).trans ((e85 x0 x0) : (d3 (d2 x0 (op x0 x0)) x0) = x0))
  have e466 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = (d2 x0 (op x0 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e95 x0 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op x0 (op x0 (i1 x1 x1 x0)))).trans ((e441 x0 (i1 x1 x1 x0)) : (op x0 (op x0 (i1 x1 x1 x0))) = (d2 x0 (op x0 x0))))
  have e600 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (d3 x0 x2)) := fun x0 x1 x2 => (((e441 x0 x1) : (op x0 (op x0 x1)) = (d2 x0 (op x0 x0))).trans ((e466 x0 x2).symm : (d2 x0 (op x0 x0)) = (op x0 (d3 x0 x2))))
  have e693 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1 x2) x1 x2) = (d1 x1 x1 x2) := fun x0 x1 x2 => ((((((e11 x1 x2 (d1 x0 x1 x2)).symm : (d1 (d1 x0 x1 x2) x1 x2) = (op (op x1 (op x1 x2)) (d1 x0 x1 x2))).trans ((congrArg (fun (h : M) => (op (op x1 (op x1 x2)) h)) (e11 x1 x2 x0).symm) : (op (op x1 (op x1 x2)) (d1 x0 x1 x2)) = (op (op x1 (op x1 x2)) (op (op x1 (op x1 x2)) x0)))).trans ((e600 (op x1 (op x1 x2)) x0 x1) : (op (op x1 (op x1 x2)) (op (op x1 (op x1 x2)) x0)) = (op (op x1 (op x1 x2)) (d3 (op x1 (op x1 x2)) x1)))).trans ((congrArg (fun (h : M) => (op (op x1 (op x1 x2)) h)) (e465 x1 x2)) : (op (op x1 (op x1 x2)) (d3 (op x1 (op x1 x2)) x1)) = (op (op x1 (op x1 x2)) x1))).trans ((e11 x1 x2 x1) : (op (op x1 (op x1 x2)) x1) = (d1 x1 x1 x2)))
  have e1206 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = x1 := fun x0 x1 x2 => ((((e53 (d1 x0 x1 x2) x1 x2 x0).symm : (d1 x0 x1 x2) = (i1 (d1 (d1 x0 x1 x2) x1 x2) x1 x0)).trans ((congrArg (fun (h : M) => (i1 h x1 x0)) (e693 x0 x1 x2)) : (i1 (d1 (d1 x0 x1 x2) x1 x2) x1 x0) = (i1 (d1 x1 x1 x2) x1 x0))).trans ((e53 x1 x1 x2 x0) : (i1 (d1 x1 x1 x2) x1 x0) = x1))
  have e1214 : ∀ (x0 x1 x2 : M), (i1 x0 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x0 x1)) (e1206 x2 x0 x0).symm) : (i1 x0 x0 x1) = (i1 (d1 x2 x0 x0) x0 x1)).trans ((e53 x2 x0 x0 x1) : (i1 (d1 x2 x0 x0) x0 x1) = x2))
  intro ua ub
  exact (e1214 ua ua ua).symm.trans (e1214 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x0) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

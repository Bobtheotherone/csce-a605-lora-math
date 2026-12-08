import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x2 x1)) (op (op x1 x0) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x2 x1)) (op (op x1 x0) x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c900) = (op (op c910 c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x1 x0)) (op (op x0 x2) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) (op x1 x0)) (op (op x0 x2) x2)) x0) = x2)
    have s2_4 : (op (op c910 c900) c900) = (op (op c910 c901) c901) := (hyp : (op (op c910 c900) c900) = (op (op c910 c901) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c910) (op c900 c910)) (op (op c910 c900) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c910) (op c900 c910)) h) c910)) s2_4) : (op (op (op (op c910 c910) (op c900 c910)) (op (op c910 c900) c900)) c910) = (op (op (op (op c910 c910) (op c900 c910)) (op (op c910 c901) c901)) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 c910) (op c900 c910)) (op (op c910 c901) c901)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i1 x2 x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x1 x0) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x1 x0) x0) x1) x0 (e2 x1 (op (op x1 x0) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x1 x0)) (op (op x0 x2) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) (op x1 x0)) (op (op x0 x2) x2)) x0) = x2)
  have e5 : ∀ (x0 x1 : M), (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 x1) x1) x0) = x1)
  have e9 : ∀ (x0 x1 x3 : M), (op (op (op x0 x0) (op x1 x0)) (op (op x0 (op x3 x0)) (op x3 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 x0) (op x1 x0)) (op (op x0 h) h)), (e4 x0 x1 h)⟩) (op (op (op x0 x0) (op x1 x0)) (op (op x0 (op x3 x0)) (op x3 x0))) x3 (e4 x0 x1 (op x3 x0))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 x1) (op x0 x1)) (op (op x1 x0) x0)) := ⟨fun x0 x1 => (op (op (op x1 x1) (op x0 x1)) (op (op x1 x0) x0)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e10 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 x1) (op x0 x1)) (op (op x1 x0) x0)) x1)).trans ((e4 x1 x0 x0) : (op (op (op (op x1 x1) (op x0 x1)) (op (op x1 x0) x0)) x1) = x0))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e10 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 x1) (op (op x0 x1) x1)) (op (op x1 (op x0 x1)) (op x0 x1)))).trans ((e9 x1 (op x0 x1) x0) : (op (op (op x1 x1) (op (op x0 x1) x1)) (op (op x1 (op x0 x1)) (op x0 x1))) = x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x1 x0)) (op (op x0 (op x2 x0)) (op x2 x0))) = x2 := fun x0 x1 x2 => ((e9 x0 x1 x2) : (op (op (op x0 x0) (op x1 x0)) (op (op x0 (op x2 x0)) (op x2 x0))) = x2)
  have e19 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x1 x0)) x2) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) (op x1 x0)) h) x0)) (e5 x0 x2).symm) : (op (op (op (op x0 x0) (op x1 x0)) x2) x0) = (op (op (op (op x0 x0) (op x1 x0)) (op (op x0 (i1 x2 x0)) (i1 x2 x0))) x0)).trans ((e4 x0 x1 (i1 x2 x0)) : (op (op (op (op x0 x0) (op x1 x0)) (op (op x0 (i1 x2 x0)) (i1 x2 x0))) x0) = (i1 x2 x0)))
  have e23 : ∀ (x0 x1 : M), (i1 (op x0 x1) (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op h x1) (d1 x0 x1))) (e12 x0 x1).symm) : (i1 (op x0 x1) (d1 x0 x1)) = (i1 (op (op (d1 x0 x1) x1) x1) (d1 x0 x1))).trans ((e6 (d1 x0 x1) x1) : (i1 (op (op (d1 x0 x1) x1) x1) (d1 x0 x1)) = x1))
  have e29 : ∀ (x0 x1 : M), (i1 x0 (d1 (d1 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d1 (d1 x0 x1) x1))) (e12 x0 x1).symm) : (i1 x0 (d1 (d1 x0 x1) x1)) = (i1 (op (d1 x0 x1) x1) (d1 (d1 x0 x1) x1))).trans ((e23 (d1 x0 x1) x1) : (i1 (op (d1 x0 x1) x1) (d1 (d1 x0 x1) x1)) = x1))
  have e30 : ∀ (x0 x2 : M), (d1 (d1 x0 (i1 x0 x2)) (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d1 (d1 x0 h) h), (e29 x0 h)⟩) (d1 (d1 x0 (i1 x0 x2)) (i1 x0 x2)) x2 (e29 x0 (i1 x0 x2))
  have e31 : ∀ (x0 x1 : M), (d1 (d1 x0 (i1 x0 x1)) (i1 x0 x1)) = x1 := fun x0 x1 => ((e30 x0 x1) : (d1 (d1 x0 (i1 x0 x1)) (i1 x0 x1)) = x1)
  have e60 : ∀ (x0 x1 : M), (i1 (i1 x0 x0) (op (op x0 x0) (op x1 x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op (op x0 x0) (op x1 x0)))) (e19 x0 x1 x0).symm) : (i1 (i1 x0 x0) (op (op x0 x0) (op x1 x0))) = (i1 (op (op (op (op x0 x0) (op x1 x0)) x0) x0) (op (op x0 x0) (op x1 x0)))).trans ((e6 (op (op x0 x0) (op x1 x0)) x0) : (i1 (op (op (op (op x0 x0) (op x1 x0)) x0) x0) (op (op x0 x0) (op x1 x0))) = x0))
  have e63 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) x2) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) h) x2) x0)) (e12 x1 x0).symm) : (op (op (op (op x0 x0) x1) x2) x0) = (op (op (op (op x0 x0) (op (d1 x1 x0) x0)) x2) x0)).trans ((e19 x0 (d1 x1 x0) x2) : (op (op (op (op x0 x0) (op (d1 x1 x0) x0)) x2) x0) = (i1 x2 x0)))
  have e71 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = (i1 x1 (op x0 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x0 x0))) (e14 x0 x0 x0).symm) : (op (op x0 x1) (op x0 x0)) = (op (op (op (op (op x0 x0) (op x0 x0)) (op (op x0 (op x0 x0)) (op x0 x0))) x1) (op x0 x0))).trans ((e19 (op x0 x0) (op x0 (op x0 x0)) x1) : (op (op (op (op (op x0 x0) (op x0 x0)) (op (op x0 (op x0 x0)) (op x0 x0))) x1) (op x0 x0)) = (i1 x1 (op x0 x0))))
  have e79 : ∀ (x0 x1 : M), (i1 (i1 x0 x0) (op (op x0 x0) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (i1 x0 x0) (op (op x0 x0) h))) (e12 x1 x0).symm) : (i1 (i1 x0 x0) (op (op x0 x0) x1)) = (i1 (i1 x0 x0) (op (op x0 x0) (op (d1 x1 x0) x0)))).trans ((e60 x0 (d1 x1 x0)) : (i1 (i1 x0 x0) (op (op x0 x0) (op (d1 x1 x0) x0))) = x0))
  have e96 : ∀ (x0 x1 : M), (i1 (i1 x0 (op x1 x1)) x1) = (op x0 x1) := fun x0 x1 => (((e63 x1 (i1 x0 (op x1 x1)) (i1 x0 (op x1 x1))).symm : (i1 (i1 x0 (op x1 x1)) x1) = (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (i1 x0 (op x1 x1))) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e5 (op x1 x1) x0)) : (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (i1 x0 (op x1 x1))) x1) = (op x0 x1)))
  have e116 : ∀ (x0 : M), (op (op x0 x0) x0) = (op x0 x0) := fun x0 => ((((e96 (op x0 x0) x0).symm : (op (op x0 x0) x0) = (i1 (i1 (op x0 x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e71 x0 (op x0 x0)).symm) : (i1 (i1 (op x0 x0) (op x0 x0)) x0) = (i1 (op (op x0 (op x0 x0)) (op x0 x0)) x0))).trans ((e6 x0 (op x0 x0)) : (i1 (op (op x0 (op x0 x0)) (op x0 x0)) x0) = (op x0 x0)))
  have e145 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => ((((e13 (op x0 x0) x0).symm : (op x0 x0) = (d1 (op (op x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e116 x0)) : (d1 (op (op x0 x0) x0) x0) = (d1 (op x0 x0) x0))).trans ((e13 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e155 : ∀ (x0 : M), (i1 x0 x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (i1 h x0)) (e145 x0).symm) : (i1 x0 x0) = (i1 (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (i1 (op h x0) x0)) (e145 x0).symm) : (i1 (op x0 x0) x0) = (i1 (op (op x0 x0) x0) x0))).trans ((e6 x0 x0) : (i1 (op (op x0 x0) x0) x0) = x0))
  have e156 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e145 x0).symm) : (d1 x0 x0) = (d1 (op x0 x0) x0)).trans ((e13 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e159 : ∀ (x0 x1 : M), (i1 x0 (op x0 x1)) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 x0 (op h x1))) (e145 x0).symm) : (i1 x0 (op x0 x1)) = (i1 x0 (op (op x0 x0) x1))).trans ((congrArg (fun (h : M) => (i1 h (op (op x0 x0) x1))) (e155 x0).symm) : (i1 x0 (op (op x0 x0) x1)) = (i1 (i1 x0 x0) (op (op x0 x0) x1)))).trans ((e79 x0 x1) : (i1 (i1 x0 x0) (op (op x0 x0) x1)) = x0))
  have e164 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => ((((((e31 x0 (op x0 x1)).symm : (op x0 x1) = (d1 (d1 x0 (i1 x0 (op x0 x1))) (i1 x0 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d1 (d1 x0 h) (i1 x0 (op x0 x1)))) (e159 x0 x1)) : (d1 (d1 x0 (i1 x0 (op x0 x1))) (i1 x0 (op x0 x1))) = (d1 (d1 x0 x0) (i1 x0 (op x0 x1))))).trans ((congrArg (fun (h : M) => (d1 h (i1 x0 (op x0 x1)))) (e156 x0)) : (d1 (d1 x0 x0) (i1 x0 (op x0 x1))) = (d1 x0 (i1 x0 (op x0 x1))))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e159 x0 x1)) : (d1 x0 (i1 x0 (op x0 x1))) = (d1 x0 x0))).trans ((e156 x0) : (d1 x0 x0) = x0))
  have e168 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e155 x0).symm : x0 = (i1 x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e164 x0 x1).symm) : (i1 x0 x0) = (i1 (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (i1 (op h x1) x0)) (e164 x0 x1).symm) : (i1 (op x0 x1) x0) = (i1 (op (op x0 x1) x1) x0))).trans ((e6 x0 x1) : (i1 (op (op x0 x1) x1) x0) = x1))
  intro ua ub
  exact (e168 ua ua).symm.trans (e168 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x2 x1)) (op (op x1 x0) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

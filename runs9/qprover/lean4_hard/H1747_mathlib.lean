import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x1 x2) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x1 x2) x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x0 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x0 x2) x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 c910) (op c910 (op (op c900 c910) (op (op c910 c900) c910))))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op c910 (op h (op (op c910 c900) c910))))) s2_4) : (op (op c910 c910) (op c910 (op (op c900 c910) (op (op c910 c900) c910)))) = (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c910 c900) c910)))))).trans ((s2_3 c910 c901 c900) : (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c910 c900) c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x0 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x0 x2) x0)))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op (op x0 x0) x3) x0) (op (op x0 x2) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op x0 (op (op h x0) (op (op x0 x2) x0))), (e4 x0 h x2)⟩) (op x0 (op (op (op (op x0 x0) x3) x0) (op (op x0 x2) x0))) x3 (e4 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 x1) (op (op x1 x0) x1))) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) (op (op x1 x0) x1))), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e10 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x0 x1) x0))))).trans ((e4 x0 x1 x1) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x0 x1) x0)))) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op x0 (op (op (op (op x0 x0) x1) x0) (op (op x0 (op (op x0 x0) x1)) x0)))).trans ((e9 x0 (op (op x0 x0) x1) x1) : (op x0 (op (op (op (op x0 x0) x1) x0) (op (op x0 (op (op x0 x0) x1)) x0))) = x1))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x0 x0) x1) x0) (op (op x0 x2) x0))) = x1 := fun x0 x1 x2 => ((e9 x0 x2 x1) : (op x0 (op (op (op (op x0 x0) x1) x0) (op (op x0 x2) x0))) = x1)
  have e28 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e6 (op x0 x0) (d1 x1 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e12 x0 x1)) : (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  obtain ⟨d3, e39⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e39 x1 x0).symm : (op (op x0 x0) (op x0 x1)) = (d3 x1 x0))
  have e54 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e40 x1 x0).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x1 x1) (op x1 x0)) x1)).trans ((e13 x1 (op x1 x0)) : (d1 (op (op x1 x1) (op x1 x0)) x1) = (op x1 x0)))
  have e79 : ∀ (x0 x1 x2 : M), (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op h x2) x1)) (e28 x1 x0).symm) : (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = (d1 (op (op x1 x1) x2) x1)).trans ((e13 x1 x2) : (d1 (op (op x1 x1) x2) x1) = x2))
  have e163 : ∀ (x0 x1 x3 : M), (op (i1 x0 (d1 x0 x1)) (d1 x3 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op (i1 x0 (d1 x0 x1)) h), (e79 x0 x1 h)⟩) (op (i1 x0 (d1 x0 x1)) (d1 x3 x1)) x3 (e79 x0 x1 (d1 x3 x1))
  obtain ⟨d5, e164⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (i1 x0 (d1 x0 x1)) x0) := ⟨fun x0 x1 => (op (i1 x0 (d1 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e166 : ∀ (x0 x1 : M), (d1 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e164 x0 x1)) : (d1 (d5 x0 x1) x1) = (d1 (op (i1 x0 (d1 x0 x1)) x0) x1)).trans ((e79 x0 x1 x0) : (d1 (op (i1 x0 (d1 x0 x1)) x0) x1) = x0))
  have e167 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e164 (d1 x0 x1) x1) : (d5 (d1 x0 x1) x1) = (op (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)) (d1 x0 x1))).trans ((e163 (d1 x0 x1) x1 x0) : (op (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)) (d1 x0 x1)) = x0))
  have e173 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d5 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e166 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d1 (d5 x1 x0) x0))).trans ((e12 x0 (d5 x1 x0)) : (op (op x0 x0) (d1 (d5 x1 x0) x0)) = (d5 x1 x0)))
  have e184 : ∀ (x0 x1 : M), (d5 (op x0 x1) x0) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x0)) (e54 x1 x0).symm) : (d5 (op x0 x1) x0) = (d5 (d1 (d3 x1 x0) x0) x0)).trans ((e167 (d3 x1 x0) x0) : (d5 (d1 (d3 x1 x0) x0) x0) = (d3 x1 x0)))
  have e323 : ∀ (x0 x1 x2 : M), (op x0 (op (op (d5 x1 x0) x0) (op (op x0 x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op h x0) (op (op x0 x2) x0)))) (e173 x0 x1).symm) : (op x0 (op (op (d5 x1 x0) x0) (op (op x0 x2) x0))) = (op x0 (op (op (op (op x0 x0) x1) x0) (op (op x0 x2) x0)))).trans ((e14 x0 x1 x2) : (op x0 (op (op (op (op x0 x0) x1) x0) (op (op x0 x2) x0))) = x1))
  have e324 : ∀ (x0 x2 x3 : M), (op (op (d5 (op x0 x3) x0) x0) (op (op x0 x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op (d5 h x0) x0) (op (op x0 x2) x0)), (e323 x0 h x2)⟩) (op (op (d5 (op x0 x3) x0) x0) (op (op x0 x2) x0)) x3 (e323 x0 (op x0 x3) x2)
  have e329 : ∀ (x0 x1 x2 : M), (op (op (d3 x0 x1) x1) (op (op x1 x2) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (op (op x1 x2) x1))) (e184 x1 x0).symm) : (op (op (d3 x0 x1) x1) (op (op x1 x2) x1)) = (op (op (d5 (op x1 x0) x1) x1) (op (op x1 x2) x1))).trans ((e324 x1 x2 x0) : (op (op (d5 (op x1 x0) x1) x1) (op (op x1 x2) x1)) = x0))
  have e417 : ∀ (x0 x1 x2 : M), (op (op (d3 x0 x1) x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d3 x0 x1) x1) (op h x1))) (e323 x1 x2 x0).symm) : (op (op (d3 x0 x1) x1) (op x2 x1)) = (op (op (d3 x0 x1) x1) (op (op x1 (op (op (d5 x2 x1) x1) (op (op x1 x0) x1))) x1))).trans ((e329 x0 x1 (op (op (d5 x2 x1) x1) (op (op x1 x0) x1))) : (op (op (d3 x0 x1) x1) (op (op x1 (op (op (d5 x2 x1) x1) (op (op x1 x0) x1))) x1)) = x0))
  have e760 : ∀ (x0 x1 x2 : M), (op (op (d3 x0 x1) x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d3 x0 x1) x1) h)) (e5 x2 x1).symm) : (op (op (d3 x0 x1) x1) x2) = (op (op (d3 x0 x1) x1) (op (i1 x2 x1) x1))).trans ((e417 x0 x1 (i1 x2 x1)) : (op (op (d3 x0 x1) x1) (op (i1 x2 x1) x1)) = x0))
  have e809 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e323 (op (d3 x1 x0) x0) x0 x0).symm : x0 = (op (op (d3 x1 x0) x0) (op (op (d5 x0 (op (d3 x1 x0) x0)) (op (d3 x1 x0) x0)) (op (op (op (d3 x1 x0) x0) x0) (op (d3 x1 x0) x0))))).trans ((e760 x1 x0 (op (op (d5 x0 (op (d3 x1 x0) x0)) (op (d3 x1 x0) x0)) (op (op (op (d3 x1 x0) x0) x0) (op (d3 x1 x0) x0)))) : (op (op (d3 x1 x0) x0) (op (op (d5 x0 (op (d3 x1 x0) x0)) (op (d3 x1 x0) x0)) (op (op (op (d3 x1 x0) x0) x0) (op (d3 x1 x0) x0)))) = x1))
  intro ua ub
  exact (e809 ua ua).symm.trans (e809 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x1 x2) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

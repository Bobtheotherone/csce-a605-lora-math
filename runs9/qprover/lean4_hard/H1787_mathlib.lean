import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x1) x1) (op (op x1 x1) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x1) x1) (op (op x1 x1) (op x2 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x0) x0) (op (op x0 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op x1 x0) x0) (op (op x0 x0) (op x2 x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 c910) (op (op (op c900 c910) c910) (op (op c910 c910) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op (op h c910) (op (op c910 c910) (op c900 c910))))) s2_4) : (op (op c910 c910) (op (op (op c900 c910) c910) (op (op c910 c910) (op c900 c910)))) = (op (op c910 c910) (op (op (op c901 c910) c910) (op (op c910 c910) (op c900 c910)))))).trans ((s2_3 c910 c901 c900) : (op (op c910 c910) (op (op (op c901 c910) c910) (op (op c910 c910) (op c900 c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x0) x0) (op (op x0 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op x1 x0) x0) (op (op x0 x0) (op x2 x0)))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op (op x0 x0) x3) x0) x0) (op (op x0 x0) (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (op (op h x0) x0) (op (op x0 x0) (op x2 x0))), (e4 x0 h x2)⟩) (op (op (op (op (op x0 x0) x3) x0) x0) (op (op x0 x0) (op x2 x0))) x3 (e4 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x1) (op (op x1 x1) (op x0 x1))) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) (op (op x1 x1) (op x0 x1))), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e10 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op (op (op x1 x0) x0) (op (op x0 x0) (op x1 x0))))).trans ((e4 x0 x1 x1) : (op (op x0 x0) (op (op (op x1 x0) x0) (op (op x0 x0) (op x1 x0)))) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op (op (op (op (op x0 x0) x1) x0) x0) (op (op x0 x0) (op (op (op x0 x0) x1) x0)))).trans ((e9 x0 (op (op x0 x0) x1) x1) : (op (op (op (op (op x0 x0) x1) x0) x0) (op (op x0 x0) (op (op (op x0 x0) x1) x0))) = x1))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x1) x0) x0) (op (op x0 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e9 x0 x2 x1) : (op (op (op (op (op x0 x0) x1) x0) x0) (op (op x0 x0) (op x2 x0))) = x1)
  have e23 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e6 (op x0 x0) (d1 x1 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e12 x0 x1)) : (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e34 : ∀ (x0 x1 x2 : M), (op (i1 x0 (d1 x0 x1)) (d1 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x2 x1))) (e23 x1 x0).symm) : (op (i1 x0 (d1 x0 x1)) (d1 x2 x1)) = (op (op x1 x1) (d1 x2 x1))).trans ((e12 x1 x2) : (op (op x1 x1) (d1 x2 x1)) = x2))
  have e36 : ∀ (x0 x1 x2 : M), (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op h x2) x1)) (e23 x1 x0).symm) : (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = (d1 (op (op x1 x1) x2) x1)).trans ((e13 x1 x2) : (d1 (op (op x1 x1) x2) x1) = x2))
  have e49 : ∀ (x0 x1 x3 : M), (op (i1 x0 (d1 x0 x1)) (d1 x3 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op (i1 x0 (d1 x0 x1)) h), (e36 x0 x1 h)⟩) (op (i1 x0 (d1 x0 x1)) (d1 x3 x1)) x3 (e36 x0 x1 (d1 x3 x1))
  obtain ⟨d2, e50⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i1 x0 (d1 x0 x1)) x0) := ⟨fun x0 x1 => (op (i1 x0 (d1 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e52 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e50 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (i1 x0 (d1 x0 x1)) x0) x1)).trans ((e36 x0 x1 x0) : (d1 (op (i1 x0 (d1 x0 x1)) x0) x1) = x0))
  have e53 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e50 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)) (d1 x0 x1))).trans ((e49 (d1 x0 x1) x1 x0) : (op (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)) (d1 x0 x1)) = x0))
  have e57 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e52 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d1 (d2 x1 x0) x0))).trans ((e12 x0 (d2 x1 x0)) : (op (op x0 x0) (d1 (d2 x1 x0) x0)) = (d2 x1 x0)))
  have e61 : ∀ (x0 x1 x2 : M), (op (i1 x0 (d1 x0 x1)) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i1 x0 (d1 x0 x1)) h)) (e52 x2 x1).symm) : (op (i1 x0 (d1 x0 x1)) x2) = (op (i1 x0 (d1 x0 x1)) (d1 (d2 x2 x1) x1))).trans ((e34 x0 x1 (d2 x2 x1)) : (op (i1 x0 (d1 x0 x1)) (d1 (d2 x2 x1) x1)) = (d2 x2 x1)))
  have e100 : ∀ (x0 x1 x2 : M), (op (op (op (d2 x0 x1) x1) x1) (d2 (op x2 x1) x1)) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op (d2 x0 x1) x1) x1) h)) (e57 x1 (op x2 x1)).symm) : (op (op (op (d2 x0 x1) x1) x1) (d2 (op x2 x1) x1)) = (op (op (op (d2 x0 x1) x1) x1) (op (op x1 x1) (op x2 x1)))).trans ((congrArg (fun (h : M) => (op (op (op h x1) x1) (op (op x1 x1) (op x2 x1)))) (e57 x1 x0).symm) : (op (op (op (d2 x0 x1) x1) x1) (op (op x1 x1) (op x2 x1))) = (op (op (op (op (op x1 x1) x0) x1) x1) (op (op x1 x1) (op x2 x1))))).trans ((e14 x1 x0 x2) : (op (op (op (op (op x1 x1) x0) x1) x1) (op (op x1 x1) (op x2 x1))) = x0))
  obtain ⟨d3, e102⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (d2 x0 x1) x1) x1) := ⟨fun x0 x1 => (op (op (d2 x0 x1) x1) x1), fun x0 x1 => rfl⟩
  have e104 : ∀ (x0 x1 x2 : M), (op (d3 x0 x1) (d2 (op x2 x1) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d2 (op x2 x1) x1))) (e102 x0 x1)) : (op (d3 x0 x1) (d2 (op x2 x1) x1)) = (op (op (op (d2 x0 x1) x1) x1) (d2 (op x2 x1) x1))).trans ((e100 x0 x1 x2) : (op (op (op (d2 x0 x1) x1) x1) (d2 (op x2 x1) x1)) = x0))
  have e121 : ∀ (x0 x1 x2 : M), (op (d3 x0 x1) (d2 x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d3 x0 x1) (d2 h x1))) (e5 x2 x1).symm) : (op (d3 x0 x1) (d2 x2 x1)) = (op (d3 x0 x1) (d2 (op (i1 x2 x1) x1) x1))).trans ((e104 x0 x1 (i1 x2 x1)) : (op (d3 x0 x1) (d2 (op (i1 x2 x1) x1) x1)) = x0))
  have e167 : ∀ (x0 x1 x2 : M), (op (d3 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e53 x2 x1).symm) : (op (d3 x0 x1) x2) = (op (d3 x0 x1) (d2 (d1 x2 x1) x1))).trans ((e121 x0 x1 (d1 x2 x1)) : (op (d3 x0 x1) (d2 (d1 x2 x1) x1)) = x0))
  have e174 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (i1 x0 x2) := fun x0 x1 x2 => (((e6 (d3 x0 x1) x2).symm : (d3 x0 x1) = (i1 (op (d3 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (i1 h x2)) (e167 x0 x1 x2)) : (i1 (op (d3 x0 x1) x2) x2) = (i1 x0 x2)))
  have e195 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = x2 := fun x0 x1 x2 => ((((e61 x2 x1 x0).symm : (d2 x0 x1) = (op (i1 x2 (d1 x2 x1)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e174 x2 x0 (d1 x2 x1)).symm) : (op (i1 x2 (d1 x2 x1)) x0) = (op (d3 x2 x0) x0))).trans ((e167 x2 x0 x0) : (op (d3 x2 x0) x0) = x2))
  intro ua ub
  exact (e195 ua ua ua).symm.trans (e195 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x1) x1) (op (op x1 x1) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

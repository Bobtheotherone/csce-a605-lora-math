import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x2) (op x1 (op (op (op x3 x0) x1) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x2) (op x1 (op (op (op x3 x0) x1) (op x0 x1))))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c911 c900) c910) (op c900 c910)) = (op (op (op c911 c901) c910) (op c901 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) (op x0 (op (op (op x3 x1) x0) (op x1 x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x2) (op x0 (op (op (op x3 x1) x0) (op x1 x0))))) = x1)
    have s2_4 : (op (op (op c911 c900) c910) (op c900 c910)) = (op (op (op c911 c901) c910) (op c901 c910)) := (hyp : (op (op (op c911 c900) c910) (op c900 c910)) = (op (op (op c911 c901) c910) (op c901 c910)))
    have s2_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op (op (op x2 x3) x0) (op x3 x0))))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 (op (op (op x2 x3) x0) (op x3 x0)))))) (s2_3 x3 x1 x0 x0).symm) : (op x0 (op x1 (op x0 (op (op (op x2 x3) x0) (op x3 x0))))) = (op x0 (op (op x3 (op (op x1 x0) (op x3 (op (op (op x0 x1) x3) (op x1 x3))))) (op x0 (op (op (op x2 x3) x0) (op x3 x0)))))).trans ((s2_3 x0 x3 (op (op x1 x0) (op x3 (op (op (op x0 x1) x3) (op x1 x3)))) x2) : (op x0 (op (op x3 (op (op x1 x0) (op x3 (op (op (op x0 x1) x3) (op x1 x3))))) (op x0 (op (op (op x2 x3) x0) (op x3 x0))))) = x3))
    have s2_7 : c900 = c901 := ((((s2_5 c910 c900 c911 c900).symm : c900 = (op c910 (op c900 (op c910 (op (op (op c911 c900) c910) (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c900 (op c910 h)))) s2_4) : (op c910 (op c900 (op c910 (op (op (op c911 c900) c910) (op c900 c910))))) = (op c910 (op c900 (op c910 (op (op (op c911 c901) c910) (op c901 c910))))))).trans ((s2_5 c910 c900 c911 c901) : (op c910 (op c900 (op c910 (op (op (op c911 c901) c910) (op c901 c910))))) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x2 (i1 x3 x1 x2)) x1) (op (i1 x3 x1 x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x2 x0) x1) (op x0 x1))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x2 x0) x1) (op x0 x1))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x2 x0) x1) (op x0 x1)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x2 x0) x1) (op x0 x1)) x1 x2) x0 (e2 x1 x2 (op (op (op x2 x0) x1) (op x0 x1)))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) (op x0 (op (op (op x3 x1) x0) (op x1 x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x2) (op x0 (op (op (op x3 x1) x0) (op x1 x0))))) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x1) x2) (op x1 x2)) x2 x0) = x1 := fun x0 x1 x2 => ((e3 x1 x2 x0) : (i1 (op (op (op x0 x1) x2) (op x1 x2)) x2 x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x0) x2) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (op (op x1 x0) x2) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op x1 x2)) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op (op x0 x1) x2) (op x1 x2)) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2 x1)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x2 x1) = (i1 (op (op (op x1 x0) x2) (op x0 x2)) x2 x1)).trans ((e6 x1 x0 x2) : (i1 (op (op (op x1 x0) x2) (op x0 x2)) x2 x1) = x0))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) (op x0 (d1 x1 x3 x0)))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x2) (op x0 h)))) (e9 x3 x1 x0).symm) : (op x0 (op (op x1 x2) (op x0 (d1 x1 x3 x0)))) = (op x0 (op (op x1 x2) (op x0 (op (op (op x3 x1) x0) (op x1 x0)))))).trans ((e4 x0 x1 x2 x3) : (op x0 (op (op x1 x2) (op x0 (op (op (op x3 x1) x0) (op x1 x0))))) = x1))
  have e18 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 x4) x2) (op x0 (d1 (op x0 x4) x3 x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x2) (op x0 (d1 h x3 x0))), (e17 x0 h x2 x3)⟩) (op (op (op x0 x4) x2) (op x0 (d1 (op x0 x4) x3 x0))) x4 (e17 x0 (op x0 x4) x2 x3)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x0) (op x1 (d1 x0 x0 x1))) := ⟨fun x0 x1 => (op (op x0 x0) (op x1 (d1 x0 x0 x1))), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e19 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (op x1 x1) (op x0 (d1 x1 x1 x0))))).trans ((e17 x0 x1 x1 x1) : (op x0 (op (op x1 x1) (op x0 (d1 x1 x1 x0)))) = x1))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e19 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op (op x0 x1) (op x0 x1)) (op x0 (d1 (op x0 x1) (op x0 x1) x0)))).trans ((e18 x0 (op x0 x1) (op x0 x1) x1) : (op (op (op x0 x1) (op x0 x1)) (op x0 (d1 (op x0 x1) (op x0 x1) x0))) = x1))
  have e30 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (d1 x2 x3 x0)))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 (d1 x2 x3 x0))))) (e17 x2 x1 x0 x0).symm) : (op x0 (op x1 (op x0 (d1 x2 x3 x0)))) = (op x0 (op (op x2 (op (op x1 x0) (op x2 (d1 x1 x0 x2)))) (op x0 (d1 x2 x3 x0))))).trans ((e17 x0 x2 (op (op x1 x0) (op x2 (d1 x1 x0 x2))) x3) : (op x0 (op (op x2 (op (op x1 x0) (op x2 (d1 x1 x0 x2)))) (op x0 (d1 x2 x3 x0)))) = x2))
  have e61 : ∀ (x0 x1 x3 x4 : M), (op x0 (d1 (op x0 (op x1 x4)) x3 x0)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x1 h))) (fun (h : M) => ⟨(op x0 (d1 h x3 x0)), (e30 x0 x1 h x3)⟩) (op x0 (d1 (op x0 (op x1 x4)) x3 x0)) x4 (e30 x0 x1 (op x0 (op x1 x4)) x3)
  obtain ⟨d3, e62⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (d1 x0 x0 x1)) := ⟨fun x0 x1 => (op x1 (d1 x0 x0 x1)), fun x0 x1 => rfl⟩
  have e64 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d3 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (e62 x2 x0)) : (op x0 (op x1 (d3 x2 x0))) = (op x0 (op x1 (op x0 (d1 x2 x2 x0))))).trans ((e30 x0 x1 x2 x2) : (op x0 (op x1 (op x0 (d1 x2 x2 x0)))) = x2))
  have e65 : ∀ (x0 x1 x2 : M), (d3 (op x0 (op x1 x2)) x0) = x2 := fun x0 x1 x2 => (((e62 (op x0 (op x1 x2)) x0) : (d3 (op x0 (op x1 x2)) x0) = (op x0 (d1 (op x0 (op x1 x2)) (op x0 (op x1 x2)) x0))).trans ((e61 x0 x1 (op x0 (op x1 x2)) x2) : (op x0 (d1 (op x0 (op x1 x2)) (op x0 (op x1 x2)) x0)) = x2))
  have e77 : ∀ (x0 x1 x3 : M), (op x1 (d3 (op x0 x3) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x1 (d3 h x0)), (e64 x0 x1 h)⟩) (op x1 (d3 (op x0 x3) x0)) x3 (e64 x0 x1 (op x0 x3))
  have e78 : ∀ (x0 x1 x2 : M), (op x0 (d3 (op x1 x2) x1)) = x2 := fun x0 x1 x2 => ((e77 x1 x0 x2) : (op x0 (d3 (op x1 x2) x1)) = x2)
  have e83 : ∀ (x0 x1 x2 : M), (op x0 (d3 x1 x2)) = (d2 x1 x2) := fun x0 x1 x2 => (((e22 x2 (op x0 (d3 x1 x2))).symm : (op x0 (d3 x1 x2)) = (d2 (op x2 (op x0 (d3 x1 x2))) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e64 x2 x0 x1)) : (d2 (op x2 (op x0 (d3 x1 x2))) x2) = (d2 x1 x2)))
  have e115 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e65 x0 x2 x1).symm) : (op x0 x1) = (op x0 (d3 (op x0 (op x2 x1)) x0))).trans ((e78 x0 x0 (op x2 x1)) : (op x0 (d3 (op x0 (op x2 x1)) x0)) = (op x2 x1)))
  have e122 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2)) = x1 := fun x0 x1 x2 => (((e115 x2 (d2 x1 x2) x0).symm : (op x0 (d2 x1 x2)) = (op x2 (d2 x1 x2))).trans ((e21 x2 x1) : (op x2 (d2 x1 x2)) = x1))
  have e182 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 (d3 x2 x3)) = x2 := fun x0 x1 x2 x3 => (((((e9 x1 x0 (d3 x2 x3)).symm : (d1 x0 x1 (d3 x2 x3)) = (op (op (op x1 x0) (d3 x2 x3)) (op x0 (d3 x2 x3)))).trans ((congrArg (fun (h : M) => (op h (op x0 (d3 x2 x3)))) (e83 (op x1 x0) x2 x3)) : (op (op (op x1 x0) (d3 x2 x3)) (op x0 (d3 x2 x3))) = (op (d2 x2 x3) (op x0 (d3 x2 x3))))).trans ((congrArg (fun (h : M) => (op (d2 x2 x3) h)) (e83 x0 x2 x3)) : (op (d2 x2 x3) (op x0 (d3 x2 x3))) = (op (d2 x2 x3) (d2 x2 x3)))).trans ((e122 (d2 x2 x3) x2 x3) : (op (d2 x2 x3) (d2 x2 x3)) = x2))
  have e193 : ∀ (x0 x1 x2 x3 : M), (i1 x0 (d3 x0 x1) x2) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h (d3 x0 x1) x2)) (e182 x3 x2 x0 x1).symm) : (i1 x0 (d3 x0 x1) x2) = (i1 (d1 x3 x2 (d3 x0 x1)) (d3 x0 x1) x2)).trans ((e10 x3 x2 (d3 x0 x1)) : (i1 (d1 x3 x2 (d3 x0 x1)) (d3 x0 x1) x2) = x3))
  intro ua ub
  exact (e193 ua ua ua ua).symm.trans (e193 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x2) (op x1 (op (op (op x3 x0) x1) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

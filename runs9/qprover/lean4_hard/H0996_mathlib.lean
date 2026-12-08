import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 (op x0 x1)) (op (op x1 (op x2 (op x0 x3))) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 (op x0 x1)) (op (op x1 (op x2 (op x0 x3))) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op x2 (op x1 x3))) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op x2 (op x1 x3))) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_9 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op x2 x3)) x0))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op x2 h)) x0)))) (s2_3 x1 x3 x0 x0).symm) : (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op x2 x3)) x0))) = (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op x2 (op x1 (op (op x1 (op x3 x1)) (op (op x1 (op x0 (op x3 x0))) x1))))) x0)))).trans ((s2_3 x0 x1 x2 (op (op x1 (op x3 x1)) (op (op x1 (op x0 (op x3 x0))) x1))) : (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op x2 (op x1 (op (op x1 (op x3 x1)) (op (op x1 (op x0 (op x3 x0))) x1))))) x0))) = x1))
    have s2_10 : c900 = c901 := ((((s2_9 c910 c900 c900 c900).symm : c900 = (op c910 (op (op c910 (op c900 c910)) (op (op c910 (op c900 c900)) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op (op c910 h) (op (op c910 (op c900 c900)) c910)))) s2_4) : (op c910 (op (op c910 (op c900 c910)) (op (op c910 (op c900 c900)) c910))) = (op c910 (op (op c910 (op c901 c910)) (op (op c910 (op c900 c900)) c910))))).trans ((s2_9 c910 c901 c900 c900) : (op c910 (op (op c910 (op c901 c910)) (op (op c910 (op c900 c900)) c910))) = c901))
    exact (s2_10 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op x2 (op x1 x3))) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op x2 (op x1 x3))) x0))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e36 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op x0 x4) x0)) (op (op x0 (op x2 (op (op x0 x4) x3))) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 (op h x0)) (op (op x0 (op x2 (op h x3))) x0)), (e8 x0 h x2 x3)⟩) (op (op x0 (op (op x0 x4) x0)) (op (op x0 (op x2 (op (op x0 x4) x3))) x0)) x4 (e8 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e37⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x0 x1)) (op (op x1 (op x0 (op x0 x0))) x1)) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) (op (op x1 (op x0 (op x0 x0))) x1)), fun x0 x1 => rfl⟩
  have e38 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) (op (op x0 (op x1 (op x1 x1))) x0)) = (d1 x1 x0) := fun x0 x1 => ((e37 x1 x0).symm : (op (op x0 (op x1 x0)) (op (op x0 (op x1 (op x1 x1))) x0)) = (d1 x1 x0))
  have e40 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e37 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 (op (op x0 x1) x0)) (op (op x0 (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) x0))).trans ((e36 x0 (op x0 x1) (op x0 x1) x1) : (op (op x0 (op (op x0 x1) x0)) (op (op x0 (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) x0)) = x1))
  have e44 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 x0)) (op (op x0 x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 (op x1 x0)) (op (op x0 h) x0)))) (e9 x2 (op x1 x0)).symm) : (op x0 (op (op x0 (op x1 x0)) (op (op x0 x2) x0))) = (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op (i1 x2 (op x1 x0)) (op x1 x0))) x0)))).trans ((e8 x0 x1 (i1 x2 (op x1 x0)) x0) : (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op (i1 x2 (op x1 x0)) (op x1 x0))) x0))) = x1))
  have e89 : ∀ (x0 x2 x3 : M), (op x0 (op (op x0 (op x3 (op (op x0 x2) x0))) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op (op x0 x2) x0)))) (fun (h : M) => ⟨(op x0 (op h x0)), (e44 x0 h x2)⟩) (op x0 (op (op x0 (op x3 (op (op x0 x2) x0))) x0)) x3 (e44 x0 (op x0 (op x3 (op (op x0 x2) x0))) x2)
  have e90 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 (op (op x0 x2) x0))) x0)) = x1 := fun x0 x1 x2 => ((e89 x0 x2 x1) : (op x0 (op (op x0 (op x1 (op (op x0 x2) x0))) x0)) = x1)
  have e139 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op x0 h) x0))) (e90 x0 x1 x0).symm) : (op x0 (op (op x0 x1) x0)) = (op x0 (op (op x0 (op x0 (op (op x0 (op x1 (op (op x0 x0) x0))) x0))) x0))).trans ((e90 x0 x0 (op x1 (op (op x0 x0) x0))) : (op x0 (op (op x0 (op x0 (op (op x0 (op x1 (op (op x0 x0) x0))) x0))) x0)) = x0))
  have e149 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e139 x0 (op (op x0 x1) (op (op x0 x1) (op x0 x1)))).symm : x0 = (op x0 (op (op x0 (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) x0))).trans ((congrArg (fun (h : M) => (op h (op (op x0 (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) x0))) (e139 x0 x1).symm) : (op x0 (op (op x0 (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) x0)) = (op (op x0 (op (op x0 x1) x0)) (op (op x0 (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) x0)))).trans ((e38 x0 (op x0 x1)) : (op (op x0 (op (op x0 x1) x0)) (op (op x0 (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) x0)) = (d1 (op x0 x1) x0))).trans ((e40 x0 x1) : (d1 (op x0 x1) x0) = x1))
  intro ua ub
  exact (e149 ua ua).symm.trans (e149 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x2 x0) x3) x1)) (op (op x1 x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 x3 : M) => hL x0 x1 x3 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x2 x0) x3) x1)) (op (op x1 x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

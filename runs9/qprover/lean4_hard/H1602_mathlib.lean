import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op (op (op x0 x0) x2) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op (op (op x0 x0) x2) x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) x2) x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_6 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) (op (op x1 x0) (op h x0))))) (s2_3 (op x1 x1) x2 x0).symm) : (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 x0)))) = (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) (op (op (op x1 x1) (op x1 x1)) (op (op x2 (op x1 x1)) (op (op (op x2 x2) x0) (op x1 x1))))) x0))))).trans ((s2_3 x0 x1 (op (op (op x1 x1) (op x1 x1)) (op (op x2 (op x1 x1)) (op (op (op x2 x2) x0) (op x1 x1))))) : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) (op (op (op x1 x1) (op x1 x1)) (op (op x2 (op x1 x1)) (op (op (op x2 x2) x0) (op x1 x1))))) x0)))) = x1))
    have s2_7 : c900 = c901 := ((((s2_6 c910 c900 c900).symm : c900 = (op c910 (op (op c910 c910) (op (op c900 c910) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c910 c910) (op h (op c900 c910))))) s2_4) : (op c910 (op (op c910 c910) (op (op c900 c910) (op c900 c910)))) = (op c910 (op (op c910 c910) (op (op c901 c910) (op c900 c910)))))).trans ((s2_6 c910 c901 c900) : (op c910 (op (op c910 c910) (op (op c901 c910) (op c900 c910)))) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) x2) x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_13 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) (op (op x1 x0) (op h x0))))) (s4_5 (op x1 x1) x2 x0).symm) : (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 x0)))) = (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) (op (op (op x1 x1) (op x1 x1)) (op (op x2 (op x1 x1)) (op (op (op x2 x2) x0) (op x1 x1))))) x0))))).trans ((s4_5 x0 x1 (op (op (op x1 x1) (op x1 x1)) (op (op x2 (op x1 x1)) (op (op (op x2 x2) x0) (op x1 x1))))) : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) (op (op (op x1 x1) (op x1 x1)) (op (op x2 (op x1 x1)) (op (op (op x2 x2) x0) (op x1 x1))))) x0)))) = x1))
    have s4_15 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) (op (op x1 x0) h)))) (s4_6 x2 x0).symm) : (op x0 (op (op x0 x0) (op (op x1 x0) x2))) = (op x0 (op (op x0 x0) (op (op x1 x0) (op (i1 x2 x0) x0))))).trans ((s4_13 x0 x1 (i1 x2 x0)) : (op x0 (op (op x0 x0) (op (op x1 x0) (op (i1 x2 x0) x0)))) = x1))
    have s4_22 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) h))) (s4_15 (op x2 x0) x1 x0).symm) : (op x0 (op (op x0 x0) x1)) = (op x0 (op (op x0 x0) (op (op x2 x0) (op (op (op x2 x0) (op x2 x0)) (op (op x1 (op x2 x0)) x0)))))).trans ((s4_15 x0 x2 (op (op (op x2 x0) (op x2 x0)) (op (op x1 (op x2 x0)) x0))) : (op x0 (op (op x0 x0) (op (op x2 x0) (op (op (op x2 x0) (op x2 x0)) (op (op x1 (op x2 x0)) x0))))) = x2))
    exact (((s4_22 c900 c900 c900).symm : c900 = (op c900 (op (op c900 c900) c900))).trans ((s4_22 c900 c900 c901) : (op c900 (op (op c900 c900) c900)) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) x2) x0)))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e700 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op (op x0 x0) x3)) x0) (op (op (op (op x0 (op (op x0 x0) x3)) (op x0 (op (op x0 x0) x3))) x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (op x0 x0) h))) (fun (h : M) => ⟨(op (op h x0) (op (op (op h h) x2) x0)), (e8 x0 h x2)⟩) (op (op (op x0 (op (op x0 x0) x3)) x0) (op (op (op (op x0 (op (op x0 x0) x3)) (op x0 (op (op x0 x0) x3))) x2) x0)) x3 (e8 x0 (op x0 (op (op x0 x0) x3)) x2)
  obtain ⟨d2, e701⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (op (op (op x0 x0) x0) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op (op x0 x0) x0) x1)), fun x0 x1 => rfl⟩
  have e703 : ∀ (x0 x1 : M), (op x0 (op (op x0 x0) (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) h))) (e701 x1 x0)) : (op x0 (op (op x0 x0) (d2 x1 x0))) = (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) x1) x0))))).trans ((e8 x0 x1 x1) : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) x1) x0)))) = x1))
  have e704 : ∀ (x0 x1 : M), (d2 (op x0 (op (op x0 x0) x1)) x0) = x1 := fun x0 x1 => (((e701 (op x0 (op (op x0 x0) x1)) x0) : (d2 (op x0 (op (op x0 x0) x1)) x0) = (op (op (op x0 (op (op x0 x0) x1)) x0) (op (op (op (op x0 (op (op x0 x0) x1)) (op x0 (op (op x0 x0) x1))) (op x0 (op (op x0 x0) x1))) x0))).trans ((e700 x0 (op x0 (op (op x0 x0) x1)) x1) : (op (op (op x0 (op (op x0 x0) x1)) x0) (op (op (op (op x0 (op (op x0 x0) x1)) (op x0 (op (op x0 x0) x1))) (op x0 (op (op x0 x0) x1))) x0)) = x1))
  have e710 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) (op (op x1 x0) (op h x0))))) (e11 (op x1 x1) x2).symm) : (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 x0)))) = (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) (i2 x2 (op x1 x1))) x0))))).trans ((e8 x0 x1 (i2 x2 (op x1 x1))) : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) (i2 x2 (op x1 x1))) x0)))) = x1))
  have e823 : ∀ (x0 x1 : M), (i1 x0 (op (op x1 x1) (d2 x0 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op (op x1 x1) (d2 x0 x1)))) (e703 x1 x0).symm) : (i1 x0 (op (op x1 x1) (d2 x0 x1))) = (i1 (op x1 (op (op x1 x1) (d2 x0 x1))) (op (op x1 x1) (d2 x0 x1)))).trans ((e10 x1 (op (op x1 x1) (d2 x0 x1))) : (i1 (op x1 (op (op x1 x1) (d2 x0 x1))) (op (op x1 x1) (d2 x0 x1))) = x1))
  obtain ⟨d3, e873⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (op (op x1 x1) x0)) := ⟨fun x0 x1 => (op x1 (op (op x1 x1) x0)), fun x0 x1 => rfl⟩
  have e875 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e873 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op x1 (op (op x1 x1) x0)) x1)).trans ((e704 x1 x0) : (d2 (op x1 (op (op x1 x1) x0)) x1) = x0))
  obtain ⟨d4, e1153⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 x0) (d2 x1 x0)) := ⟨fun x0 x1 => (op (op x0 x0) (d2 x1 x0)), fun x0 x1 => rfl⟩
  have e1154 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1 x0)) = (d4 x0 x1) := fun x0 x1 => ((e1153 x0 x1).symm : (op (op x0 x0) (d2 x1 x0)) = (d4 x0 x1))
  have e1155 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e1153 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (op (op x1 x1) (d2 x0 x1)))).trans ((e823 x0 x1) : (i1 x0 (op (op x1 x1) (d2 x0 x1))) = x1))
  have e1162 : ∀ (x0 x1 : M), (op x0 (d4 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d4 x0 x1))) (e1155 x1 x0).symm) : (op x0 (d4 x0 x1)) = (op (i1 x1 (d4 x0 x1)) (d4 x0 x1))).trans ((e9 x1 (d4 x0 x1)) : (op (i1 x1 (d4 x0 x1)) (d4 x0 x1)) = x1))
  have e1185 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d4 x0 (d3 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e875 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d2 (d3 x1 x0) x0))).trans ((e1154 x0 (d3 x1 x0)) : (op (op x0 x0) (d2 (d3 x1 x0) x0)) = (d4 x0 (d3 x1 x0))))
  have e1573 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x1) (op x2 x1)) x1) = x0 := fun x0 x1 x2 => ((((e1162 x1 (d3 (op (op x0 x1) (op x2 x1)) x1)).symm : (d3 (op (op x0 x1) (op x2 x1)) x1) = (op x1 (d4 x1 (d3 (op (op x0 x1) (op x2 x1)) x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e1185 x1 (op (op x0 x1) (op x2 x1))).symm) : (op x1 (d4 x1 (d3 (op (op x0 x1) (op x2 x1)) x1))) = (op x1 (op (op x1 x1) (op (op x0 x1) (op x2 x1)))))).trans ((e710 x1 x0 x2) : (op x1 (op (op x1 x1) (op (op x0 x1) (op x2 x1)))) = x0))
  have e1583 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x1) x2) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op (op x0 x1) h) x1)) (e9 x2 x1).symm) : (d3 (op (op x0 x1) x2) x1) = (d3 (op (op x0 x1) (op (i1 x2 x1) x1)) x1)).trans ((e1573 x0 x1 (i1 x2 x1)) : (d3 (op (op x0 x1) (op (i1 x2 x1) x1)) x1) = x0))
  have e1722 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x1)) (e1162 (op x2 x1) x0).symm) : (d3 x0 x1) = (d3 (op (op x2 x1) (d4 (op x2 x1) x0)) x1)).trans ((e1583 x2 x1 (d4 (op x2 x1) x0)) : (d3 (op (op x2 x1) (d4 (op x2 x1) x0)) x1) = x2))
  intro ua ub
  exact (e1722 ua ua ua).symm.trans (e1722 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op (op (op x0 x0) x2) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

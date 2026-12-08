import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op x1 (op (op x1 x1) (op x2 (op x1 x1))))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op x1 (op (op x1 x1) (op x2 (op x1 x1)))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x2 (op x0 x0)))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x2 (op x0 x0)))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op c910 (op (op c910 c910) (op c900 (op c910 c910))))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c910 (op (op c910 c910) (op c900 (op c910 c910))))))) s2_4) : (op c910 (op (op c900 c910) (op c910 (op (op c910 c910) (op c900 (op c910 c910)))))) = (op c910 (op (op c901 c910) (op c910 (op (op c910 c910) (op c900 (op c910 c910)))))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 c910) (op c910 (op (op c910 c910) (op c900 (op c910 c910)))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x2 (op x0 x0)))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x2 (op x0 x0)))))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e694 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x0) (op x0 (op (op x0 x0) (op x2 (op x0 x0))))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (op x0 (op (op x0 x0) (op x2 (op x0 x0))))), (e8 x0 h x2)⟩) (op (op (op x0 x3) x0) (op x0 (op (op x0 x0) (op x2 (op x0 x0))))) x3 (e8 x0 (op x0 x3) x2)
  obtain ⟨d1, e695⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op x1 (op (op x1 x1) (op x0 (op x1 x1))))) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 (op (op x1 x1) (op x0 (op x1 x1))))), fun x0 x1 => rfl⟩
  have e696 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 (op (op x1 x1) (op x0 (op x1 x1))))) = (d1 x0 x1) := fun x0 x1 => ((e695 x0 x1).symm : (op (op x0 x1) (op x1 (op (op x1 x1) (op x0 (op x1 x1))))) = (d1 x0 x1))
  have e697 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e695 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x1 (op x0 x0))))))).trans ((e8 x0 x1 x1) : (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x1 (op x0 x0)))))) = x1))
  have e698 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e695 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) x0) (op x0 (op (op x0 x0) (op (op x0 x1) (op x0 x0)))))).trans ((e694 x0 (op x0 x1) x1) : (op (op (op x0 x1) x0) (op x0 (op (op x0 x0) (op (op x0 x1) (op x0 x0))))) = x1))
  have e703 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) h))))) (e9 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) x2)))) = (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))))).trans ((e8 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))))) = x1))
  have e762 : ∀ (x0 x1 : M), (d1 x0 (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (i1 x0 x1))) (e9 x0 x1).symm) : (d1 x0 (i1 x0 x1)) = (d1 (op (i1 x0 x1) x1) (i1 x0 x1))).trans ((e698 (i1 x0 x1) x1) : (d1 (op (i1 x0 x1) x1) (i1 x0 x1)) = x1))
  have e1098 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 h)))) (e697 (op x0 x0) x2).symm) : (op x0 (op (op x1 x0) (op x0 x2))) = (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (d1 x2 (op x0 x0))))))).trans ((e703 x0 x1 (d1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (d1 x2 (op x0 x0)))))) = x1))
  have e1100 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x0)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e697 x0 x0).symm) : (op x0 (op (op x1 x0) x0)) = (op x0 (op (op x1 x0) (op x0 (d1 x0 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 h)))) (e696 x0 x0).symm) : (op x0 (op (op x1 x0) (op x0 (d1 x0 x0)))) = (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x0 (op (op x0 x0) (op x0 (op x0 x0)))))))))).trans ((e703 x0 x1 (op x0 (op (op x0 x0) (op x0 (op x0 x0))))) : (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x0 (op (op x0 x0) (op x0 (op x0 x0)))))))) = x1))
  have e1104 : ∀ (x0 x2 : M), (op (op (op x0 x2) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) x0), (e1100 x0 h)⟩) (op (op (op x0 x2) x0) x0) x2 (e1100 x0 (op x0 x2))
  have e1105 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = x1 := fun x0 x1 => ((e1104 x0 x1) : (op (op (op x0 x1) x0) x0) = x1)
  have e1152 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (i1 x1 x0) := fun x0 x1 => (((e10 (op (op x0 x1) x0) x0).symm : (op (op x0 x1) x0) = (i1 (op (op (op x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e1105 x0 x1)) : (i1 (op (op (op x0 x1) x0) x0) x0) = (i1 x1 x0)))
  have e1535 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x0) (op x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (op x0 x2)), (e1098 x0 h x2)⟩) (op (op (op x0 x3) x0) (op x0 x2)) x3 (e1098 x0 (op x0 x3) x2)
  have e1536 : ∀ (x0 x1 x2 : M), (op (i1 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e1152 x1 x0).symm) : (op (i1 x0 x1) (op x1 x2)) = (op (op (op x1 x0) x1) (op x1 x2))).trans ((e1535 x1 x2 x0) : (op (op (op x1 x0) x1) (op x1 x2)) = x0))
  have e1629 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => ((((e698 (i1 x0 x0) (op x0 x1)).symm : (op x0 x1) = (d1 (op (i1 x0 x0) (op x0 x1)) (i1 x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (i1 x0 x0))) (e1536 x0 x0 x1)) : (d1 (op (i1 x0 x0) (op x0 x1)) (i1 x0 x0)) = (d1 x0 (i1 x0 x0)))).trans ((e762 x0 x0) : (d1 x0 (i1 x0 x0)) = x0))
  have e1709 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e1629 x0 (d1 x1 x0)).symm : x0 = (op x0 (d1 x1 x0))).trans ((e697 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  intro ua ub
  exact (e1709 ua ua).symm.trans (e1709 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x1) x2) (op x1 x1)) x1) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x1) x2) (op x1 x1)) x1) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
